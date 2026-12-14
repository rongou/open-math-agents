import OMAReductions.R_oeis_a338423_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Isometry

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a338423.lean (author @cdev9)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a338423).

namespace OMA.Aux338423
open OMA.S_oeis_a338423

def comp_part {X ι : Type} [TopologicalSpace X] [Finite ι] (s : Set X) (U C : ι → Set X)
    (hs : s = ⋃ i, U i) (hU : ∀ i, U i = s ∩ C i) (hC : ∀ i, IsClosed (C i))
    (disj : ∀ i j x, x ∈ U i → x ∈ U j → i = j) (conn : ∀ i, IsPreconnected (U i))
    (i : ι) (x : X) (hx : x ∈ U i) : connectedComponentIn s x = U i := by
  have hUs : ∀ i, U i ⊆ s := fun i => by rw [hU]; exact Set.inter_subset_left
  apply Set.Subset.antisymm
  · intro y hy
    have hys : y ∈ s := connectedComponentIn_subset _ _ hy
    by_contra hyU
    have hpre : IsPreconnected (connectedComponentIn s x) := isPreconnected_connectedComponentIn
    rw [isPreconnected_closed_iff] at hpre
    obtain ⟨z, hz, hz1, hz2⟩ := hpre (C i) (⋃ j : {j // j ≠ i}, C j) (hC i)
      (isClosed_iUnion_of_finite fun j => hC j) (by
        intro z hz
        have hzs := connectedComponentIn_subset _ _ hz
        have hz' := hzs
        rw [hs] at hz'
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz'
        rw [hU] at hj
        by_cases hji : j = i
        · left; rw [← hji]; exact hj.2
        · right; exact Set.mem_iUnion.2 ⟨⟨j, hji⟩, hj.2⟩)
      ⟨x, mem_connectedComponentIn (hUs i hx), by rw [hU] at hx; exact hx.2⟩
      ⟨y, hy, by
        rw [hs] at hys
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hys
        have hji : j ≠ i := fun h => hyU (h ▸ hj)
        rw [hU] at hj
        exact Set.mem_iUnion.2 ⟨⟨j, hji⟩, hj.2⟩⟩
    have hzs := connectedComponentIn_subset _ _ hz
    obtain ⟨⟨j, hji⟩, hj⟩ := Set.mem_iUnion.1 hz2
    exact hji (disj j i z (by rw [hU]; exact ⟨hzs, hj⟩) (by rw [hU]; exact ⟨hzs, hz1⟩))
  · exact (conn i).subset_connectedComponentIn hx (hUs i)

noncomputable def zf {n : ℕ} (j : Fin 4) (k : Fin n) (t : ℝ) : ℂ := source j + (t : ℂ) * direction j k

def IntT {n : ℕ} (j : Fin 4) (k : Fin n) (t : ℝ) : Prop :=
  0 < t ∧ ∀ (i : Fin 4) (u : ℝ), i ≠ j → 0 < u → u ≤ t → zf j k u ≠ source i

def cr (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

def PT {n : ℕ} (j : Fin 4) (k : Fin n) : Set ℝ :=
  {t | IntT j k t ∧ ∃ (i : Fin 4) (l : Fin n), zf j k t ∈ trace i l ∧ cr (direction j k) (direction i l) ≠ 0}

def kept {n : ℕ} (r : Fin 4 × Fin n) : Prop :=
  8 * r.2.val ≠ 5 * n ∧ (2 * r.2.val ≠ n ∨ r.1.val < 2)

instance {n : ℕ} : DecidablePred (kept (n := n)) := fun r => by unfold kept; infer_instance

/-- unblocked ray -/
def Unb {n : ℕ} (j : Fin 4) (k : Fin n) : Prop :=
  ∀ (i : Fin 4) (u : ℝ), i ≠ j → 0 < u → zf j k u ≠ source i

def source_norm (j : Fin 4) : ‖source j‖ = 1 := by
  fin_cases j <;> simp [source]

def dir_norm {n : ℕ} (j : Fin 4) (k : Fin n) : ‖direction j k‖ = 1 := by
  simp only [direction, norm_mul, source_norm, one_mul]
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

def zf_iso {n : ℕ} (j : Fin 4) (k : Fin n) : Isometry (zf j k) := by
  apply Isometry.of_dist_eq
  intro a b
  simp only [zf, dist_add_left]
  rw [dist_eq_norm, ← sub_mul, norm_mul, dir_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.dist_eq, Real.norm_eq_abs]

def zf_inj {n : ℕ} (j : Fin 4) (k : Fin n) : Function.Injective (zf j k) := (zf_iso j k).injective

def zf_zero {n : ℕ} (j : Fin 4) (k : Fin n) : zf j k 0 = source j := by simp [zf]

def IntT.ne {n : ℕ} {j : Fin 4} {k : Fin n} {t : ℝ} (h : IntT j k t) : zf j k t ∉ Set.range source := by
  rintro ⟨i, hi⟩
  by_cases hij : i = j
  · rw [hij, ← zf_zero j k] at hi
    have := zf_inj j k hi; have := h.1; linarith
  · exact h.2 i t hij h.1 le_rfl hi.symm

def IntT.mono {n : ℕ} {j : Fin 4} {k : Fin n} {t u : ℝ} (h : IntT j k t) (hu : 0 < u) (hut : u ≤ t) :
    IntT j k u := ⟨hu, fun i v hi hv hvu => h.2 i v hi hv (hvu.trans hut)⟩

def IntT.trace {n : ℕ} {j : Fin 4} {k : Fin n} {t : ℝ} (h : IntT j k t) : zf j k t ∈ trace j k :=
  ⟨t, h.1.le, rfl, fun i u hi hu hut => h.2 i u hi hu hut.le⟩

def trace_int {n : ℕ} {j : Fin 4} {k : Fin n} {z : ℂ} (h : z ∈ trace j k) (hz : z ∉ Set.range source) :
    ∃ t, IntT j k t ∧ z = zf j k t := by
  obtain ⟨t, ht, e, hb⟩ := h
  have e' : z = zf j k t := e
  refine ⟨t, ⟨lt_of_le_of_ne ht ?_, ?_⟩, e'⟩
  · rintro rfl; rw [zf_zero] at e'; exact hz ⟨j, e'.symm⟩
  · intro i u hi hu hut
    rcases hut.lt_or_eq with h | h
    · exact hb i u hi hu h
    · rintro h2; rw [h, ← e'] at h2; exact hz ⟨i, h2.symm⟩

def PT_vert {n : ℕ} {j : Fin 4} {k : Fin n} {t : ℝ} (h : t ∈ PT j k) : zf j k t ∈ vertices n := by
  obtain ⟨h1, i, l, h2, h3⟩ := h
  exact Or.inr ⟨j, i, k, l, h1.trace, h2, h3⟩

def cr_par {u v w : ℂ} (hu : ‖u‖ = 1) (h1 : cr u v = 0) (h2 : cr u w = 0) : cr v w = 0 := by
  simp only [cr] at *
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    have := Complex.sq_norm u; rw [hu, Complex.normSq_apply] at this; linarith
  have : (u.re * u.re + u.im * u.im) * (v.re * w.im - v.im * w.re) = 0 := by
    linear_combination (u.re * w.re + u.im * w.im) * (-h1) + (u.re * v.re + u.im * v.im) * h2
  rw [hu', one_mul] at this; exact this

def vert_PT {n : ℕ} {j : Fin 4} {k : Fin n} {t : ℝ} (hi : IntT j k t) (h : zf j k t ∈ vertices n) :
    t ∈ PT j k := by
  rcases h with h | ⟨i, i', l, l', h1, h2, h3⟩
  · exact absurd h hi.ne
  · refine ⟨hi, ?_⟩
    by_contra hc
    push Not at hc
    exact h3 (cr_par (dir_norm j k) (hc i l h1) (hc i' l' h2))

section main

abbrev Idx {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) : Type :=
  Σ r : {r : Fin 4 × Fin n // kept r}, {p : ℝ // p ∈ insert 0 (P r.1)}

def Uset {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : Set ℝ :=
  {t | x.2.1 < t ∧ IntT x.1.1.1 x.1.1.2 t ∧ t ∉ P x.1.1 ∧ ∀ q ∈ P x.1.1, x.2.1 < q → t < q}

def Cset {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : Set ℝ :=
  {t | x.2.1 ≤ t ∧ ∀ q ∈ P x.1.1, x.2.1 < q → t ≤ q}

def memP {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) (r : Fin 4 × Fin n) (t : ℝ) : t ∈ P r ↔ t ∈ PT r.1 r.2 := by
  rw [← hP]; rfl

def s_eq {n : ℕ} (hpart : ∀ (j : Fin 4) (k : Fin n) (t : ℝ), IntT j k t → ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) : drawing n \ vertices n = ⋃ x : Idx P, zf x.1.1.1 x.1.1.2 '' Uset P x := by
  ext z
  constructor
  · rintro ⟨⟨j, k, hz⟩, hv⟩
    obtain ⟨t, ht, rfl⟩ := trace_int hz (fun h => hv (Or.inl h))
    obtain ⟨j', k', t', hk, hi, e⟩ := hpart j k t ht
    rw [e] at hv ⊢
    have hnP : t' ∉ P (j', k') := fun h => hv (PT_vert ((memP P hP _ _).1 h))
    obtain ⟨p, hp, hpm⟩ := Finset.exists_max_image ((insert 0 (P (j', k'))).filter (· < t')) id
      ⟨0, by simp [hi.1]⟩
    simp only [Finset.mem_filter] at hp hpm
    refine Set.mem_iUnion.2 ⟨⟨⟨(j', k'), hk⟩, ⟨p, hp.1⟩⟩, t', ⟨hp.2, hi, hnP, ?_⟩, rfl⟩
    intro q hq hpq
    by_contra hc
    have hne : q ≠ t' := fun h => hnP (h ▸ hq)
    have := hpm q ⟨Finset.mem_insert_of_mem hq, lt_of_le_of_ne (not_lt.1 hc) hne⟩
    simp at this hpq; linarith
  · intro hz
    obtain ⟨⟨⟨⟨j, k⟩, hk⟩, p⟩, t, ⟨h1, h2, h3, h4⟩, rfl⟩ := Set.mem_iUnion.1 hz
    exact ⟨⟨j, k, h2.trace⟩, fun hv => h3 ((memP P hP _ _).2 (vert_PT h2 hv))⟩

def U_eq {n : ℕ} (hpart : ∀ (j : Fin 4) (k : Fin n) (t : ℝ), IntT j k t → ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) (x : Idx P) : zf x.1.1.1 x.1.1.2 '' Uset P x =
    (drawing n \ vertices n) ∩ zf x.1.1.1 x.1.1.2 '' (Cset P x ∩ {t | zf x.1.1.1 x.1.1.2 t ∈ trace x.1.1.1 x.1.1.2}) := by
  ext z
  constructor
  · intro hz
    refine ⟨by rw [s_eq hpart P hP]; exact Set.mem_iUnion.2 ⟨x, hz⟩, ?_⟩
    obtain ⟨t, ⟨h1, h2, h3, h4⟩, rfl⟩ := hz
    exact ⟨t, ⟨⟨h1.le, fun q hq hpq => (h4 q hq hpq).le⟩, h2.trace⟩, rfl⟩
  · rintro ⟨⟨hd, hv⟩, t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    obtain ⟨t', ht', e⟩ := trace_int h3 (fun h => hv (Or.inl h))
    rw [← zf_inj _ _ e] at ht'
    have hnP : t ∉ P x.1.1 := fun h => hv (PT_vert ((memP P hP _ _).1 h))
    refine ⟨t, ⟨lt_of_le_of_ne h1 ?_, ht', hnP, fun q hq hpq => lt_of_le_of_ne (h2 q hq hpq) ?_⟩, rfl⟩
    · intro h
      have := x.2.2
      rw [h, Finset.mem_insert] at this
      rcases this with h0 | h0
      · have := ht'.1; linarith
      · exact hnP h0
    · rintro rfl; exact hnP hq

def closedC {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : IsClosed
    (zf x.1.1.1 x.1.1.2 '' (Cset P x ∩ {t | zf x.1.1.1 x.1.1.2 t ∈ trace x.1.1.1 x.1.1.2})) := by
  apply (zf_iso _ _).isClosedEmbedding.isClosedMap
  have : (Cset P x ∩ {t | zf x.1.1.1 x.1.1.2 t ∈ trace x.1.1.1 x.1.1.2}) =
      Set.Ici x.2.1 ∩ (⋂ q ∈ P x.1.1, ⋂ (_ : x.2.1 < q), Set.Iic q) ∩ (Set.Ici 0 ∩
       ⋂ (i : Fin 4) (u : ℝ) (_ : i ≠ x.1.1.1) (_ : 0 < u) (_ : zf x.1.1.1 x.1.1.2 u = source i), Set.Iic u) := by
    ext t
    simp only [Cset, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_iInter, Set.mem_Iic]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨u, hu, e, hb⟩
      have : t = u := zf_inj _ _ e
      subst this
      exact ⟨hu, fun i v hi hv e => by by_contra hc; exact hb i v hi hv (not_le.1 hc) e⟩
    · rintro ⟨h0, hb⟩
      exact ⟨t, h0, rfl, fun i u hi hu hut e => absurd (hb i u hi hu e) (not_le.2 hut)⟩
  rw [this]
  refine (isClosed_Ici.inter (isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Iic)).inter
    (isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Iic))

def preconnU {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : IsPreconnected (zf x.1.1.1 x.1.1.2 '' Uset P x) := by
  refine IsPreconnected.image ?_ _ (zf_iso _ _).continuous.continuousOn
  apply Set.OrdConnected.isPreconnected
  constructor
  rintro a ⟨a1, a2, a3, a4⟩ b ⟨b1, b2, b3, b4⟩ c ⟨hac, hcb⟩
  exact ⟨by linarith, b2.mono (a2.1.trans_le hac) hcb, fun h => by
    have := b4 c h (by linarith); linarith, fun q hq hpq => lt_of_le_of_lt hcb (b4 q hq hpq)⟩

def disjU {n : ℕ} (hover : ∀ (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ), kept (j, k) → kept (j', k') → IntT j k t → IntT j' k' t' → zf j k t = zf j' k' t' → cr (direction j k) (direction j' k') = 0 → j = j' ∧ k = k') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) (x y : Idx P) (z : ℂ) (hx : z ∈ zf x.1.1.1 x.1.1.2 '' Uset P x)
    (hy : z ∈ zf y.1.1.1 y.1.1.2 '' Uset P y) : x = y := by
  obtain ⟨t, ⟨a1, a2, a3, a4⟩, rfl⟩ := hx
  obtain ⟨u, ⟨b1, b2, b3, b4⟩, e⟩ := hy
  have hpar : cr (direction x.1.1.1 x.1.1.2) (direction y.1.1.1 y.1.1.2) = 0 := by
    by_contra hc
    exact a3 ((memP P hP _ _).2 ⟨a2, _, _, e ▸ b2.trace, hc⟩)
  obtain ⟨⟨⟨j, k⟩, hk⟩, ⟨p, hp⟩⟩ := x
  obtain ⟨⟨⟨j', k'⟩, hk'⟩, ⟨p', hp'⟩⟩ := y
  obtain ⟨h1, h2⟩ := hover j j' k k' t u hk hk' a2 b2 e.symm hpar
  subst h1 h2
  have hut := zf_inj _ _ e
  subst hut
  simp only at a1 a4 b1 b4 a2 a3
  have : p = p' := by
    rcases lt_trichotomy p p' with h | h | h
    · rcases Finset.mem_insert.1 hp' with h0 | h0
      · rcases Finset.mem_insert.1 hp with h3 | h3
        · linarith
        · have := ((memP P hP _ _).1 h3).1.1; linarith
      · have := a4 p' h0 h; linarith
    · exact h
    · rcases Finset.mem_insert.1 hp with h0 | h0
      · rcases Finset.mem_insert.1 hp' with h3 | h3
        · linarith
        · have := ((memP P hP _ _).1 h3).1.1; linarith
      · have := b4 p h0 h; linarith
  subst this
  rfl

def gap (F : Set ℝ) (hF : F.Finite) (p : ℝ) : ∃ T, p < T ∧ ∀ q ∈ F, p < q → T ≤ q := by
  have hf : (F ∩ Set.Ioi p).Finite := hF.subset Set.inter_subset_left
  rcases (F ∩ Set.Ioi p).eq_empty_or_nonempty with h | h
  · exact ⟨p + 1, by linarith, fun q hq hpq => by
      have : q ∈ F ∩ Set.Ioi p := ⟨hq, hpq⟩
      rw [h] at this; exact absurd this (Set.notMem_empty _)⟩
  · obtain ⟨T, hT, hm⟩ := Set.exists_min_image _ id hf h
    exact ⟨T, hT.2, fun q hq hpq => hm q ⟨hq, hpq⟩⟩

def nonemptyU {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) (x : Idx P) : (Uset P x).Nonempty := by
  obtain ⟨⟨⟨j, k⟩, hk⟩, ⟨p, hp⟩⟩ := x
  have hB : (zf j k ⁻¹' Set.range source).Finite := (Set.finite_range source).preimage (zf_inj j k).injOn
  obtain ⟨T, hT, hTF⟩ := gap ((P (j, k) : Set ℝ) ∪ zf j k ⁻¹' Set.range source)
    ((P (j, k)).finite_toSet.union hB) p
  obtain ⟨t, h1, h2⟩ := exists_between hT
  have hpp : p = 0 ∨ IntT j k p := by
    rcases Finset.mem_insert.1 hp with h | h
    · exact Or.inl h
    · exact Or.inr ((memP P hP _ _).1 h).1
  have hp0 : 0 ≤ p := by rcases hpp with h | h; exacts [h.ge, h.1.le]
  refine ⟨t, h1, ⟨by linarith, fun i u hi hu hut e => ?_⟩, fun h => ?_, fun q hq hpq => ?_⟩
  · rcases le_or_gt u p with h | h
    · rcases hpp with h0 | h0
      · linarith
      · exact h0.2 i u hi hu h e
    · have := hTF u (Or.inr ⟨i, e.symm⟩) h; linarith
  · have := hTF t (Or.inl h) h1; linarith
  · exact h2.trans_le (hTF q (Or.inl hq) hpq)

def rayEdges_eq {n : ℕ} (hpart : ∀ (j : Fin 4) (k : Fin n) (t : ℝ), IntT j k t → ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t') (hover : ∀ (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ), kept (j, k) → kept (j', k') → IntT j k t → IntT j' k' t' → zf j k t = zf j' k' t' → cr (direction j k) (direction j' k') = 0 → j = j' ∧ k = k') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) : rayEdges n = Set.range (fun x : Idx P => zf x.1.1.1 x.1.1.2 '' Uset P x) := by
  have key := comp_part (drawing n \ vertices n) (fun x : Idx P => zf x.1.1.1 x.1.1.2 '' Uset P x) _
    (s_eq hpart P hP) (U_eq hpart P hP) (closedC P) (disjU hover P hP) (preconnU P)
  ext e
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := hz
    rw [s_eq hpart P hP] at hz'
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hz'
    exact ⟨x, (key x z hx).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := nonemptyU P hP x
    refine ⟨zf x.1.1.1 x.1.1.2 t, ?_, key x _ ⟨t, ht, rfl⟩⟩
    rw [s_eq hpart P hP]; exact Set.mem_iUnion.2 ⟨x, t, ht, rfl⟩

def U_inj {n : ℕ} (hover : ∀ (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ), kept (j, k) → kept (j', k') → IntT j k t → IntT j' k' t' → zf j k t = zf j' k' t' → cr (direction j k) (direction j' k') = 0 → j = j' ∧ k = k') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) : Function.Injective (fun x : Idx P => zf x.1.1.1 x.1.1.2 '' Uset P x) := by
  intro x y h
  obtain ⟨t, ht⟩ := nonemptyU P hP x
  exact disjU hover P hP x y (zf x.1.1.1 x.1.1.2 t) ⟨t, ht, rfl⟩ (by
    have : zf x.1.1.1 x.1.1.2 t ∈ zf x.1.1.1 x.1.1.2 '' Uset P x := ⟨t, ht, rfl⟩
    have h' : zf x.1.1.1 x.1.1.2 '' Uset P x = zf y.1.1.1 y.1.1.2 '' Uset P y := h
    rw [h'] at this; exact this)

def bdd_iff {n : ℕ} (P : Fin 4 × Fin n → Finset ℝ) (x : Idx P) : Bornology.IsBounded (zf x.1.1.1 x.1.1.2 '' Uset P x) ↔
    ¬ (Unb x.1.1.1 x.1.1.2 ∧ ∀ q ∈ P x.1.1, q ≤ x.2.1) := by
  constructor
  · rintro hb ⟨hu, hm⟩
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    set t := max 0 x.2.1 + max R 0 + 2
    have h1 := le_max_left 0 x.2.1
    have h2 := le_max_right 0 x.2.1
    have h3 := le_max_left R 0
    have h4 := le_max_right R 0
    have ht0 : 0 < t := by positivity
    have ht : t ∈ Uset P x := by
      refine ⟨by simp only [t]; linarith, ⟨ht0, fun i u hi hu0 _ => hu i u hi hu0⟩, fun h => ?_, fun q hq h => ?_⟩
      · have := hm _ h; simp only [t] at this; linarith
      · have := hm _ hq; linarith
    have := hR ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff] at this
    have h5 : dist (zf x.1.1.1 x.1.1.2 t) (zf x.1.1.1 x.1.1.2 0) = t := by
      rw [(zf_iso _ _).dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht0]
    rw [zf_zero, dist_eq_norm] at h5
    have h6 := norm_sub_le (zf x.1.1.1 x.1.1.2 t) (source x.1.1.1)
    rw [h5, source_norm] at h6
    simp only [t] at h6 this; linarith
  · intro h
    have : ∃ T, ∀ t ∈ Uset P x, t ≤ T := by
      rw [not_and_or] at h
      rcases h with h | h
      · simp only [Unb] at h
        push Not at h
        obtain ⟨i, u, hi, hu, e⟩ := h
        exact ⟨u, fun t ht => by by_contra hc; exact ht.2.1.2 i u hi hu (not_le.1 hc).le e⟩
      · push Not at h
        obtain ⟨q, hq, hpq⟩ := h
        exact ⟨q, fun t ht => (ht.2.2.2 q hq hpq).le⟩
    obtain ⟨T, hT⟩ := this
    refine ((isCompact_Icc (a := (0:ℝ)) (b := T)).image (zf_iso x.1.1.1 x.1.1.2).continuous).isBounded.subset ?_
    exact Set.image_mono fun t ht => ⟨ht.2.1.1.le, hT t ht⟩

open Classical in
def edgeCount_eq {n : ℕ} (hpart : ∀ (j : Fin 4) (k : Fin n) (t : ℝ), IntT j k t → ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t') (hover : ∀ (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ), kept (j, k) → kept (j', k') → IntT j k t → IntT j' k' t' → zf j k t = zf j' k' t' → cr (direction j k) (direction j' k') = 0 → j = j' ∧ k = k') (P : Fin 4 × Fin n → Finset ℝ) (hP : ∀ j k, (P (j, k) : Set ℝ) = PT j k) : edgeCount n = (∑ r : Fin 4 × Fin n, if kept r then (P r).card + 1 else 0) +
    (Finset.univ.filter (fun r : Fin 4 × Fin n => kept r ∧ Unb r.1 r.2)).card := by
  have hfin : (rayEdges n).Finite := by rw [rayEdges_eq hpart hover P hP]; exact Set.finite_range _
  have hc1 : (rayEdges n).ncard = ∑ r : Fin 4 × Fin n, if kept r then (P r).card + 1 else 0 := by
    rw [rayEdges_eq hpart hover P hP, ← Set.image_univ, Set.ncard_image_of_injective _ (U_inj hover P hP),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_filter]
    simp only [Fintype.card_coe]
    rw [← Finset.sum_subtype (Finset.univ.filter (fun r : Fin 4 × Fin n => kept r)) (p := kept) (by simp)
      (fun r => (insert 0 (P r) : Finset ℝ).card)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_insert_of_notMem]
    intro h; have := ((memP P hP _ _).1 h).1.1; linarith
  have hc2 : {e ∈ rayEdges n | ¬ Bornology.IsBounded e}.ncard =
      (Finset.univ.filter (fun r : Fin 4 × Fin n => kept r ∧ Unb r.1 r.2)).card := by
    have e1 : {e ∈ rayEdges n | ¬ Bornology.IsBounded e} =
        (fun x : Idx P => zf x.1.1.1 x.1.1.2 '' Uset P x) '' {x | Unb x.1.1.1 x.1.1.2 ∧ ∀ q ∈ P x.1.1, q ≤ x.2.1} := by
      rw [rayEdges_eq hpart hover P hP]
      ext e
      constructor
      · rintro ⟨⟨x, rfl⟩, h⟩
        rw [bdd_iff, not_not] at h
        exact ⟨x, h, rfl⟩
      · rintro ⟨x, h, rfl⟩
        refine ⟨⟨x, rfl⟩, ?_⟩
        rw [bdd_iff, not_not]; exact h
    rw [e1, Set.ncard_image_of_injective _ (U_inj hover P hP), ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun x _ => x.1.1) ?_ ?_ ?_
    · rintro x ⟨h1, _⟩; simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
      exact ⟨x.1.2, h1⟩
    · rintro ⟨⟨r, hr⟩, ⟨p, hp⟩⟩ ⟨⟨r', hr'⟩, ⟨p', hp'⟩⟩ ⟨_, h1⟩ ⟨_, h2⟩ h
      simp only at h h1 h2
      subst h
      have hp00 : ∀ p ∈ insert 0 (P r), 0 ≤ p := fun p hp => by
        rcases Finset.mem_insert.1 hp with h | h
        · exact h.ge
        · exact ((memP P hP _ _).1 h).1.1.le
      have a1 : p ≤ p' := by
        rcases Finset.mem_insert.1 hp with h | h
        · rw [h]; exact hp00 _ hp'
        · exact h2 _ h
      have a2 : p' ≤ p := by
        rcases Finset.mem_insert.1 hp' with h | h
        · rw [h]; exact hp00 _ hp
        · exact h1 _ h
      have := le_antisymm a1 a2
      subst this; rfl
    · rintro r hr
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hr
      obtain ⟨p, hp, hm⟩ := Finset.exists_max_image (insert 0 (P r)) id ⟨0, by simp⟩
      exact ⟨⟨⟨r, hr.1⟩, ⟨p, hp⟩⟩, ⟨hr.2, fun q hq => hm q (Finset.mem_insert_of_mem hq)⟩, rfl⟩
  have hfin2 : {e ∈ rayEdges n | ¬ Bornology.IsBounded e}.Finite := hfin.subset (Set.sep_subset _ _)
  unfold edgeCount
  simp only
  rw [Set.ncard_union_eq ?_ (hfin.image _) (hfin2.image _), Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective, hc1, hc2]
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
  exact absurd h (by simp)

end main
end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

noncomputable def sn (n : ℕ) (x : ℤ) : ℝ := Real.sin (Real.pi * x / (4 * n))
noncomputable def E (n : ℕ) (x : ℤ) : ℂ := Complex.exp (((Real.pi * x / (4 * n) : ℝ) : ℂ) * Complex.I)

def E_re (n : ℕ) (x : ℤ) : (E n x).re = Real.cos (Real.pi * x / (4 * n)) := by
  rw [E, Complex.exp_ofReal_mul_I_re]
def E_im (n : ℕ) (x : ℤ) : (E n x).im = Real.sin (Real.pi * x / (4 * n)) := by
  rw [E, Complex.exp_ofReal_mul_I_im]

def cr_E (n : ℕ) (x y : ℤ) : cr (E n x) (E n y) = sn n (y - x) := by
  simp only [cr, E_re, E_im, sn]
  rw [show Real.pi * ((y - x : ℤ) : ℝ) / (4 * n) = Real.pi * y / (4 * n) - Real.pi * x / (4 * n) by push_cast; grind,
    Real.sin_sub]; grind

def E_add (n : ℕ) (x y : ℤ) : E n (x + y) = E n x * E n y := by
  rw [E, E, E, ← Complex.exp_add]; congr 1; push_cast; grind

def E_norm (n : ℕ) (x : ℤ) : ‖E n x‖ = 1 := by rw [E, Complex.norm_exp_ofReal_mul_I]

section

def E_mul_n {n : ℕ} (hn : 0 < n) (m : ℤ) : E n (m * n) = Complex.exp (((Real.pi * m / 4 : ℝ) : ℂ) * Complex.I) := by
  have : (n : ℝ) ≠ 0 := by positivity
  rw [E]; congr 3; push_cast; field_simp

def E_source {n : ℕ} (hn : 0 < n) (j : Fin 4) : source j = E n (2 * j.val * n) := by
  rw [E_mul_n hn]
  have h (m : ℝ) (c s : ℝ) (h1 : Real.cos m = c) (h2 : Real.sin m = s) :
    Complex.exp ((m : ℂ) * Complex.I) = ⟨c, s⟩ := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, h1]
      · rw [Complex.exp_ofReal_mul_I_im, h2]
  fin_cases j
  · rw [h _ 1 0 (by simp) (by simp)]; rfl
  · rw [show Real.pi * ((2 * ((⟨1, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi / 2 by push_cast; grind,
      h _ 0 1 (by simp) (by simp)]; rfl
  · rw [show Real.pi * ((2 * ((⟨2, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi by push_cast; grind,
      h _ (-1) 0 (by simp) (by simp)]
    apply Complex.ext <;> simp [source]
  · rw [show Real.pi * ((2 * ((⟨3, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi / 2 + Real.pi by push_cast; grind,
      h _ 0 (-1) (by rw [Real.cos_add_pi]; simp) (by rw [Real.sin_add_pi]; simp)]
    apply Complex.ext <;> simp [source]

def dir_E {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) : direction j k = E n (2 * j.val * n + 8 * k.val) := by
  rw [E_add, ← E_source hn, direction]
  simp only [E]
  congr 2
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; grind

def E_eq_iff {n : ℕ} (hn : 0 < n) (x y : ℤ) : E n x = E n y ↔ (8 * (n : ℤ)) ∣ x - y := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [E, E, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : (x : ℂ) = y + 8 * n * m := by
      push_cast at hm
      have hI := Complex.I_ne_zero
      field_simp at hm
      linear_combination hm
    have : (x : ℤ) = y + 8 * n * m := by exact_mod_cast this
    grind
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : x = y + 8 * n * m := by grind
    subst this
    push_cast; field_simp; grind

def E_neg_iff {n : ℕ} (hn : 0 < n) (x y : ℤ) : E n x = - E n y ↔ (8 * (n : ℤ)) ∣ x - y - 4 * n := by
  have : E n (y + 4 * n) = - E n y := by
    rw [E_add, E_mul_n hn]
    push_cast
    rw [show (Real.pi : ℂ) * 4 / 4 * Complex.I = Real.pi * Complex.I by grind, Complex.exp_pi_mul_I]; grind
  rw [← this, E_eq_iff hn, sub_sub]

def sn_zero_iff {n : ℕ} (hn : 0 < n) (x : ℤ) : sn n x = 0 ↔ (4 * (n : ℤ)) ∣ x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sn, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hpi := Real.pi_ne_zero
    field_simp at hm
    have : (x : ℝ) = 4 * n * m := by grind
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast; field_simp

def sn_shift {n : ℕ} (hn : 0 < n) (x : ℤ) : sn n (x + 4 * n) = - sn n x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sn, sn, ← Real.sin_add_pi]; congr 1; push_cast; field_simp

def sn_pos_aux {n : ℕ} (hn : 0 < n) (x : ℤ) (h0 : 0 < x) (h1 : x < 4 * n) : 0 < sn n x := by
  have hn' : (0 : ℝ) < n := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0:ℝ) < x := by exact_mod_cast h0
    have := Real.pi_pos
    positivity
  · have : (x:ℝ) < 4 * n := by exact_mod_cast h1
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left this Real.pi_pos

def sn_pos_iff {n : ℕ} (hn : 0 < n) (x : ℤ) (h1 : -8 * (n:ℤ) < x) (h2 : x < 16 * n) :
    0 < sn n x ↔ (0 < x ∧ x < 4 * n) ∨ (8 * n < x ∧ x < 12 * n) ∨ (-8 * (n:ℤ) < x ∧ x < -4 * n) := by
  have s0 := sn_zero_iff hn x
  have pos : ∀ y : ℤ, 0 < y → y < 4 * n → 0 < sn n y := sn_pos_aux hn
  have sh : ∀ y : ℤ, sn n (y + 4 * n) = - sn n y := sn_shift hn
  have sh' : ∀ y : ℤ, sn n (y - 4 * n) = - sn n y := fun y => by
    have := sh (y - 4 * n); rw [sub_add_cancel] at this; grind
  have z : ∀ m : ℤ, x = m * (4 * n) → sn n x = 0 := fun m h => s0.2 ⟨m, by rw [h]; grind⟩
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  rcases lt_trichotomy x (-4 * n) with h | h | h
  · have := pos (x + 4 * n + 4 * n) (by lia) (by lia)
    rw [sh, sh] at this
    exact ⟨fun _ => by lia, fun _ => by grind⟩
  · have := z (-1) (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  rcases lt_trichotomy x 0 with h | h | h
  · have := pos (x + 4 * n) (by lia) (by lia)
    rw [sh] at this
    exact ⟨fun _ => by grind, fun _ => by lia⟩
  · have := z 0 (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  rcases lt_trichotomy x (4 * n) with h | h | h
  · exact ⟨fun _ => by lia, fun _ => pos x (by lia) (by lia)⟩
  · have := z 1 (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  rcases lt_trichotomy x (8 * n) with h | h | h
  · have := pos (x - 4 * n) (by lia) (by lia)
    rw [sh'] at this
    exact ⟨fun _ => by grind, fun _ => by lia⟩
  · have := z 2 (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  rcases lt_trichotomy x (12 * n) with h | h | h
  · have := pos (x - 4 * n - 4 * n) (by lia) (by lia)
    rw [sh', sh'] at this
    exact ⟨fun _ => by lia, fun _ => by grind⟩
  · have := z 3 (by rw [h]; grind); rw [this]; exact ⟨fun h => absurd h (lt_irrefl _), fun _ => by lia⟩
  · have := pos (x - 4 * n - 4 * n - 4 * n) (by lia) (by lia)
    rw [sh', sh', sh'] at this
    exact ⟨fun _ => by grind, fun _ => by lia⟩

def sn_neg_iff {n : ℕ} (hn : 0 < n) (x : ℤ) (h1 : -8 * (n:ℤ) < x) (h2 : x < 12 * n) :
    sn n x < 0 ↔ (-4 * (n:ℤ) < x ∧ x < 0) ∨ (4 * n < x ∧ x < 8 * n) := by
  have := sn_shift hn x
  have h3 := sn_pos_iff hn (x + 4 * n) (by lia) (by lia)
  rw [this] at h3
  rw [← neg_pos, h3]; lia
end

noncomputable def rr (d : Fin 4) : ℝ := if d = 2 then 2 else √2

def rr_pos (d : Fin 4) : 0 < rr d := by unfold rr; split_ifs <;> positivity

def source_mul (i j : Fin 4) : source (i + j) = source i * source j := by
  fin_cases i <;> fin_cases j <;> simp [source]

def source_inj {i j : Fin 4} (h : source i = source j) : i = j := by
  revert h
  fin_cases i <;> fin_cases j <;> norm_num [source, Complex.ext_iff]

def source_ne (j : Fin 4) : source j ≠ 0 := fun h => by
  have := source_norm j; rw [h] at this; simp at this

section

def source_sub_one {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) : source d - 1 = rr d * E n ((2 + d.val) * n) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, E_mul_n hn, Complex.exp_ofReal_mul_I_re]
    fin_cases d
    · exact absurd rfl hd
    · rw [show Real.pi * ((2 + ((⟨1, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi - Real.pi / 4 by push_cast; grind,
        Real.cos_pi_sub, Real.cos_pi_div_four]
      simp [source, rr]; grind
    · rw [show Real.pi * ((2 + ((⟨2, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi by push_cast; grind, Real.cos_pi]
      simp [source, rr]; norm_num
    · rw [show Real.pi * ((2 + ((⟨3, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi / 4 + Real.pi by push_cast; grind,
        Real.cos_add_pi, Real.cos_pi_div_four]
      simp [source, rr]; grind
  · rw [Complex.im_ofReal_mul, E_mul_n hn, Complex.exp_ofReal_mul_I_im]
    fin_cases d
    · exact absurd rfl hd
    · rw [show Real.pi * ((2 + ((⟨1, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi - Real.pi / 4 by push_cast; grind,
        Real.sin_pi_sub, Real.sin_pi_div_four]
      simp [source, rr]; grind
    · rw [show Real.pi * ((2 + ((⟨2, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi by push_cast; grind, Real.sin_pi]
      simp [source]
    · rw [show Real.pi * ((2 + ((⟨3, by norm_num⟩ : Fin 4).val : ℤ) : ℤ) : ℝ) / 4 = Real.pi / 4 + Real.pi by push_cast; grind,
        Real.sin_add_pi, Real.sin_pi_div_four]
      simp [source, rr]; grind

/-- difference of sources -/
def source_sub {n : ℕ} (hn : 0 < n) (j d : Fin 4) (hd : d ≠ 0) :
    source (j + d) - source j = rr d * E n (2 * j.val * n + (2 + d.val) * n) := by
  rw [E_add, ← E_source hn, source_mul]
  linear_combination source j * source_sub_one hn d hd

def dir_rot {n : ℕ} (i j : Fin 4) (k : Fin n) : direction (i + j) k = source j * direction i k := by
  simp only [direction, source_mul]; grind

def zf_rot {n : ℕ} (hn : 0 < n) (i j : Fin 4) (k : Fin n) (t : ℝ) : zf (i + j) k t = source j * zf i k t := by
  simp only [zf, dir_rot, source_mul]; grind

def zf_hit {n : ℕ} (hn : 0 < n) (j d : Fin 4) (hd : d ≠ 0) (k : Fin n) (u : ℝ) (hu : 0 < u) :
    zf j k u = source (j + d) ↔ 8 * k.val = (2 + d.val) * n ∧ u = rr d := by
  have hs := source_sub hn j d hd
  have hz : zf j k u = source (j + d) ↔ (u : ℂ) * E n (2 * j.val * n + 8 * k.val) = rr d * E n (2 * j.val * n + (2 + d.val) * n) := by
    rw [← hs, zf, dir_E hn]; constructor <;> intro h <;> linear_combination h
  rw [hz]
  constructor
  · intro h
    have h1 : u = rr d := by
      have := congrArg norm h
      rwa [norm_mul, norm_mul, E_norm, E_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hu.le, Real.norm_of_nonneg (rr_pos d).le] at this
    refine ⟨?_, h1⟩
    rw [h1] at h
    have h2 := mul_left_cancel₀ (by exact_mod_cast (rr_pos d).ne') h
    rw [E_eq_iff hn] at h2
    obtain ⟨m, hm⟩ := h2
    have hk := k.2
    have hd1 : d.val ≤ 3 := by lia
    have hn' : (0:ℤ) < n := by exact_mod_cast hn
    have hb1 : ((2 + d.val : ℕ) : ℤ) * n ≤ 5 * n := by gcongr; omega
    have hb0 : 0 ≤ ((2 + d.val : ℕ) : ℤ) * n := by positivity
    have e : (8 * (k.val : ℤ)) - ((2 + d.val : ℕ) : ℤ) * n = 8 * n * m := by push_cast; grind
    have hm1 : m < 1 := by
      by_contra hc
      have : 8 * (n:ℤ) * 1 ≤ 8 * n * m := by gcongr; lia
      omega
    have hm2 : -1 < m := by
      by_contra hc
      have : 8 * (n:ℤ) * m ≤ 8 * n * (-1) := by gcongr; lia
      lia
    have : m = 0 := by lia
    subst this
    have : (8 * (k.val : ℤ)) = ((2 + d.val : ℕ) : ℤ) * n := by grind
    exact_mod_cast this
  · rintro ⟨h1, rfl⟩
    have : (8 * (k.val : ℤ)) = (2 + d.val) * n := by exact_mod_cast h1
    rw [this]

def fin4_sub (i j : Fin 4) : i = j + (i - j) := by simp

def IntT_iff {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) (t : ℝ) : IntT j k t ↔
    0 < t ∧ ∀ d : Fin 4, d ≠ 0 → 8 * k.val = (2 + d.val) * n → t < rr d := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun d hd hk => ?_⟩
    by_contra hc
    exact h (j + d) (rr d) (by simpa using hd) (rr_pos d) (not_lt.1 hc) ((zf_hit hn j d hd k _ (rr_pos d)).2 ⟨hk, rfl⟩)
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun i u hi hu hut e => ?_⟩
    have hd : i - j ≠ 0 := sub_ne_zero.2 hi
    rw [fin4_sub i j, zf_hit hn j _ hd k u hu] at e
    have := h _ hd e.1
    grind [e.2]

def Unb_iff {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) : Unb j k ↔ 8 * k.val ≠ 3 * n ∧ 8 * k.val ≠ 4 * n ∧ 8 * k.val ≠ 5 * n := by
  constructor
  · intro h
    have key : ∀ d : Fin 4, d ≠ 0 → 8 * k.val ≠ (2 + d.val) * n := fun d hd e =>
      h (j + d) (rr d) (by simpa using hd) (rr_pos d) ((zf_hit hn j d hd k _ (rr_pos d)).2 ⟨e, rfl⟩)
    exact ⟨key 1 (by decide), key 2 (by decide), key 3 (by decide)⟩
  · rintro ⟨h1, h2, h3⟩ i u hi hu e
    have hd : i - j ≠ 0 := sub_ne_zero.2 hi
    rw [fin4_sub i j, zf_hit hn j _ hd k u hu] at e
    generalize i - j = d at hd e
    fin_cases d
    · exact hd rfl
    · exact h1 e.1
    · exact h2 e.1
    · exact h3 e.1

def hover_thm {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k k' : Fin n) (t t' : ℝ) (hk : kept (j, k)) (hk' : kept (j', k'))
    (hi : IntT j k t) (hi' : IntT j' k' t')
    (e : zf j k t = zf j' k' t') (hc : cr (direction j k) (direction j' k') = 0) : j = j' ∧ k = k' := by
  have hpm : direction j' k' = direction j k ∨ direction j' k' = - direction j k := by
    rw [dir_E hn, dir_E hn] at hc ⊢
    rw [cr_E, sn_zero_iff hn] at hc
    obtain ⟨m, hm⟩ := hc
    rw [E_eq_iff hn, E_neg_iff hn, hm]
    rcases Int.even_or_odd' m with ⟨c, rfl | rfl⟩
    · left; exact ⟨c, by grind⟩
    · right; exact ⟨c, by grind⟩
  simp only [zf] at e
  by_cases hj : j = j'
  · subst hj
    refine ⟨rfl, ?_⟩
    rcases hpm with h | h
    · rw [dir_E hn, dir_E hn, E_eq_iff hn] at h
      obtain ⟨m, hm⟩ := h
      have := k.2; have := k'.2
      have e2 : (k'.val : ℤ) - k.val = n * m := by grind
      have hn' : (0:ℤ) < n := by exact_mod_cast hn
      have hm1 : m < 1 := by
        by_contra hc
        have : (n:ℤ) * 1 ≤ n * m := by gcongr; lia
        omega
      have hm2 : -1 < m := by
        by_contra hc
        have : (n:ℤ) * m ≤ n * (-1) := by gcongr; lia
        omega
      have : m = 0 := by lia
      subst this
      exact Fin.ext (by lia)
    · rw [h] at e
      have h3 : ((t + t' : ℝ) : ℂ) * direction j k = 0 := by push_cast; linear_combination e
      rcases mul_eq_zero.1 h3 with h4 | h4
      · have : t + t' = 0 := by exact_mod_cast h4
        have := hi.1; have := hi'.1; grind
      · have := dir_norm j k; rw [h4] at this; simp at this
  · exfalso
    rcases hpm with h | h
    · rw [h] at e
      rcases lt_trichotomy t t' with h1 | h1 | h1
      · refine hi'.2 j (t' - t) hj (by grind) (by have := hi.1; grind) ?_
        rw [zf, h]; push_cast; linear_combination -e
      · rw [h1] at e; exact hj (source_inj (add_right_cancel e))
      · refine hi.2 j' (t - t') (Ne.symm hj) (by grind) (by have := hi'.1; grind) ?_
        rw [zf]; push_cast; linear_combination e
    · rw [h] at e
      have hp : 0 < t + t' := by have := hi.1; have := hi'.1; grind
      have e1 : zf j k (t + t') = source (j + (j' - j)) := by
        rw [zf, ← fin4_sub]; push_cast; linear_combination e
      have e2 : zf j' k' (t + t') = source (j' + (j - j')) := by
        rw [zf, ← fin4_sub, h]; push_cast; linear_combination -e
      rw [zf_hit hn _ _ (sub_ne_zero.2 (Ne.symm hj)) _ _ hp] at e1
      rw [zf_hit hn _ _ (sub_ne_zero.2 hj) _ _ hp] at e2
      replace e1 := e1.1
      replace e2 := e2.1
      simp only [kept] at hk hk'
      have key : ∀ j j' : Fin 4, j ≠ j' → ((j' - j).val = 1 ∧ (j - j').val = 3) ∨
        ((j' - j).val = 2 ∧ (j - j').val = 2 ∧ (2 ≤ j.val ∨ 2 ≤ j'.val)) ∨ ((j' - j).val = 3 ∧ (j - j').val = 1) := by decide
      rcases key j j' hj with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩ <;> rw [a] at e1 <;> rw [b] at e2 <;> lia

def hpart_thm {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) (t : ℝ) (hi : IntT j k t) :
    ∃ (j' : Fin 4) (k' : Fin n) (t' : ℝ), kept (j', k') ∧ IntT j' k' t' ∧ zf j k t = zf j' k' t' := by
  have core : ∀ (d : Fin 4) (hd : d ≠ 0) (k' : Fin n), 8 * k.val = (2 + d.val) * n → 8 * k'.val = (2 + (-d).val) * n →
      IntT (j + d) k' (rr d - t) ∧ zf j k t = zf (j + d) k' (rr d - t) := by
    intro d hd k' h1 h2
    have e1 := (zf_hit hn j d hd k _ (rr_pos d)).2 ⟨h1, rfl⟩
    have hr : rr (-d) = rr d := by
      have h2 : ∀ d : Fin 4, (-d = 2) ↔ d = 2 := by decide
      simp only [rr, h2]
    have e2 := (zf_hit hn (j + d) (-d) (neg_ne_zero.2 hd) k' _ (rr_pos _)).2 ⟨h2, rfl⟩
    rw [hr, add_neg_cancel_right] at e2
    have ht := ((IntT_iff hn _ _ _).1 hi).2 d hd h1
    simp only [zf] at e1 e2
    have hdd : (rr d : ℂ) * (direction j k + direction (j + d) k') = 0 := by linear_combination e1 + e2
    have hdd' : direction (j + d) k' = - direction j k := by
      rcases mul_eq_zero.1 hdd with h | h
      · exact absurd (by exact_mod_cast h) (rr_pos d).ne'
      · linear_combination h
    refine ⟨(IntT_iff hn _ _ _).2 ⟨by grind, fun d' hd' h' => ?_⟩, ?_⟩
    · have : d' = -d := by
        rw [h2] at h'
        have := Nat.eq_of_mul_eq_mul_right hn h'
        exact Fin.ext (by lia)
      rw [this, hr]; grind [hi.1]
    · simp only [zf, hdd']; push_cast; linear_combination e1
  by_cases hk : kept (j, k)
  · exact ⟨j, k, t, hk, hi, rfl⟩
  · simp only [kept, not_and_or, not_not, not_or, not_lt] at hk
    rcases hk with hk | ⟨hk, hj⟩
    · have hk3 : 8 * (3 * (n / 8)) = 3 * n := by lia
      obtain ⟨h1, h2⟩ := core 3 (by decide) ⟨3 * (n / 8), by lia⟩ hk (by exact hk3)
      refine ⟨_, _, _, ?_, h1, h2⟩
      simp only [kept]; constructor
      · lia
      · left; lia
    · obtain ⟨h1, h2⟩ := core 2 (by decide) k (by show 8 * k.val = 4 * n; lia) (by show 8 * k.val = 4 * n; lia)
      refine ⟨_, _, _, ?_, h1, h2⟩
      simp only [kept]; constructor
      · lia
      · right
        clear * - hj
        revert hj; fin_cases j <;> simp

def trace_rot {n : ℕ} (hn : 0 < n) (i j : Fin 4) (k : Fin n) (z : ℂ) (h : z ∈ trace i k) : source j * z ∈ trace (i + j) k := by
  obtain ⟨t, ht, e, hb⟩ := h
  refine ⟨t, ht, ?_, fun i' u hi hu hut e' => ?_⟩
  · rw [e, source_mul, dir_rot]; grind
  · refine hb (i' - j) u (fun h => hi (by rw [← h]; simp)) hu hut ?_
    have h1 : source j * source (-j) = 1 := by rw [← source_mul]; simp [source]
    have e2 : source (i' - j) = source (-j) * source i' := by rw [← source_mul, sub_eq_neg_add]
    rw [e2, ← e', source_mul, dir_rot]
    linear_combination (-(source i + u * direction i k)) * h1

def cr_rot (j : Fin 4) (u v : ℂ) : cr (source j * u) (source j * v) = cr u v := by
  have h : (source j).re * (source j).re + (source j).im * (source j).im = 1 := by
    have := Complex.sq_norm (source j); rw [source_norm, Complex.normSq_apply] at this; grind
  simp only [cr, Complex.mul_re, Complex.mul_im]
  linear_combination (u.re * v.im - u.im * v.re) * h

def PT_rot_le {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k : Fin n) : PT j k ⊆ PT (j + j') k := by
  rintro t ⟨h1, i, l, h2, h3⟩
  refine ⟨(IntT_iff hn _ _ _).2 ((IntT_iff hn _ _ _).1 h1), i + j', l, ?_, ?_⟩
  · rw [zf_rot hn]; exact trace_rot hn _ _ _ _ h2
  · rw [dir_rot, dir_rot, cr_rot]; exact h3

def PT_rot {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) : PT j k = PT 0 k := by
  apply Set.Subset.antisymm
  · have := PT_rot_le hn j (-j) k; simpa using this
  · have := PT_rot_le hn 0 j k; simpa using this
end
end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def cr_mulr (r : ℝ) (u v : ℂ) : cr (r * u) v = r * cr u v := by
  simp [cr]; grind
def cr_mulr' (r : ℝ) (u v : ℂ) : cr u (r * v) = r * cr u v := by
  simp [cr]; grind

def cram {A F w : ℂ} {t u : ℝ} (h : (t : ℂ) * A = w + u * F) :
    t * cr A F = cr w F ∧ u * cr A F = cr w A := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  simp only [cr]
  constructor
  · linear_combination F.im * h1 - F.re * h2
  · linear_combination A.im * h1 - A.re * h2

def cram' {A F w : ℂ} {t u : ℝ} (h0 : cr A F ≠ 0) (h1 : t * cr A F = cr w F) (h2 : u * cr A F = cr w A) :
    (t : ℂ) * A = w + u * F := by
  simp only [cr] at *
  apply Complex.ext
  · simp
    apply mul_right_cancel₀ h0
    linear_combination A.re * h1 - F.re * h2
  · simp
    apply mul_right_cancel₀ h0
    linear_combination A.im * h1 - F.im * h2

def sn_neg (n : ℕ) (x : ℤ) : sn n (-x) = - sn n x := by
  rw [sn, sn, ← Real.sin_neg]; congr 1; push_cast; grind
def fin4_add : ∀ d e : Fin 4, d ≠ 0 → d + e = 0 → d.val + e.val = 4 := by decide

/-- sign form of the hit condition -/
def hitS (n : ℕ) (d : Fin 4) (k l : ℕ) : Prop :=
  let a : ℤ := 8 * k
  let f : ℤ := 2 * d.val * n + 8 * l
  let s1 := sn n (f - a)
  let s2 := sn n (f - (2 + d.val) * n)
  let s3 := sn n (a - (2 + d.val) * n)
  ((0 < s1 ∧ 0 < s2 ∧ 0 < s3) ∨ (s1 < 0 ∧ s2 < 0 ∧ s3 < 0)) ∧
  (∀ e : Fin 4, e ≠ 0 → e ≠ d → 8 * k = (2 + e.val) * n → 0 < sn n (f - (2 * d.val * n + (2 + (e - d).val) * n)) * s1) ∧
  (∀ e : Fin 4, e ≠ 0 → d + e ≠ 0 → 8 * l = (2 + e.val) * n → 0 < sn n ((2 + (d + e).val) * n - a) * s1)

def pos_of_mul {r x s : ℝ} {p : ℝ} (hp : 0 < p) (hr : 0 < r) (h : x * s = r * p * s) (hs : s ≠ 0) : 0 < x := by
  have := mul_right_cancel₀ hs h
  rw [this]; positivity

def hit_iff {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) (k l : Fin n) (t : ℝ) :
    (IntT 0 k t ∧ zf 0 k t ∈ trace d l ∧ cr (direction 0 k) (direction d l) ≠ 0) ↔
    hitS n d k.val l.val ∧ t * sn n (2 * d.val * n + 8 * l.val - 8 * k.val) = rr d * sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) := by
  have hA : direction (0 : Fin 4) k = E n (8 * k.val) := by rw [dir_E hn]; simp
  have hF := dir_E hn d l
  have hw := source_sub_one hn d hd
  have c1 : cr (E n (8 * k.val)) (E n (2 * d.val * n + 8 * l.val)) = sn n (2 * d.val * n + 8 * l.val - 8 * k.val) := cr_E _ _ _
  have c2 : cr (source d - 1) (E n (2 * d.val * n + 8 * l.val)) = rr d * sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) := by
    rw [hw, cr_mulr, cr_E]
  have c3 : cr (source d - 1) (E n (8 * k.val)) = rr d * sn n (8 * k.val - (2 + d.val) * n) := by
    rw [hw, cr_mulr, cr_E]
  have s0 : source 0 = 1 := rfl
  have hzk : ∀ t : ℝ, zf 0 k t = 1 + t * E n (8 * k.val) := fun t => by rw [zf, hA, s0]
  have hzl : ∀ t : ℝ, zf d l t = source d + t * E n (2 * d.val * n + 8 * l.val) := fun t => by rw [zf, hF]
  have hr := rr_pos d
  -- blocking identities
  have b1 : ∀ e : Fin 4, e ≠ 0 → e ≠ d → 8 * k.val = (2 + e.val) * n → ∀ t u : ℝ,
      (t : ℂ) * E n (8 * k.val) = (source d - 1) + u * E n (2 * d.val * n + 8 * l.val) →
      (rr e - t) * sn n (2 * d.val * n + 8 * l.val - 8 * k.val) =
        rr (e - d) * sn n (2 * d.val * n + 8 * l.val - (2 * d.val * n + (2 + (e - d).val) * n)) := by
    intro e he hed hk t u h
    have h1 := source_sub hn d (e - d) (sub_ne_zero.2 hed)
    rw [← fin4_sub] at h1
    have h2 := (zf_hit hn 0 e he k _ (rr_pos e)).2 ⟨hk, rfl⟩
    rw [hzk, zero_add] at h2
    have : ((rr e - t : ℝ) : ℂ) * E n (8 * k.val) = (source e - source d) + ((-u : ℝ) : ℂ) * E n (2 * d.val * n + 8 * l.val) := by
      push_cast; linear_combination h2 - h
    have hc := (cram this).1
    rwa [h1, cr_mulr, cr_E, cr_E] at hc
  have b2 : ∀ e : Fin 4, e ≠ 0 → d + e ≠ 0 → 8 * l.val = (2 + e.val) * n → ∀ t u : ℝ,
      (t : ℂ) * E n (8 * k.val) = (source d - 1) + u * E n (2 * d.val * n + 8 * l.val) →
      (rr e - u) * sn n (2 * d.val * n + 8 * l.val - 8 * k.val) =
        rr (d + e) * sn n ((2 + (d + e).val) * n - 8 * k.val) := by
    intro e he hed hl t u h
    have h1 := source_sub_one hn (d + e) hed
    have h2 := (zf_hit hn d e he l _ (rr_pos e)).2 ⟨hl, rfl⟩
    rw [hzl] at h2
    have : ((t : ℝ) : ℂ) * E n (8 * k.val) = (source (d + e) - 1) + ((u - rr e : ℝ) : ℂ) * E n (2 * d.val * n + 8 * l.val) := by
      push_cast; linear_combination h + h2
    have hc := (cram this).2
    rw [h1, cr_mulr, cr_E, cr_E, ← neg_sub ((2 + ((d + e).val : ℤ)) * n) (8 * k.val), sn_neg] at hc
    grind
  rw [hA, hF, c1]
  simp only [hitS]
  constructor
  · rintro ⟨hi, htr, hc⟩
    obtain ⟨u, hu, e⟩ := trace_int htr hi.ne
    have h : (t : ℂ) * E n (8 * k.val) = (source d - 1) + u * E n (2 * d.val * n + 8 * l.val) := by
      rw [hzk, hzl] at e; linear_combination e
    obtain ⟨e1, e2⟩ := cram h
    rw [c1, c2] at e1
    rw [c1, c3] at e2
    rw [IntT_iff hn] at hi hu
    refine ⟨⟨?_, fun e he hed hk => ?_, fun e he hed hl => ?_⟩, e1⟩
    · rcases lt_or_gt_of_ne hc with h1 | h1
      · right
        refine ⟨h1, ?_, ?_⟩
        · have : rr d * sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) < 0 := e1 ▸ mul_neg_of_pos_of_neg hi.1 h1
          exact (pos_iff_neg_of_mul_neg this).1 hr
        · have : rr d * sn n (8 * k.val - (2 + d.val) * n) < 0 := e2 ▸ mul_neg_of_pos_of_neg hu.1 h1
          exact (pos_iff_neg_of_mul_neg this).1 hr
      · left
        refine ⟨h1, ?_, ?_⟩
        · have : 0 < rr d * sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) := e1 ▸ mul_pos hi.1 h1
          exact (pos_iff_pos_of_mul_pos this).1 hr
        · have : 0 < rr d * sn n (8 * k.val - (2 + d.val) * n) := e2 ▸ mul_pos hu.1 h1
          exact (pos_iff_pos_of_mul_pos this).1 hr
    · have h1 := b1 e he hed hk t u h
      have h2 := hi.2 e he hk
      have h3 := mul_pos (sub_pos.2 h2) (mul_self_pos.2 hc)
      rw [← mul_assoc, h1, mul_assoc] at h3
      exact (pos_iff_pos_of_mul_pos h3).1 (rr_pos _)
    · have h1 := b2 e he hed hl t u h
      have h2 := hu.2 e he hl
      have h3 := mul_pos (sub_pos.2 h2) (mul_self_pos.2 hc)
      rw [← mul_assoc, h1, mul_assoc] at h3
      exact (pos_iff_pos_of_mul_pos h3).1 (rr_pos _)
  · rintro ⟨⟨hs, hb1, hb2⟩, e1⟩
    have hc : sn n (2 * d.val * n + 8 * l.val - 8 * k.val) ≠ 0 := by
      rcases hs with h | h
      · exact h.1.ne'
      · exact h.1.ne
    obtain ⟨u, hu⟩ : ∃ u, u = rr d * sn n (8 * k.val - (2 + d.val) * n) / sn n (2 * d.val * n + 8 * l.val - 8 * k.val) := ⟨_, rfl⟩
    have e2 : u * sn n (2 * d.val * n + 8 * l.val - 8 * k.val) = rr d * sn n (8 * k.val - (2 + d.val) * n) := by
      rw [hu, div_mul_cancel₀ _ hc]
    have h : (t : ℂ) * E n (8 * k.val) = (source d - 1) + u * E n (2 * d.val * n + 8 * l.val) := by
      apply cram'
      · rwa [c1]
      · rw [c1, c2, e1]
      · rw [c1, c3, e2]
    have ht0 : 0 < t := by
      rcases hs with h | h
      · exact (pos_iff_pos_of_mul_pos (e1 ▸ mul_pos hr h.2.1)).2 h.1
      · by_contra hcc
        have := mul_neg_of_pos_of_neg hr h.2.1
        rw [← e1] at this
        have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hcc) h.1.le
        grind
    have hu0 : 0 < u := by
      rcases hs with h | h
      · exact (pos_iff_pos_of_mul_pos (e2 ▸ mul_pos hr h.2.2)).2 h.1
      · by_contra hcc
        have := mul_neg_of_pos_of_neg hr h.2.2
        rw [← e2] at this
        have := mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hcc) h.1.le
        grind
    have sq : ∀ x y z w : ℝ, 0 < z → 0 < w * y → x * y = z * w → 0 < x := by
      intro x y z w hz hw e
      have : 0 < x * (y * y) := by rw [← mul_assoc, e, mul_assoc]; positivity
      by_contra hcc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcc) (mul_self_nonneg y)
      grind
    have hik : IntT 0 k t := by
      rw [IntT_iff hn]
      refine ⟨ht0, fun e he hk => ?_⟩
      by_cases hed : e = d
      · exfalso
        subst hed
        have : sn n (8 * k.val - (2 + e.val) * n) = 0 := by
          rw [sn_zero_iff hn]; exact ⟨0, by rw [mul_zero, sub_eq_zero]; exact_mod_cast hk⟩
        rw [this] at hs
        rcases hs with h | h <;> exact absurd h.2.2 (lt_irrefl _)
      · have := sq _ _ _ _ (rr_pos _) (hb1 e he hed hk) (b1 e he hed hk t u h)
        grind
    have hil : IntT d l u := by
      rw [IntT_iff hn]
      refine ⟨hu0, fun e he hl => ?_⟩
      by_cases hed : d + e = 0
      · exfalso
        have : sn n (2 * d.val * n + 8 * l.val - (2 + d.val) * n) = 0 := by
          rw [sn_zero_iff hn]
          have h4 : d.val + e.val = 4 := by
            exact fin4_add _ _ hd hed
          have hl' : (8 * (l.val : ℤ)) = (2 + e.val) * n := by exact_mod_cast hl
          have h4' : (d.val : ℤ) + e.val = 4 := by exact_mod_cast h4
          refine ⟨1, ?_⟩
          rw [hl']
          linear_combination (n : ℤ) * h4'
        rw [this] at hs
        rcases hs with h | h <;> exact absurd h.2.1 (lt_irrefl _)
      · have := sq _ _ _ _ (rr_pos _) (hb2 e he hed hl) (b2 e he hed hl t u h)
        grind
    refine ⟨hik, ?_, hc⟩
    have : zf 0 k t = zf d l u := by rw [hzk, hzl]; linear_combination h
    rw [this]; exact hil.trace

def h1 (n k l : ℕ) : Prop :=
  (8 * k < 3 * n ∧ ((5 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n) ∨ 8 * l + 2 * n < 8 * k)) ∨
  (3 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k < 8 * l + 2 * n ∧ 8 * l < 5 * n ∧ ¬ (8 * k = 4 * n ∧ 8 * l ≤ 3 * n) ∧
    ¬ (8 * l = 3 * n ∧ 4 * n < 8 * k) ∧ ¬ (8 * l = 4 * n ∧ 5 * n ≤ 8 * k) ∧ ¬ (8 * k = 5 * n ∧ 8 * l ≤ 4 * n)) ∨
  (7 * n < 8 * k ∧ 5 * n < 8 * l ∧ 8 * l + 2 * n < 8 * k)
instance (n k l : ℕ) : Decidable (h1 n k l) := by unfold h1; infer_instance

def h2 (n k l : ℕ) : Prop :=
  (0 < k ∧ 8 * k < 4 * n ∧ 4 * n < 8 * l ∧ 8 * l < 8 * k + 4 * n ∧ (8 * k = 3 * n → 8 * l < 5 * n) ∧
    ¬ (8 * l = 5 * n ∧ 8 * k < 3 * n)) ∨
  (4 * n < 8 * k ∧ 8 * k < 8 * l + 4 * n ∧ 8 * l < 4 * n ∧ (8 * k = 5 * n → 3 * n < 8 * l) ∧
    ¬ (8 * l = 3 * n ∧ 5 * n < 8 * k))
instance (n k l : ℕ) : Decidable (h2 n k l) := by unfold h2; infer_instance

def ng (n k : ℕ) : ℕ := if k = 0 then 0 else n - k
def h3 (n k l : ℕ) : Prop := h1 n (ng n k) (ng n l)
instance (n k l : ℕ) : Decidable (h3 n k l) := by unfold h3; infer_instance

def mul_sign {x y : ℝ} : 0 < x * y ↔ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0) := mul_pos_iff

def f4all {p : Fin 4 → Prop} : (∀ e, p e) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨a, b, c, d⟩ e; fin_cases e <;> assumption

def core1 (n x y k l : ℕ) (A B : Prop) (hx : x < 8 * n) (hy : y < 8 * n) (hn : 0 < n)
    (hA : A ↔ (y + 6 * n < x ∨ (x < y + 2 * n ∧ y < x + 2 * n) ∨ x + 6 * n < y))
    (hB : B ↔ ((x < y + 6 * n ∧ y + 2 * n < x) ∨ (x + 2 * n < y ∧ y < x + 6 * n)))
    (hk : 0 < k ↔ 0 < x) (hl : 0 < l ↔ 0 < y) :
   (A ∧ (1 * n < y ∧ y < 5 * n) ∧ 3 * n < x ∧ x < 7 * n ∨
        B ∧ (y < 1 * n ∨ 5 * n < y) ∧ (x < 3 * n ∨ 7 * n < x)) ∧
      ((x = 4 * n → (3 * n < y ∧ y < 7 * n) ∧ A ∨ (y < 3 * n ∨ 7 * n < y) ∧ B) ∧
          (x = 5 * n → 4 * n < y ∧ A ∨ (0 < l ∧ y < 4 * n) ∧ B)) ∧
        (y = 3 * n → (0 < k ∧ x < 4 * n) ∧ A ∨ 4 * n < x ∧ B) ∧
          (y = 4 * n → (1 * n < x ∧ x < 5 * n) ∧ A ∨ (5 * n < x ∨ x < 1 * n) ∧ B) ↔
    x < 3 * n ∧ (5 * n < y ∧ y < x + 6 * n ∨ y + 2 * n < x) ∨
      3 * n < x ∧ x < 7 * n ∧ x < y + 2 * n ∧ y < 5 * n ∧
                ¬(x = 4 * n ∧ y ≤ 3 * n) ∧
                  ¬(y = 3 * n ∧ 4 * n < x) ∧
                    ¬(y = 4 * n ∧ 5 * n ≤ x) ∧ ¬(x = 5 * n ∧ y ≤ 4 * n) ∨
        7 * n < x ∧ 5 * n < y ∧ y + 2 * n < x := by
  rw [hk, hl]
  by_cases a : A <;> by_cases b : B <;> simp only [a, b, true_iff, false_iff, true_and, and_true, false_and, and_false, or_false, false_or] at hA hB ⊢ <;> clear a b hk hl k l A B
  · exfalso; lia
  · clear hB
    constructor
    · rintro ⟨⟨⟨a, b⟩, c, d⟩, ⟨b1, b2⟩, b3, b4⟩
      right; left
      have w : x < y + 2 * n := by clear b1 b2 b3 b4; lia
      clear hA
      exact ⟨c, d, w, b, fun h => absurd (b1 h.1).1 (by lia), fun h => absurd (b3 h.1).2 (by lia),
        fun h => absurd (b4 h.1).2 (by lia), fun h => absurd (b2 h.1) (by lia)⟩
    · intro h
      have h' : 3 * n < x ∧ x < 7 * n ∧ x < y + 2 * n ∧ y < 5 * n ∧
                ¬(x = 4 * n ∧ y ≤ 3 * n) ∧
                  ¬(y = 3 * n ∧ 4 * n < x) ∧
                    ¬(y = 4 * n ∧ 5 * n ≤ x) ∧ ¬(x = 5 * n ∧ y ≤ 4 * n) := by
        rcases h with h | h | h
        · exfalso; lia
        · exact h
        · exfalso; lia
      clear h hA
      obtain ⟨a, b, c, d, f1, f2, f3, f4⟩ := h'
      refine ⟨⟨⟨?_, d⟩, a, b⟩, ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ 
      · clear f1 f2 f3 f4; lia
      · clear f2 f3 f4; lia
      · clear f2 f3 f4; lia
      · clear f2 f3 f1; lia
      · clear f1 f3 f4; lia
      · by_contra hc; have : 4 * n < x ∨ x = 4 * n := by lia
        rcases this with h' | h'
        · exact f2 ⟨h, h'⟩
        · exact f1 ⟨h', h.le⟩
      · clear f1 f2 f3 f4; lia
      · clear f1 f2 f4; lia
  · clear hA
    constructor
    · rintro ⟨⟨a, c⟩, -⟩
      omega
    · intro h
      have : x < 3 * n ∧ (5 * n < y ∧ y < x + 6 * n ∨ y + 2 * n < x) ∨ 7 * n < x ∧ 5 * n < y ∧ y + 2 * n < x := by
        rcases h with h | h | h
        · exact Or.inl h
        · exfalso; lia
        · exact Or.inr h
      clear h hB
      refine ⟨⟨by lia, by lia⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩ <;> lia
  · intro h
    rcases h with h | h | h
    · lia
    · have h' : 3 * n < x ∧ x < 7 * n ∧ x < y + 2 * n ∧ y < 5 * n := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      clear h hB; lia
    · lia

def hitS1 {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : hitS n 1 k l ↔ h1 n k l := by
  simp only [hitS, f4all, h1, ne_eq, not_true_eq_false, false_imp_iff, true_and, 
    show ((1 : Fin 4) + 1).val = 2 from rfl, show ((1 : Fin 4) + 2).val = 3 from rfl, show ((1 : Fin 4) + 3) = 0 from rfl,
    show ((2 : Fin 4) - 1).val = 1 from rfl, show ((3 : Fin 4) - 1).val = 2 from rfl,
    show ((1 : Fin 4)).val = 1 from rfl, show ((2 : Fin 4)).val = 2 from rfl, show ((3 : Fin 4)).val = 3 from rfl,
    show (1 : Fin 4) ≠ 0 from by decide, show (2 : Fin 4) ≠ 0 from by decide, show (3 : Fin 4) ≠ 0 from by decide,
    show (2 : Fin 4) ≠ 1 from by decide, show (3 : Fin 4) ≠ 1 from by decide, show ((1 : Fin 4) + 1) ≠ 0 from by decide,
    show ((1 : Fin 4) + 2) ≠ 0 from by decide, not_false_eq_true, forall_true_left, and_true]
  simp only [mul_sign]
  push_cast
  have p := fun x h h' => sn_pos_iff hn x h h'
  have q := fun x h h' => sn_neg_iff hn x h h'
  have p0 : 0 < sn n (2 * ↑n + 8 * ↑l - 8 * ↑k) ↔ ((8 * l + 6 * n < 8 * k) ∨ (8 * k < 8 * l + 2 * n ∧ 8 * l < 8 * k + 2 * n) ∨ (8 * k + 6 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q0 : sn n (2 * ↑n + 8 * ↑l - 8 * ↑k) < 0 ↔ ((8 * k < 8 * l + 6 * n ∧ 8 * l + 2 * n < 8 * k) ∨ (8 * k + 2 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p1 : 0 < sn n (2 * ↑n + 8 * ↑l - 3 * ↑n) ↔ ((1 * n < 8 * l ∧ 8 * l < 5 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q1 : sn n (2 * ↑n + 8 * ↑l - 3 * ↑n) < 0 ↔ ((8 * l < 1 * n) ∨ (5 * n < 8 * l)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p2 : 0 < sn n (8 * ↑k - 3 * ↑n) ↔ ((3 * n < 8 * k ∧ 8 * k < 7 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q2 : sn n (8 * ↑k - 3 * ↑n) < 0 ↔ ((8 * k < 3 * n) ∨ (7 * n < 8 * k)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p3 : 0 < sn n (2 * ↑n + 8 * ↑l - (2 * ↑n + 3 * ↑n)) ↔ ((3 * n < 8 * l ∧ 8 * l < 7 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q3 : sn n (2 * ↑n + 8 * ↑l - (2 * ↑n + 3 * ↑n)) < 0 ↔ ((8 * l < 3 * n) ∨ (7 * n < 8 * l)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p4 : 0 < sn n (2 * ↑n + 8 * ↑l - (2 * ↑n + 4 * ↑n)) ↔ ((4 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q4 : sn n (2 * ↑n + 8 * ↑l - (2 * ↑n + 4 * ↑n)) < 0 ↔ ((0 < l ∧ 8 * l < 4 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p5 : 0 < sn n (4 * ↑n - 8 * ↑k) ↔ ((0 < k ∧ 8 * k < 4 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q5 : sn n (4 * ↑n - 8 * ↑k) < 0 ↔ ((4 * n < 8 * k)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p6 : 0 < sn n (5 * ↑n - 8 * ↑k) ↔ ((1 * n < 8 * k ∧ 8 * k < 5 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q6 : sn n (5 * ↑n - 8 * ↑k) < 0 ↔ ((5 * n < 8 * k) ∨ (8 * k < 1 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  simp only [p0, q0, p1, q1, p2, q2, p3, q3, p4, q4, p5, q5, p6, q6]
  clear p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 p q
  exact core1 n (8 * k) (8 * l) k l _ _ (by lia) (by lia) hn Iff.rfl Iff.rfl (by lia) (by lia)

def core2 (n x y k l : ℕ) (A B : Prop) (hx : x < 8 * n) (hy : y < 8 * n)
    (hA : A ↔ ((x < y + 4 * n ∧ y < x + 0 * n) ∨ x + 4 * n < y))
    (hB : B ↔ (y + 4 * n < x ∨ (x + 0 * n < y ∧ y < x + 4 * n)))
    (hk : 0 < k ↔ 0 < x) (hl : 0 < l ↔ 0 < y) :
   (A ∧ (0 < l ∧ y < 4 * n) ∧ 4 * n < x ∨ B ∧ 4 * n < y ∧ 0 < k ∧ x < 4 * n) ∧
      ((x = 3 * n → (y < 1 * n ∨ 5 * n < y) ∧ A ∨ (1 * n < y ∧ y < 5 * n) ∧ B) ∧
          (x = 5 * n → (3 * n < y ∧ y < 7 * n) ∧ A ∨ (y < 3 * n ∨ 7 * n < y) ∧ B)) ∧
        (y = 3 * n → (1 * n < x ∧ x < 5 * n) ∧ A ∨ (5 * n < x ∨ x < 1 * n) ∧ B) ∧
          (y = 5 * n → (7 * n < x ∨ x < 3 * n) ∧ A ∨ (3 * n < x ∧ x < 7 * n) ∧ B) ↔
    0 < k ∧ x < 4 * n ∧ 4 * n < y ∧ y < x + 4 * n ∧ (x = 3 * n → y < 5 * n) ∧ ¬(y = 5 * n ∧ x < 3 * n) ∨
      4 * n < x ∧ x < y + 4 * n ∧ y < 4 * n ∧ (x = 5 * n → 3 * n < y) ∧ ¬(y = 3 * n ∧ 5 * n < x) := by
  rw [hk, hl]
  by_cases a : A <;> by_cases b : B <;> simp only [a, b, true_iff, false_iff, true_and, and_true, false_and, and_false, or_false, false_or] at hA hB ⊢ <;> clear a b hk hl k l A B
  · exfalso; lia
  · clear hB
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨b1, b2⟩, b3, b4⟩
      right
      have w : x < y + 4 * n := by clear b1 b2 b3 b4; lia
      clear hA
      exact ⟨c, w, b, fun h => (b2 h).1, fun h => absurd (b3 h.1).2 (by lia)⟩
    · intro h
      have h' : 4 * n < x ∧ x < y + 4 * n ∧ y < 4 * n ∧ (x = 5 * n → 3 * n < y) ∧ ¬(y = 3 * n ∧ 5 * n < x) := by
        rcases h with h | h
        · exfalso; lia
        · exact h
      clear h hA
      obtain ⟨a, b, c, d, f⟩ := h'
      refine ⟨⟨⟨?_, c⟩, a⟩, ⟨fun h => ?_, fun h => ⟨d h, ?_⟩⟩, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
      · clear d f; lia
      · clear d f; lia
      · clear d f; lia
      · clear d f; lia
      · by_contra hc; have : 5 * n < x ∨ x = 5 * n := by clear d f; lia
        rcases this with h' | h'
        · exact f ⟨h, h'⟩
        · have := d h'; lia
      · clear d f; lia
  · clear hA
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨b1, b2⟩, b3, b4⟩
      left
      have w : y < x + 4 * n := by clear b1 b2 b3 b4; lia
      clear hB
      exact ⟨b, c, a, w, fun h => (b1 h).2, fun h => absurd (b4 h.1).1 (by lia)⟩
    · intro h
      have h' : 0 < x ∧ x < 4 * n ∧ 4 * n < y ∧ y < x + 4 * n ∧ (x = 3 * n → y < 5 * n) ∧ ¬(y = 5 * n ∧ x < 3 * n) := by
        rcases h with h | h
        · exact h
        · exfalso; lia
      clear h hB
      obtain ⟨a, b, c, e, d, f⟩ := h'
      refine ⟨⟨c, a, b⟩, ⟨fun h => ⟨?_, d h⟩, fun h => ?_⟩, fun h => ?_, fun h => ⟨?_, ?_⟩⟩
      · clear d f; lia
      · clear d f; lia
      · clear d f; lia
      · by_contra hc; have : x < 3 * n ∨ x = 3 * n := by clear d f; lia
        rcases this with h' | h'
        · exact f ⟨h, h'⟩
        · have := d h'; lia
      · clear d f; lia
  · intro h
    rcases h with ⟨a, b, c, d, -⟩ | ⟨a, b, c, -⟩
    · lia
    · lia

def hitS2 {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : hitS n 2 k l ↔ h2 n k l := by
  simp only [hitS, f4all, h2, ne_eq, not_true_eq_false, false_imp_iff, true_and, 
    show ((2 : Fin 4) + 1).val = 3 from rfl, show ((2 : Fin 4) + 3).val = 1 from rfl, show ((2 : Fin 4) + 2) = 0 from rfl,
    show ((1 : Fin 4) - 2).val = 3 from rfl, show ((3 : Fin 4) - 2).val = 1 from rfl,
    show ((1 : Fin 4)).val = 1 from rfl, show ((2 : Fin 4)).val = 2 from rfl, show ((3 : Fin 4)).val = 3 from rfl,
    show (1 : Fin 4) ≠ 0 from by decide, show (2 : Fin 4) ≠ 0 from by decide, show (3 : Fin 4) ≠ 0 from by decide,
    show (1 : Fin 4) ≠ 2 from by decide, show (3 : Fin 4) ≠ 2 from by decide, show ((2 : Fin 4) + 1) ≠ 0 from by decide,
    show ((2 : Fin 4) + 3) ≠ 0 from by decide, not_false_eq_true, forall_true_left, and_true]
  simp only [mul_sign]
  push_cast
  have p := fun x h h' => sn_pos_iff hn x h h'
  have q := fun x h h' => sn_neg_iff hn x h h'
  have p0 : 0 < sn n (4 * ↑n + 8 * ↑l - 8 * ↑k) ↔ ((8 * k < 8 * l + 4 * n ∧ 8 * l < 8 * k + 0 * n) ∨ (8 * k + 4 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q0 : sn n (4 * ↑n + 8 * ↑l - 8 * ↑k) < 0 ↔ ((8 * l + 4 * n < 8 * k) ∨ (8 * k + 0 * n < 8 * l ∧ 8 * l < 8 * k + 4 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p1 : 0 < sn n (4 * ↑n + 8 * ↑l - 4 * ↑n) ↔ ((0 < l ∧ 8 * l < 4 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q1 : sn n (4 * ↑n + 8 * ↑l - 4 * ↑n) < 0 ↔ ((4 * n < 8 * l)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p2 : 0 < sn n (8 * ↑k - 4 * ↑n) ↔ ((4 * n < 8 * k)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q2 : sn n (8 * ↑k - 4 * ↑n) < 0 ↔ ((0 < k ∧ 8 * k < 4 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p3 : 0 < sn n (4 * ↑n + 8 * ↑l - (4 * ↑n + 5 * ↑n)) ↔ ((8 * l < 1 * n) ∨ (5 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q3 : sn n (4 * ↑n + 8 * ↑l - (4 * ↑n + 5 * ↑n)) < 0 ↔ ((1 * n < 8 * l ∧ 8 * l < 5 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p4 : 0 < sn n (4 * ↑n + 8 * ↑l - (4 * ↑n + 3 * ↑n)) ↔ ((3 * n < 8 * l ∧ 8 * l < 7 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q4 : sn n (4 * ↑n + 8 * ↑l - (4 * ↑n + 3 * ↑n)) < 0 ↔ ((8 * l < 3 * n) ∨ (7 * n < 8 * l)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p5 : 0 < sn n (5 * ↑n - 8 * ↑k) ↔ ((1 * n < 8 * k ∧ 8 * k < 5 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q5 : sn n (5 * ↑n - 8 * ↑k) < 0 ↔ ((5 * n < 8 * k) ∨ (8 * k < 1 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p6 : 0 < sn n (3 * ↑n - 8 * ↑k) ↔ ((7 * n < 8 * k) ∨ (8 * k < 3 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q6 : sn n (3 * ↑n - 8 * ↑k) < 0 ↔ ((3 * n < 8 * k ∧ 8 * k < 7 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  simp only [p0, q0, p1, q1, p2, q2, p3, q3, p4, q4, p5, q5, p6, q6]
  clear p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 p q
  exact core2 n (8 * k) (8 * l) k l _ _ (by lia) (by lia) Iff.rfl Iff.rfl (by lia) (by lia)

def core3 (n k l K L : ℕ) (hK : K = ng n k) (hL : L = ng n l) (hk : k < n) (hl : l < n) (hn : 0 < n) (A B : Prop)
    (hA : A ↔ (8 * l + 6 * n < 8 * k ∨ 8 * k < 8 * l + 2 * n ∧ 8 * l < 8 * k + 2 * n ∨ 8 * k + 6 * n < 8 * l))
    (hB : B ↔ (8 * k < 8 * l + 6 * n ∧ 8 * l + 2 * n < 8 * k ∨ 8 * k + 2 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n)) :
    (B ∧ (8 * l < 3 * n ∨ 7 * n < 8 * l) ∧ (8 * k < 1 * n ∨ 5 * n < 8 * k) ∨
        A ∧ (3 * n < 8 * l ∧ 8 * l < 7 * n) ∧ 1 * n < 8 * k ∧ 8 * k < 5 * n) ∧
      ((8 * k = 3 * n → 4 * n < 8 * l ∧ B ∨ (0 < l ∧ 8 * l < 4 * n) ∧ A) ∧
          (8 * k = 4 * n → (8 * l < 1 * n ∨ 5 * n < 8 * l) ∧ B ∨ (1 * n < 8 * l ∧ 8 * l < 5 * n) ∧ A)) ∧
        (8 * l = 4 * n → (7 * n < 8 * k ∨ 8 * k < 3 * n) ∧ B ∨ (3 * n < 8 * k ∧ 8 * k < 7 * n) ∧ A) ∧
          (8 * l = 5 * n → (0 < k ∧ 8 * k < 4 * n) ∧ B ∨ 4 * n < 8 * k ∧ A) ↔ h1 n K L := by
  have c := core1 n (8 * K) (8 * L) K L A B (by subst hK; unfold ng; split_ifs <;> omega) (by subst hL; unfold ng; split_ifs <;> omega) hn
    (by rw [hA]; subst hK hL; unfold ng; split_ifs <;> omega) (by rw [hB]; subst hK hL; unfold ng; split_ifs <;> omega) (by omega) (by omega)
  unfold h1
  rw [← c]
  clear c hA hB
  have e1 : (8 * l < 3 * n ∨ 7 * n < 8 * l) ↔ (8 * L < 1 * n ∨ 5 * n < 8 * L) := by subst hL; unfold ng; split_ifs <;> omega
  have e2 : (8 * k < 1 * n ∨ 5 * n < 8 * k) ↔ (8 * K < 3 * n ∨ 7 * n < 8 * K) := by subst hK; unfold ng; split_ifs <;> omega
  have e3 : (3 * n < 8 * l ∧ 8 * l < 7 * n) ↔ (1 * n < 8 * L ∧ 8 * L < 5 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e4 : (1 * n < 8 * k ∧ 8 * k < 5 * n) ↔ (3 * n < 8 * K ∧ 8 * K < 7 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e5 : (8 * k = 3 * n) ↔ (8 * K = 5 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e6 : (8 * k = 4 * n) ↔ (8 * K = 4 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e7 : (8 * l = 4 * n) ↔ (8 * L = 4 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e8 : (8 * l = 5 * n) ↔ (8 * L = 3 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e9 : (4 * n < 8 * l) ↔ (0 < L ∧ 8 * L < 4 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e10 : (0 < l ∧ 8 * l < 4 * n) ↔ (4 * n < 8 * L) := by subst hL; unfold ng; split_ifs <;> omega
  have e11 : (8 * l < 1 * n ∨ 5 * n < 8 * l) ↔ (8 * L < 3 * n ∨ 7 * n < 8 * L) := by subst hL; unfold ng; split_ifs <;> omega
  have e12 : (1 * n < 8 * l ∧ 8 * l < 5 * n) ↔ (3 * n < 8 * L ∧ 8 * L < 7 * n) := by subst hL; unfold ng; split_ifs <;> omega
  have e13 : (7 * n < 8 * k ∨ 8 * k < 3 * n) ↔ (5 * n < 8 * K ∨ 8 * K < 1 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e14 : (3 * n < 8 * k ∧ 8 * k < 7 * n) ↔ (1 * n < 8 * K ∧ 8 * K < 5 * n) := by subst hK; unfold ng; split_ifs <;> omega
  have e15 : (0 < k ∧ 8 * k < 4 * n) ↔ (4 * n < 8 * K) := by subst hK; unfold ng; split_ifs <;> omega
  have e16 : (4 * n < 8 * k) ↔ (0 < K ∧ 8 * K < 4 * n) := by subst hK; unfold ng; split_ifs <;> omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
  constructor <;> rintro ⟨h, ⟨b1, b2⟩, b3, b4⟩ <;>
    exact ⟨h.symm, ⟨fun e => (b2 e).symm, fun e => (b1 e).symm⟩, fun e => (b4 e).symm, fun e => (b3 e).symm⟩

def hitS3 {n : ℕ} (hn : 0 < n) (k l : ℕ) (hk : k < n) (hl : l < n) : hitS n 3 k l ↔ h3 n k l := by
  simp only [hitS, f4all, h3, ne_eq, not_true_eq_false, false_imp_iff, true_and, 
    show ((3 : Fin 4) + 2).val = 1 from rfl, show ((3 : Fin 4) + 3).val = 2 from rfl, show ((3 : Fin 4) + 1) = 0 from rfl,
    show ((1 : Fin 4) - 3).val = 2 from rfl, show ((2 : Fin 4) - 3).val = 3 from rfl,
    show ((1 : Fin 4)).val = 1 from rfl, show ((2 : Fin 4)).val = 2 from rfl, show ((3 : Fin 4)).val = 3 from rfl,
    show (1 : Fin 4) ≠ 0 from by decide, show (2 : Fin 4) ≠ 0 from by decide, show (3 : Fin 4) ≠ 0 from by decide,
    show (1 : Fin 4) ≠ 3 from by decide, show (2 : Fin 4) ≠ 3 from by decide, show ((3 : Fin 4) + 2) ≠ 0 from by decide,
    show ((3 : Fin 4) + 3) ≠ 0 from by decide, not_false_eq_true, forall_true_left, and_true]
  simp only [mul_sign]
  push_cast
  have p := fun x h h' => sn_pos_iff hn x h h'
  have q := fun x h h' => sn_neg_iff hn x h h'
  have p0 : 0 < sn n (6 * ↑n + 8 * ↑l - 8 * ↑k) ↔ ((8 * k < 8 * l + 6 * n ∧ 8 * l + 2 * n < 8 * k) ∨ (8 * k + 2 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q0 : sn n (6 * ↑n + 8 * ↑l - 8 * ↑k) < 0 ↔ ((8 * l + 6 * n < 8 * k) ∨ (8 * k < 8 * l + 2 * n ∧ 8 * l < 8 * k + 2 * n) ∨ (8 * k + 6 * n < 8 * l)) := by
    rw [show (6 * (n:ℤ) + 8 * ↑l - 8 * ↑k) = (2 * ↑n + 8 * ↑l - 8 * ↑k) + 4 * n by grind, sn_shift hn, neg_lt_zero, p _ (by lia) (by lia)]; lia
  have p1 : 0 < sn n (6 * ↑n + 8 * ↑l - 5 * ↑n) ↔ ((8 * l < 3 * n) ∨ (7 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q1 : sn n (6 * ↑n + 8 * ↑l - 5 * ↑n) < 0 ↔ ((3 * n < 8 * l ∧ 8 * l < 7 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p2 : 0 < sn n (8 * ↑k - 5 * ↑n) ↔ ((8 * k < 1 * n) ∨ (5 * n < 8 * k)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q2 : sn n (8 * ↑k - 5 * ↑n) < 0 ↔ ((1 * n < 8 * k ∧ 8 * k < 5 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p3 : 0 < sn n (6 * ↑n + 8 * ↑l - (6 * ↑n + 4 * ↑n)) ↔ ((4 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q3 : sn n (6 * ↑n + 8 * ↑l - (6 * ↑n + 4 * ↑n)) < 0 ↔ ((0 < l ∧ 8 * l < 4 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p4 : 0 < sn n (6 * ↑n + 8 * ↑l - (6 * ↑n + 5 * ↑n)) ↔ ((8 * l < 1 * n) ∨ (5 * n < 8 * l)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q4 : sn n (6 * ↑n + 8 * ↑l - (6 * ↑n + 5 * ↑n)) < 0 ↔ ((1 * n < 8 * l ∧ 8 * l < 5 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p5 : 0 < sn n (3 * ↑n - 8 * ↑k) ↔ ((7 * n < 8 * k) ∨ (8 * k < 3 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q5 : sn n (3 * ↑n - 8 * ↑k) < 0 ↔ ((3 * n < 8 * k ∧ 8 * k < 7 * n)) := by
    rw [q _ (by omega) (by omega)]; omega
  have p6 : 0 < sn n (4 * ↑n - 8 * ↑k) ↔ ((0 < k ∧ 8 * k < 4 * n)) := by
    rw [p _ (by omega) (by omega)]; omega
  have q6 : sn n (4 * ↑n - 8 * ↑k) < 0 ↔ ((4 * n < 8 * k)) := by
    rw [q _ (by omega) (by omega)]; omega
  simp only [p0, q0, p1, q1, p2, q2, p3, q3, p4, q4, p5, q5, p6, q6]
  clear p0 q0 p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 p q
  exact core3 n k l _ _ rfl rfl hk hl hn _ _ Iff.rfl Iff.rfl
end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

noncomputable def tau (n : ℕ) (d : Fin 4) (k l : ℕ) : ℝ :=
  rr d * sn n (2 * d.val * n + 8 * l - (2 + d.val) * n) / sn n (2 * d.val * n + 8 * l - 8 * k)

def hh (n : ℕ) (d : Fin 4) (k l : ℕ) : Prop := (d = 1 ∧ h1 n k l) ∨ (d = 2 ∧ h2 n k l) ∨ (d = 3 ∧ h3 n k l)

def hh_ne {n : ℕ} {d : Fin 4} {k l : ℕ} (h : hh n d k l) : d ≠ 0 := by
  rcases h with h | h | h <;> rw [h.1] <;> decide

def hh_iff {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) (k l : ℕ) (hk : k < n) (hl : l < n) :
    hh n d k l ↔ hitS n d k l := by
  unfold hh
  fin_cases d
  · exact absurd rfl hd
  · exact (by simp [← hitS1 hn k l hk hl])
  · exact (by simp [← hitS2 hn k l hk hl])
  · exact (by simp [← hitS3 hn k l hk hl])

def hh_s1 {n : ℕ} (hn : 0 < n) {d : Fin 4} {k l : ℕ} (hk : k < n) (hl : l < n) (h : hh n d k l) :
    sn n (2 * d.val * n + 8 * l - 8 * k) ≠ 0 := by
  rw [hh_iff hn d (hh_ne h) k l hk hl] at h
  rcases h.1 with h | h
  · exact h.1.ne'
  · exact h.1.ne

def hit_iff' {n : ℕ} (hn : 0 < n) (d : Fin 4) (hd : d ≠ 0) (k l : Fin n) (t : ℝ) :
    (IntT 0 k t ∧ zf 0 k t ∈ trace d l ∧ cr (direction 0 k) (direction d l) ≠ 0) ↔
    hh n d k.val l.val ∧ t = tau n d k.val l.val := by
  rw [hit_iff hn d hd, ← hh_iff hn d hd _ _ k.2 l.2]
  refine and_congr_right fun h => ?_
  rw [tau, eq_div_iff (hh_s1 hn k.2 l.2 h)]

def no_same {n : ℕ} (hn : 0 < n) (j : Fin 4) (k l : Fin n) (t : ℝ) (h : IntT j k t) (h' : zf j k t ∈ trace j l) : k = l := by
  obtain ⟨u, hu, e⟩ := trace_int h' h.ne
  have e1 : (t : ℂ) * direction j k = u * direction j l := by
    simp only [zf] at e; linear_combination e
  have e2 : t = u := by
    have := congrArg norm e1
    rwa [norm_mul, norm_mul, dir_norm, dir_norm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h.1.le, Real.norm_of_nonneg hu.1.le] at this
  rw [← e2] at e1
  have e3 := mul_left_cancel₀ (by exact_mod_cast h.1.ne') e1
  rw [dir_E hn, dir_E hn, E_eq_iff hn] at e3
  obtain ⟨m, hm⟩ := e3
  have := k.2; have := l.2
  have e2 : (k.val : ℤ) - l.val = n * m := by grind
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have hm1 : m < 1 := by
    by_contra hc
    have : (n:ℤ) * 1 ≤ n * m := by gcongr; lia
    omega
  have hm2 : -1 < m := by
    by_contra hc
    have : (n:ℤ) * m ≤ n * (-1) := by gcongr; lia
    omega
  have : m = 0 := by lia
  subst this
  exact Fin.ext (by lia)

def PT0 {n : ℕ} (hn : 0 < n) (k : Fin n) (t : ℝ) :
    t ∈ PT 0 k ↔ ∃ d l, l < n ∧ hh n d k.val l ∧ t = tau n d k.val l := by
  constructor
  · rintro ⟨h1, d, l, h2, h3⟩
    by_cases hd : d = 0
    · subst hd
      have := no_same hn 0 k l t h1 h2
      subst this
      exact absurd (by simp only [cr]; grind) h3
    · have := (hit_iff' hn d hd k l t).1 ⟨h1, h2, h3⟩
      exact ⟨d, l.val, l.2, this⟩
  · rintro ⟨d, l, hl, h⟩
    have := (hit_iff' hn d (hh_ne h.1) k ⟨l, hl⟩ t).2 h
    exact ⟨this.1, d, ⟨l, hl⟩, this.2⟩

def tau_inj {n : ℕ} (hn : 0 < n) (d : Fin 4) (k : Fin n) (l l' : ℕ) (hl : l < n) (hl' : l' < n)
    (h : hh n d k.val l) (h' : hh n d k.val l') (e : tau n d k.val l = tau n d k.val l') : l = l' := by
  have a := (hit_iff' hn d (hh_ne h) k ⟨l, hl⟩ _).2 ⟨h, rfl⟩
  have b := (hit_iff' hn d (hh_ne h) k ⟨l', hl'⟩ _).2 ⟨h', e⟩
  obtain ⟨u, hu, e1⟩ := trace_int a.2.1 a.1.ne
  have := no_same hn d ⟨l, hl⟩ ⟨l', hl'⟩ u hu (e1 ▸ b.2.1)
  exact congrArg Fin.val this

/-- concurrency, rays k0 k1 k2 of sources 0 1 2 -/
def DD (n : ℕ) (k0 k1 k2 : ℕ) : Prop :=
  sn n (8 * (k0 + k2 - k1) + n) + sn n (8 * (k0 + k2 - k1) - n) =
    sn n (8 * (k0 - k1 - k2) + n) + sn n (8 * (k2 - k1 - k0) - n)

section trig

noncomputable def th (n : ℕ) (k : ℕ) : ℝ := Real.pi * (8 * k) / (4 * n)

def v1 : (((1 : Fin 4).val : ℕ) : ℤ) = 1 := rfl
def v2 : (((2 : Fin 4).val : ℕ) : ℤ) = 2 := rfl
def v3 : (((3 : Fin 4).val : ℕ) : ℤ) = 3 := rfl
def DD_iff {n : ℕ} (hn : 0 < n) (k l m : ℕ) : DD n k l m ↔
    Real.sin (th n k + th n m - th n l) + Real.sin (th n l) * (Real.cos (th n k - th n m) - Real.sin (th n k - th n m)) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : sn n (8 * (k + m - l) + n) = Real.sin ((th n k + th n m - th n l) + Real.pi / 4) := by
    rw [sn, th, th, th]; congr 1; push_cast; field_simp; try grind
  have e2 : sn n (8 * (k + m - l) - n) = Real.sin ((th n k + th n m - th n l) - Real.pi / 4) := by
    rw [sn, th, th, th]; congr 1; push_cast; field_simp; try grind
  have e3 : sn n (8 * (k - l - m) + n) = Real.sin ((th n k - th n m + Real.pi / 4) - th n l) := by
    rw [sn, th, th, th]; congr 1; push_cast; field_simp; try grind
  have e4 : sn n (8 * (m - l - k) - n) = Real.sin (-(th n k - th n m + Real.pi / 4) - th n l) := by
    rw [sn, th, th, th]; congr 1; push_cast; field_simp; try grind
  rw [DD, e1, e2, e3, e4]
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : √2 ≠ 0 := by positivity
  rw [← sub_eq_zero]
  constructor
  · intro h
    apply mul_left_cancel₀ h2
    linear_combination h
  · intro h
    linear_combination √2 * h

def T12 {n : ℕ} (hn : 0 < n) (k l m : ℕ) (a : sn n (2 * (1 : Fin 4).val * n + 8 * l - 8 * k) ≠ 0) (b : sn n (2 * (2 : Fin 4).val * n + 8 * m - 8 * k) ≠ 0) :
    tau n 1 k l = tau n 2 k m ↔ DD n k l m := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [DD_iff hn, tau, tau, div_eq_div_iff a b]
  have e1 : sn n (2 * (1 : Fin 4).val * n + 8 * l - 8 * k) = Real.cos (th n l - th n k) := by
    rw [← Real.sin_add_pi_div_two, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e2 : sn n (2 * (2 : Fin 4).val * n + 8 * m - 8 * k) = - Real.sin (th n m - th n k) := by
    rw [← Real.sin_add_pi, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e3 : sn n (2 * (1 : Fin 4).val * n + 8 * l - (2 + (1 : Fin 4).val) * n) = Real.sin (th n l - Real.pi / 4) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e4 : sn n (2 * (2 : Fin 4).val * n + 8 * m - (2 + (2 : Fin 4).val) * n) = Real.sin (th n m) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  rw [e1, e2, e3, e4, show rr 1 = √2 from rfl, show rr 2 = 2 from rfl, ← sub_eq_zero]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  generalize Real.sin (th n k) = sk
  generalize Real.cos (th n k) = ck
  generalize Real.sin (th n l) = sl
  generalize Real.cos (th n l) = cl
  generalize Real.sin (th n m) = sm
  generalize Real.cos (th n m) = cm
  constructor <;> intro h
  · linear_combination -h - (sl - cl) * (sm * ck - cm * sk) / 2 * h2
  · linear_combination -h - (sl - cl) * (sm * ck - cm * sk) / 2 * h2

def T13 {n : ℕ} (hn : 0 < n) (k l p : ℕ) (a : sn n (2 * (1 : Fin 4).val * n + 8 * l - 8 * k) ≠ 0) (b : sn n (2 * (3 : Fin 4).val * n + 8 * p - 8 * k) ≠ 0) :
    tau n 1 k l = tau n 3 k p ↔ DD n p k l := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [DD_iff hn, tau, tau, div_eq_div_iff a b]
  have e1 : sn n (2 * (1 : Fin 4).val * n + 8 * l - 8 * k) = Real.cos (th n l - th n k) := by
    rw [← Real.sin_add_pi_div_two, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e2 : sn n (2 * (3 : Fin 4).val * n + 8 * p - 8 * k) = - Real.cos (th n p - th n k) := by
    rw [← Real.sin_add_pi_div_two, ← Real.sin_add_pi, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e3 : sn n (2 * (1 : Fin 4).val * n + 8 * l - (2 + (1 : Fin 4).val) * n) = Real.sin (th n l - Real.pi / 4) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e4 : sn n (2 * (3 : Fin 4).val * n + 8 * p - (2 + (3 : Fin 4).val) * n) = Real.sin (th n p + Real.pi / 4) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  rw [e1, e2, e3, e4, show rr 1 = √2 from rfl, show rr 3 = √2 from rfl, ← sub_eq_zero]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  generalize Real.sin (th n k) = sk
  generalize Real.cos (th n k) = ck
  generalize Real.sin (th n l) = sl
  generalize Real.cos (th n l) = cl
  generalize Real.sin (th n p) = sp
  generalize Real.cos (th n p) = cp
  constructor <;> intro h
  · linear_combination -h - ((sl - cl) * (cp * ck + sp * sk) + (sp + cp) * (cl * ck + sl * sk)) / 2 * h2
  · linear_combination -h - ((sl - cl) * (cp * ck + sp * sk) + (sp + cp) * (cl * ck + sl * sk)) / 2 * h2

def T23 {n : ℕ} (hn : 0 < n) (k m p : ℕ) (a : sn n (2 * (2 : Fin 4).val * n + 8 * m - 8 * k) ≠ 0) (b : sn n (2 * (3 : Fin 4).val * n + 8 * p - 8 * k) ≠ 0) :
    tau n 2 k m = tau n 3 k p ↔ DD n m p k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [DD_iff hn, tau, tau, div_eq_div_iff a b]
  have e1 : sn n (2 * (2 : Fin 4).val * n + 8 * m - 8 * k) = - Real.sin (th n m - th n k) := by
    rw [← Real.sin_add_pi, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e2 : sn n (2 * (3 : Fin 4).val * n + 8 * p - 8 * k) = - Real.cos (th n p - th n k) := by
    rw [← Real.sin_add_pi_div_two, ← Real.sin_add_pi, sn, th, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e3 : sn n (2 * (2 : Fin 4).val * n + 8 * m - (2 + (2 : Fin 4).val) * n) = Real.sin (th n m) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  have e4 : sn n (2 * (3 : Fin 4).val * n + 8 * p - (2 + (3 : Fin 4).val) * n) = Real.sin (th n p + Real.pi / 4) := by
    rw [sn, th]; simp only [v1, v2, v3]; congr 1; push_cast; field_simp; try grind
  rw [e1, e2, e3, e4, show rr 2 = 2 from rfl, show rr 3 = √2 from rfl, ← sub_eq_zero]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  generalize Real.sin (th n k) = sk
  generalize Real.cos (th n k) = ck
  generalize Real.sin (th n m) = sm
  generalize Real.cos (th n m) = cm
  generalize Real.sin (th n p) = sp
  generalize Real.cos (th n p) = cp
  constructor <;> intro h
  · linear_combination -h + ((sp + cp) * (sm * ck - cm * sk)) / 2 * h2
  · linear_combination -h + ((sp + cp) * (sm * ck - cm * sk)) / 2 * h2
end trig

open Classical in
def card3 {α : Type} (H1 H2 H3 : Finset α) (f1 f2 f3 : α → ℝ) (i1 : Set.InjOn f1 H1) (i2 : Set.InjOn f2 H2) (i3 : Set.InjOn f3 H3) :
    (H1.image f1 ∪ H3.image f3 ∪ H2.image f2).card + ((H1 ×ˢ H3).filter (fun x => f1 x.1 = f3 x.2)).card
      + (H2.filter (fun m => (∃ l ∈ H1, f1 l = f2 m) ∨ ∃ p ∈ H3, f2 m = f3 p)).card = H1.card + H2.card + H3.card := by
  have a1 := Finset.card_union_add_card_inter (H1.image f1) (H3.image f3)
  have a2 := Finset.card_union_add_card_inter (H1.image f1 ∪ H3.image f3) (H2.image f2)
  have b1 := Finset.card_image_of_injOn i1
  have b2 := Finset.card_image_of_injOn i2
  have b3 := Finset.card_image_of_injOn i3
  have c1 : (H1.image f1 ∩ H3.image f3).card = ((H1 ×ˢ H3).filter (fun x => f1 x.1 = f3 x.2)).card := by
    have : H1.image f1 ∩ H3.image f3 = ((H1 ×ˢ H3).filter (fun x => f1 x.1 = f3 x.2)).image (fun x => f1 x.1) := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, e.symm⟩, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, e⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, e.symm⟩⟩
    rw [this, Finset.card_image_of_injOn]
    rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h h' e
    have e1 := i1 h.1.1 h'.1.1 e
    have e2 := i3 h.1.2 h'.1.2 (by rw [← h.2, ← h'.2, e])
    rw [e1, e2]
  have c2 : ((H1.image f1 ∪ H3.image f3) ∩ H2.image f2).card =
      (H2.filter (fun m => (∃ l ∈ H1, f1 l = f2 m) ∨ ∃ p ∈ H3, f2 m = f3 p)).card := by
    have : (H1.image f1 ∪ H3.image f3) ∩ H2.image f2 =
        (H2.filter (fun m => (∃ l ∈ H1, f1 l = f2 m) ∨ ∃ p ∈ H3, f2 m = f3 p)).image f2 := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, ha, e⟩ | ⟨a, ha, e⟩, ⟨b, hb, rfl⟩⟩
        · exact ⟨b, ⟨hb, Or.inl ⟨a, ha, e⟩⟩, rfl⟩
        · exact ⟨b, ⟨hb, Or.inr ⟨a, ha, e.symm⟩⟩, rfl⟩
      · rintro ⟨b, ⟨hb, ⟨a, ha, e⟩ | ⟨a, ha, e⟩⟩, rfl⟩
        · exact ⟨Or.inl ⟨a, ha, e⟩, ⟨b, hb, rfl⟩⟩
        · exact ⟨Or.inr ⟨a, ha, e.symm⟩, ⟨b, hb, rfl⟩⟩
    rw [this, Finset.card_image_of_injOn]
    exact i2.mono (fun x hx => by simp at hx ⊢; exact hx.1)
  lia

open Classical in
noncomputable def X13 (n k : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.range n).filter (h1 n k)) ×ˢ ((Finset.range n).filter (h3 n k))).filter (fun x => DD n x.2 k x.1)
open Classical in
noncomputable def U2 (n k : ℕ) : Finset ℕ :=
  ((Finset.range n).filter (h2 n k)).filter (fun m => (∃ l ∈ (Finset.range n).filter (h1 n k), DD n k l m) ∨
    ∃ p ∈ (Finset.range n).filter (h3 n k), DD n m p k)

noncomputable def PP (n k : ℕ) : Finset ℝ :=
  ((Finset.range n).filter (h1 n k)).image (tau n 1 k) ∪ ((Finset.range n).filter (h3 n k)).image (tau n 3 k) ∪
    ((Finset.range n).filter (h2 n k)).image (tau n 2 k)

def PP_PT {n : ℕ} (hn : 0 < n) (k : Fin n) : (PP n k.val : Set ℝ) = PT 0 k := by
  ext t
  rw [PT0 hn]
  simp only [PP, Finset.coe_union, Finset.coe_image, Finset.coe_filter, Finset.mem_range, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨l, ⟨h, h'⟩, rfl⟩ | ⟨l, ⟨h, h'⟩, rfl⟩) | ⟨l, ⟨h, h'⟩, rfl⟩)
    · exact ⟨1, l, h, Or.inl ⟨rfl, h'⟩, rfl⟩
    · exact ⟨3, l, h, Or.inr (Or.inr ⟨rfl, h'⟩), rfl⟩
    · exact ⟨2, l, h, Or.inr (Or.inl ⟨rfl, h'⟩), rfl⟩
  · rintro ⟨d, l, hl, (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩), rfl⟩
    · exact Or.inl (Or.inl ⟨l, ⟨hl, h⟩, rfl⟩)
    · exact Or.inr ⟨l, ⟨hl, h⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨l, ⟨hl, h⟩, rfl⟩)

open Classical in
def PP_card {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : k < n) : (PP n k).card + (X13 n k).card + (U2 n k).card =
    ((Finset.range n).filter (h1 n k)).card + ((Finset.range n).filter (h2 n k)).card + ((Finset.range n).filter (h3 n k)).card := by
  have w1 : ∀ l, h1 n k l → hh n 1 k l := fun l h => Or.inl ⟨rfl, h⟩
  have w2 : ∀ l, h2 n k l → hh n 2 k l := fun l h => Or.inr (Or.inl ⟨rfl, h⟩)
  have w3 : ∀ l, h3 n k l → hh n 3 k l := fun l h => Or.inr (Or.inr ⟨rfl, h⟩)
  have := card3 ((Finset.range n).filter (h1 n k)) ((Finset.range n).filter (h2 n k)) ((Finset.range n).filter (h3 n k))
    (tau n 1 k) (tau n 2 k) (tau n 3 k)
    (by
      intro a ha b hb e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      exact tau_inj hn 1 ⟨k, hk⟩ a b ha.1 hb.1 (w1 _ ha.2) (w1 _ hb.2) e)
    (by
      intro a ha b hb e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      exact tau_inj hn 2 ⟨k, hk⟩ a b ha.1 hb.1 (w2 _ ha.2) (w2 _ hb.2) e)
    (by
      intro a ha b hb e
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      exact tau_inj hn 3 ⟨k, hk⟩ a b ha.1 hb.1 (w3 _ ha.2) (w3 _ hb.2) e)
  rw [← this]
  unfold PP X13 U2
  congr 1
  · congr 1
    congr 1
    apply Finset.filter_congr
    rintro ⟨l, p⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
    exact (T13 hn k l p (hh_s1 hn hk hx.1.1 (w1 _ hx.1.2)) (hh_s1 hn hk hx.2.1 (w3 _ hx.2.2))).symm
  · congr 1
    apply Finset.filter_congr
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    refine or_congr (exists_congr fun l => and_congr_right fun hl => ?_) (exists_congr fun p => and_congr_right fun hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hl
      exact (T12 hn k l m (hh_s1 hn hk hl.1 (w1 _ hl.2)) (hh_s1 hn hk hm.1 (w2 _ hm.2))).symm
    · simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact (T23 hn k m p (hh_s1 hn hk hm.1 (w2 _ hm.2)) (hh_s1 hn hk hp.1 (w3 _ hp.2))).symm
end OMA.Aux338423
namespace OMA.Aux338423

def Fm (n a b c : ℕ) : Prop :=
  (((c = 0 ∨ 2 * c = n) ∨ (8 * a + 7 * n = 8 * b ∨ 8 * a + 3 * n = 8 * b ∨ 8 * a = 8 * b + n ∨ 8 * a = 8 * b + 5 * n)) ∧
    ((a = 0 ∨ 2 * a = n) ∨ (8 * c + 5 * n = 8 * b ∨ 8 * c + n = 8 * b ∨ 8 * c = 8 * b + 3 * n ∨ 8 * c = 8 * b + 7 * n))) ∨
  (((8 * c = n ∨ 8 * c = 5 * n) ∨ (8 * a + 6 * n = 8 * b ∨ 8 * a + 2 * n = 8 * b ∨ 8 * a = 8 * b + 2 * n ∨ 8 * a = 8 * b + 6 * n)) ∧
    ((8 * a = 3 * n ∨ 8 * a = 7 * n) ∨ (8 * c + 6 * n = 8 * b ∨ 8 * c + 2 * n = 8 * b ∨ 8 * c = 8 * b + 2 * n ∨ 8 * c = 8 * b + 6 * n))) ∨
  ((8 * a + 8 * c + 4 * n = 8 * b ∨ 8 * a + 8 * c = 8 * b ∨ 8 * a + 8 * c = 8 * b + 4 * n ∨ 8 * a + 8 * c = 8 * b + 8 * n ∨ 8 * a + 8 * c = 8 * b + 12 * n) ∧
    ((b = 0 ∨ 2 * b = n) ∨ (8 * a + 7 * n = 8 * c ∨ 8 * a + 3 * n = 8 * c ∨ 8 * a = 8 * c + n ∨ 8 * a = 8 * c + 5 * n)))
instance (n a b c : ℕ) : Decidable (Fm n a b c) := by unfold Fm; infer_instance

def SL : List (ℕ × ℕ × ℕ) := [(8, 66, 50), (8, 72, 52), (14, 78, 56), (22, 66, 52), (28, 72, 56), (28, 78, 58), (38, 18, 68), (38, 54, 56), (40, 18, 82), (40, 24, 68), (40, 42, 58), (40, 56, 52), (44, 24, 88), (44, 30, 74), (44, 40, 56), (44, 54, 50), (46, 30, 88), (46, 42, 52), (56, 40, 20), (56, 42, 26), (62, 42, 20), (70, 54, 40), (76, 54, 34), (76, 56, 40)]

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

def allB_spec {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) : ∀ a < n, f a = true := by
  induction n with
  | zero => intro a ha; lia
  | succ n ih =>
    simp only [allB, Bool.and_eq_true] at h
    intro a ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h1 | h1
    · exact ih h.2 a h1
    · rw [h1]; exact h.1

def STab : ℕ := 0x54442de84f08710d65ca0a3155011bc0f46f500c520a9730d61c4f07a042d5100065f319008e13326708c3c788e245cd1c273424623bc7230670cc8e140331997800
def SS (e : ℕ) : ℕ := (STab >>> (11 * e)) % 2048

def ITab : ℕ := 0x2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000000300000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028000000000000000000001e0007c000000000000000000000000000000000000000000000000000000094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c00000000000024000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000002100000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000000000070001800000000000000000000220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000006c00000000000000000000000000000000000000000000000000000000000001400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
def inv (v : ℕ) : ℕ := (ITab >>> (6 * v)) % 64

/-- integer condition to check for one triple -/
def gd1 (x y w a b c : ℕ) : Bool :=
  !(Nat.beq ((a + c + 96) % 96) ((2 * x + b) % 96)) || !(Nat.beq ((a + 12) % 96) ((2 * y + b + c) % 96)) ||
  !(Nat.beq (c % 96) ((2 * w + b + a + 12) % 96)) ||
  (((!(decide (h1 96 a b)) || !(decide (h2 96 a c))) && (!(decide (h1 96 b c)) || !(decide (h3 96 b a))) &&
    (!(decide (h2 96 c a)) || !(decide (h3 96 c b)))) ||
    (decide (Fm 96 a b c) || SL.contains (a, b, c)))
def gd (x y w : ℕ) : Bool :=
  [(x + 90 - w) % 48, (x + 90 - w) % 48 + 48].all fun a => [(96 - y - w) % 48, (96 - y - w) % 48 + 48].all fun b =>
    [(x + 54 - y) % 48, (x + 54 - y) % 48 + 48].all fun c => gd1 x y w a b c
def chk (x y : ℕ) : Bool :=
  let w := inv ((SS ((x + 6) % 48) + SS ((x + 42) % 48) + (1489 - SS y)) % 1489)
  Nat.beq w 0 || (gd x y (w - 1) && gd x y ((73 - w) % 48))

def chk1 : allB 12 (fun x => allB 48 (fun y => chk x y)) = true := by decide +kernel
def chk2 : allB 12 (fun x => allB 48 (fun y => chk (x + 12) y)) = true := by decide +kernel
def chk3 : allB 12 (fun x => allB 48 (fun y => chk (x + 24) y)) = true := by decide +kernel
def chk4 : allB 12 (fun x => allB 48 (fun y => chk (x + 36) y)) = true := by decide +kernel
def inv_ok : allB 48 (fun w => Nat.beq (inv (SS w)) (w + 1) || Nat.beq (inv (SS w)) ((24 + 48 - w) % 48 + 1)) = true := by decide +kernel
end OMA.Aux338423
namespace OMA.Aux338423

def mem_allB {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) {a : ℕ} (ha : a < n) : f a = true := allB_spec h a ha

def chk_all (x y : ℕ) (hx : x < 48) (hy : y < 48) : chk x y = true := by
  by_cases h1 : x < 12
  · exact mem_allB (mem_allB chk1 h1) hy
  by_cases h2 : x < 24
  · have := mem_allB (mem_allB chk2 (show x - 12 < 12 by lia)) hy
    rwa [show x - 12 + 12 = x by lia] at this
  by_cases h3 : x < 36
  · have := mem_allB (mem_allB chk3 (show x - 24 < 12 by lia)) hy
    rwa [show x - 24 + 24 = x by lia] at this
  · have := mem_allB (mem_allB chk4 (show x - 36 < 12 by lia)) hy
    rwa [show x - 36 + 36 = x by lia] at this

def gd1_sound {x y w a b c : ℕ} (h : gd1 x y w a b c = true)
    (e1 : (a + c + 96) % 96 = (2 * x + b) % 96) (e2 : (a + 12) % 96 = (2 * y + b + c) % 96)
    (e3 : c % 96 = (2 * w + b + a + 12) % 96)
    (hh : (h1 96 a b ∧ h2 96 a c) ∨ (h1 96 b c ∧ h3 96 b a) ∨ (h2 96 c a ∧ h3 96 c b)) : Fm 96 a b c ∨ (a, b, c) ∈ SL := by
  simp only [gd1, e1, e2, e3, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, Bool.not_eq_true', decide_eq_false_iff_not] at h
  tauto

def gd_sound {x y w a b c : ℕ} (hx : x < 48) (hy : y < 48) (hw : w < 48) (ha : a < 96) (hb : b < 96) (hc : c < 96)
    (h : gd x y w = true)
    (e1 : (a + c + 96) % 96 = (2 * x + b) % 96) (e2 : (a + 12) % 96 = (2 * y + b + c) % 96)
    (e3 : c % 96 = (2 * w + b + a + 12) % 96)
    (hh : (h1 96 a b ∧ h2 96 a c) ∨ (h1 96 b c ∧ h3 96 b a) ∨ (h2 96 c a ∧ h3 96 c b)) : Fm 96 a b c ∨ (a, b, c) ∈ SL := by
  have ka : a ∈ [(x + 90 - w) % 48, (x + 90 - w) % 48 + 48] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear e2 h hh hb hy; lia
  have kb : b ∈ [(96 - y - w) % 48, (96 - y - w) % 48 + 48] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear e1 h hh ha hx ka; lia
  have kc : c ∈ [(x + 54 - y) % 48, (x + 54 - y) % 48 + 48] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; clear e3 h hh hw ka kb; lia
  unfold gd at h
  rw [List.all_eq_true] at h
  have h := h a ka
  rw [List.all_eq_true] at h
  have h := h b kb
  rw [List.all_eq_true] at h
  exact gd1_sound (h c kc) e1 e2 e3 hh

def SS_lt : allB 48 (fun e => Nat.blt (SS e) 1489) = true := by decide +kernel

def chk_sound {x y w a b c : ℕ} (hx : x < 48) (hy : y < 48) (hw : w < 48) (ha : a < 96) (hb : b < 96) (hc : c < 96)
    (hm : (SS ((x + 6) % 48) + SS ((x + 42) % 48)) % 1489 = (SS y + SS w) % 1489)
    (e1 : (a + c + 96) % 96 = (2 * x + b) % 96) (e2 : (a + 12) % 96 = (2 * y + b + c) % 96)
    (e3 : c % 96 = (2 * w + b + a + 12) % 96)
    (hh : (h1 96 a b ∧ h2 96 a c) ∨ (h1 96 b c ∧ h3 96 b a) ∨ (h2 96 c a ∧ h3 96 c b)) : Fm 96 a b c ∨ (a, b, c) ∈ SL := by
  have h := chk_all x y hx hy
  have l1 := mem_allB SS_lt hy
  have l2 := mem_allB SS_lt hw
  simp only [Nat.blt_eq] at l1 l2
  have hv : (SS ((x + 6) % 48) + SS ((x + 42) % 48) + (1489 - SS y)) % 1489 = SS w := by lia
  simp only [chk, hv, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  have hi := mem_allB inv_ok hw
  simp only [Bool.or_eq_true, Nat.beq_eq] at hi
  have : gd x y w = true := by
    rcases hi with hi | hi <;> rw [hi] at h
    · rcases h with h | h
      · lia
      · have := h.1; rwa [Nat.add_sub_cancel] at this
    · rcases h with h | h
      · lia
      · have := h.2
        rwa [show (73 - ((24 + 48 - w) % 48 + 1)) % 48 = w by lia] at this
  exact gd_sound hx hy hw ha hb hc this e1 e2 e3 hh

def pw_ne : allB 48 (fun l => Nat.beq l 0 || !(Nat.beq (168 ^ l % 1489) (1 % 1489))) = true := by decide +kernel

open Polynomial in
def modp {ω : ℂ} (hω : IsPrimitiveRoot ω 48) (P : ℤ[X]) (h : aeval ω P = 0) :
    eval₂ (Int.castRingHom (ZMod 1489)) (168 : ZMod 1489) P = 0 := by
  have h1 : minpoly ℤ ω ∣ P := minpoly.isIntegrallyClosed_dvd (hω.isIntegral (by norm_num)) h
  rw [← cyclotomic_eq_minpoly hω (by norm_num)] at h1
  obtain ⟨Q, rfl⟩ := h1
  rw [eval₂_mul]
  have : eval₂ (Int.castRingHom (ZMod 1489)) (168 : ZMod 1489) (cyclotomic 48 ℤ) = 0 := by
    rw [← eval_map, map_cyclotomic_int]
    have : Fact (Nat.Prime 1489) := ⟨by norm_num⟩
    have hp : IsPrimitiveRoot (168 : ZMod 1489) 48 := by
      refine IsPrimitiveRoot.mk_of_lt _ (by norm_num) ?_ ?_
      · have : ((168 ^ 48 : ℕ) : ZMod 1489) = ((1 : ℕ) : ZMod 1489) := by
          rw [ZMod.natCast_eq_natCast_iff]; decide +kernel
        simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using this
      · intro l h1 h2 h3
        have h4 : ((168 ^ l : ℕ) : ZMod 1489) = ((1 : ℕ) : ZMod 1489) := by push_cast; exact h3
        rw [ZMod.natCast_eq_natCast_iff] at h4
        have := mem_allB pw_ne h2
        simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true] at this
        rcases this with h5 | h5
        · lia
        · exact h5 h4
    exact hp.isRoot_cyclotomic (by norm_num)
  rw [this, zero_mul]

def SS_nat : allB 48 (fun e => Nat.beq ((SS e + 168 ^ (48 - e)) % 1489) (168 ^ e % 1489)) = true := by decide +kernel
def SS_val (e : ℕ) (he : e < 48) : ((SS e : ℕ) : ZMod 1489) = 168 ^ e - 168 ^ (48 - e) := by
  have := mem_allB SS_nat he
  simp only [Nat.beq_eq] at this
  have h5 : ((SS e + 168 ^ (48 - e) : ℕ) : ZMod 1489) = ((168 ^ e : ℕ) : ZMod 1489) := by
    rw [ZMod.natCast_eq_natCast_iff]; exact this
  push_cast at h5
  linear_combination h5

def modp' {ω : ℂ} (hω : IsPrimitiveRoot ω 48) {e1 e2 e3 e4 : ℕ} (h1 : e1 < 48) (h2 : e2 < 48) (h3 : e3 < 48) (h4 : e4 < 48)
    (h : (ω ^ e1 - ω ^ (48 - e1)) + (ω ^ e2 - ω ^ (48 - e2)) = (ω ^ e3 - ω ^ (48 - e3)) + (ω ^ e4 - ω ^ (48 - e4))) :
    (SS e1 + SS e2) % 1489 = (SS e3 + SS e4) % 1489 := by
  have := modp hω (Polynomial.X ^ e1 - Polynomial.X ^ (48 - e1) + (Polynomial.X ^ e2 - Polynomial.X ^ (48 - e2)) -
    (Polynomial.X ^ e3 - Polynomial.X ^ (48 - e3)) - (Polynomial.X ^ e4 - Polynomial.X ^ (48 - e4))) (by
      simp only [map_sub, map_add, map_pow, Polynomial.aeval_X]; linear_combination h)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X] at this
  rw [← SS_val e1 h1, ← SS_val e2 h2, ← SS_val e3 h3, ← SS_val e4 h4] at this
  have h5 : ((SS e1 + SS e2 : ℕ) : ZMod 1489) = ((SS e3 + SS e4 : ℕ) : ZMod 1489) := by
    push_cast; linear_combination this
  rwa [ZMod.natCast_eq_natCast_iff] at h5

end OMA.Aux338423
namespace OMA.Aux338423

/-- conjugation -/
def conj_zero {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {ι : Type} (s : Finset ι)
    (c E : ι → ℤ) (h : ∑ i ∈ s, (c i : ℂ) * ζ ^ (E i) = 0) (t : ℤ) (ht : IsCoprime t (m : ℤ)) :
    ∑ i ∈ s, (c i : ℂ) * ζ ^ (t * E i) = 0 := by
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  set t' : ℕ := (t % m).toNat with ht'
  have ht'e : (t' : ℤ) = t % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)
  have hcop : Nat.Coprime t' m := by
    rw [← Nat.isCoprime_iff_coprime, ht'e]
    have : t % m = t + m * (-(t / m)) := by have := Int.emod_add_mul_ediv t m; linarith
    rw [this]
    exact (IsCoprime.add_mul_left_left ht _)
  have hz : ∀ (a : ℤ), ζ ^ a = ζ ^ ((a % m).toNat) := by
    intro a
    have h1 : ((a % m).toNat : ℤ) = a % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)
    rw [← zpow_natCast, h1]
    have h2 : a = a % m + m * (a / m) := (Int.emod_add_mul_ediv a m).symm
    conv_lhs => rw [h2]
    rw [zpow_add₀ (hζ.ne_zero hm.ne'), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]
  let P : Polynomial ℤ := ∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ ((E i % m).toNat)
  have hP : ∀ z : ℂ, Polynomial.aeval z P = ∑ i ∈ s, (c i : ℂ) * z ^ ((E i % m).toNat) := by
    intro z; simp [P, map_sum]
  have h0 : Polynomial.aeval ζ P = 0 := by
    rw [hP, ← h]; exact Finset.sum_congr rfl fun i _ => by rw [hz (E i)]
  have hdvd : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hm) h0
  rw [hζ.minpoly_eq_pow_coprime hcop] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have h1 : Polynomial.aeval (ζ ^ t') P = 0 := by rw [hQ, map_mul, minpoly.aeval, zero_mul]
  rw [hP] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← pow_mul, hz, ← zpow_natCast, ← zpow_natCast ζ (t' * _)]
  have e1 : ((t * E i % m).toNat : ℤ) = t * E i % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)
  have e2 : ((E i % m).toNat : ℤ) = E i % m := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0)
  rw [e1]; push_cast; rw [e2, ht'e]
  have e3 : (t * E i % m) = (t % m * (E i % m)) % m := by rw [Int.mul_emod]
  rw [e3]
  have h2 := (Int.emod_add_mul_ediv (t % m * (E i % m)) m)
  conv_rhs => rw [← h2]
  rw [zpow_add₀ (hζ.ne_zero hm.ne'), zpow_mul, zpow_natCast ζ m, hζ.pow_eq_one, one_zpow, mul_one]

def gsum {q : ℕ} (_hq : 0 < q) {η : ℂ} (hη : IsPrimitiveRoot η q) (E : ℤ) :
    ∑ j ∈ Finset.range q, η ^ ((j : ℤ) * E) = if (q : ℤ) ∣ E then (q : ℂ) else 0 := by
  have : ∀ j : ℕ, η ^ ((j : ℤ) * E) = (η ^ E) ^ j := by
    intro j; rw [mul_comm, zpow_mul, zpow_natCast]
  simp only [this]
  split_ifs with h
  · rw [(hη.zpow_eq_one_iff_dvd E).2 h]; simp
  · have h1 : η ^ E ≠ 1 := fun h' => h ((hη.zpow_eq_one_iff_dvd E).1 h')
    rw [geom_sum_eq h1]
    have : (η ^ E) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hη.pow_eq_one, one_zpow]
    rw [this]; simp


/-- class sum -/
noncomputable def G (q : ℕ) (ζ : ℂ) (X Y W h r : ℤ) : ℂ :=
  let g : ℤ → ℂ := fun e => if (q : ℤ) ∣ e - r then ζ ^ e else 0
  g (X + h) - g (-X - h) + g (X - h) - g (-X + h) - g Y + g (-Y) - g W + g (-W)

noncomputable def FF (ζ : ℂ) (X Y W h t : ℤ) : ℂ :=
  let g : ℤ → ℂ := fun e => ζ ^ (t * e)
  g (X + h) - g (-X - h) + g (X - h) - g (-X + h) - g Y + g (-Y) - g W + g (-W)

def FF_zero {m : ℕ} (hm : 0 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (X Y W h : ℤ)
    (hF : FF ζ X Y W h 1 = 0) (t : ℤ) (ht : IsCoprime t (m : ℤ)) : FF ζ X Y W h t = 0 := by
  have := conj_zero hm hζ (Finset.univ : Finset (Fin 8)) ![1, -1, 1, -1, -1, 1, -1, 1]
    ![X + h, -X - h, X - h, -X + h, Y, -Y, W, -W] (by
      rw [← hF, Fin.sum_univ_eight]; simp [FF]; ring) t ht
  rw [← this, Fin.sum_univ_eight]; simp [FF]; ring

def G_id {q k : ℕ} (hq : 0 < q) (hk : 0 < k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q * k))
    (X Y W h r : ℤ) :
    ∑ j ∈ Finset.range q, (ζ ^ k) ^ (-(j : ℤ) * r) * FF ζ X Y W h (1 + j * k)
      = q * G q ζ X Y W h r := by
  have hη : IsPrimitiveRoot (ζ ^ k) q := hζ.pow (by positivity) (by ring)
  have hz : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have key : ∀ e : ℤ, ∑ j ∈ Finset.range q, (ζ ^ k) ^ (-(j : ℤ) * r) * ζ ^ ((1 + (j : ℤ) * k) * e)
      = q * (if (q : ℤ) ∣ e - r then ζ ^ e else 0) := by
    intro e
    have : ∀ j : ℕ, (ζ ^ k) ^ (-(j : ℤ) * r) * ζ ^ ((1 + (j : ℤ) * k) * e)
        = ζ ^ e * (ζ ^ k) ^ ((j : ℤ) * (e - r)) := by
      intro j
      rw [← zpow_natCast ζ k, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hz, ← zpow_add₀ hz]
      congr 1; ring
    simp only [this]
    rw [← Finset.mul_sum, gsum hq hη]
    split_ifs <;> ring
  have dist : ∀ A a b c d e f g i : ℂ, A * (a - b + c - d - e + f - g + i)
      = A * a - A * b + A * c - A * d - A * e + A * f - A * g + A * i := by intros; ring
  simp only [FF, G, dist, Finset.sum_add_distrib, Finset.sum_sub_distrib, key]

def unit_pair {P Q A B : ℂ} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (h : P + Q = A + B) (h0 : P + Q ≠ 0) : A = P ∨ A = Q := by
  have inv : ∀ z : ℂ, ‖z‖ = 1 → starRingEnd ℂ z = z⁻¹ := fun z hz => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have nz : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 0 := fun z hz h => by rw [h] at hz; simp at hz
  have h1 := congrArg (starRingEnd ℂ) h
  rw [map_add, map_add, inv P hP, inv Q hQ, inv A hA, inv B hB] at h1
  have := nz P hP; have := nz Q hQ; have := nz A hA; have := nz B hB
  have h2 : (P + Q) * (A * B) = (P + Q) * (P * Q) := by
    field_simp at h1
    linear_combination h1 - P * Q * h
  have h3 := mul_left_cancel₀ h0 h2
  have h4 : (A - P) * (A - Q) = 0 := by linear_combination -h3 - A * h
  rcases mul_eq_zero.1 h4 with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- odd part -/
noncomputable def I (ζ : ℂ) (e : ℤ) : ℂ := ζ ^ e - ζ ^ (-e)

def FF_one (ζ : ℂ) (X Y W h : ℤ) :
    FF ζ X Y W h 1 = I ζ (X + h) + I ζ (X - h) - I ζ Y - I ζ W := by
  simp only [FF, I, one_mul]
  rw [show -(X + h) = -X - h by ring, show -(X - h) = -X + h by ring]; ring

section

def zne {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) : ζ ≠ 0 := hζ.ne_zero (by positivity)

def nrm {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (e : ℤ) : ‖ζ ^ e‖ = 1 := by
  rw [norm_zpow, hζ.norm'_eq_one (by positivity), one_zpow]

def om4 {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) : ζ ^ (4 * (h : ℤ)) = -1 := by
  have h1 : (ζ ^ (4 * (h : ℤ))) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd]; exact ⟨1, by push_cast; ring⟩
  have h3 : (ζ ^ (4 * (h : ℤ)) - 1) * (ζ ^ (4 * (h : ℤ)) + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h3 with h2 | h2
  · rw [sub_eq_zero, hζ.zpow_eq_one_iff_dvd] at h2
    have := Int.le_of_dvd (by positivity) h2
    push_cast at this; omega
  · linear_combination h2

def pq {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (X : ℤ) : (ζ ^ (X + h) + ζ ^ (X - h)) * ((ζ ^ (X + h))⁻¹ + (ζ ^ (X - h))⁻¹) = 2 := by
  have hz := zne hh hζ
  have e1 : ζ ^ (X + h) = ζ ^ (X - h) * ζ ^ (2 * (h : ℤ)) := by rw [← zpow_add₀ hz]; congr 1; ring
  have e2 : ζ ^ (2 * (h : ℤ)) * ζ ^ (2 * (h : ℤ)) = -1 := by
    rw [← zpow_add₀ hz, ← om4 hh hζ]; congr 1; ring
  have n1 : ζ ^ (X - h) ≠ 0 := zpow_ne_zero _ hz
  have n2 : ζ ^ (2 * (h : ℤ)) ≠ 0 := zpow_ne_zero _ hz
  rw [e1]
  field_simp
  linear_combination e2

def pq_ne_zero {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (X : ℤ) : ζ ^ (X + h) + ζ ^ (X - h) ≠ 0 := by
  intro h0; have := pq hh hζ X; rw [h0] at this; simp at this

def pq_ne_unit {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (X : ℤ) {A : ℂ} (hA : ‖A‖ = 1) : ζ ^ (X + h) + ζ ^ (X - h) ≠ A := by
  intro h0
  have h1 := pq hh hζ X
  have inv : ∀ e : ℤ, (ζ ^ e)⁻¹ = starRingEnd ℂ (ζ ^ e) := fun e => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, nrm hh hζ]; simp
  rw [inv, inv, ← map_add, h0, Complex.mul_conj, Complex.normSq_eq_norm_sq, hA] at h1
  norm_num at h1

def IX_zero {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) (X Y W : ℤ) (hF : FF ζ X Y W h 1 = 0) (h1 : I ζ Y + I ζ W = 0) : I ζ X = 0 := by
  rw [FF_one] at hF
  have hz := zne hh hζ
  have h2 : I ζ (X + h) + I ζ (X - h) = (ζ ^ ((0:ℤ) + h) + ζ ^ ((0:ℤ) - h)) * I ζ X := by
    simp only [I, zpow_add₀ hz, zpow_sub₀ hz, neg_add, neg_sub, zpow_neg, zpow_zero]
    field_simp; ring
  have h3 : (ζ ^ ((0:ℤ) + h) + ζ ^ ((0:ℤ) - h)) * I ζ X = 0 := by
    rw [← h2]; linear_combination hF + h1
  exact (mul_eq_zero.1 h3).resolve_left (pq_ne_zero hh hζ 0)

def dich {h : ℕ} (hh : 0 < h) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (8 * h)) {q q' : ℕ} (hq' : q' ∣ q) (hqh : q ∣ h) (hq2 : ∀ a : ℤ, (q : ℤ) ∣ 2 * a → (q' : ℤ) ∣ a)
    (X Y W : ℤ) (hF : FF ζ X Y W h 1 = 0) (hG : ∀ r, G q ζ X Y W h r = 0) :
    I ζ Y = I ζ (X + h) ∨ I ζ Y = I ζ (X - h) ∨ I ζ X = 0 ∨
      ((q' : ℤ) ∣ X ∧ (q' : ℤ) ∣ Y ∧ (q' : ℤ) ∣ W) := by
  have hz := zne hh hζ
  have dqh : (q : ℤ) ∣ (h : ℤ) := by exact_mod_cast hqh
  have dq : (q' : ℤ) ∣ (q : ℤ) := by exact_mod_cast hq'
  have Inz : ∀ e : ℤ, ζ ^ e ≠ 0 := fun e => zpow_ne_zero e hz
  have nn : ∀ e : ℤ, ‖-ζ ^ e‖ = 1 := fun e => by rw [norm_neg, nrm hh hζ]
  by_cases hX : (q' : ℤ) ∣ X
  swap
  · have a1 : (q : ℤ) ∣ X + h - X := by simpa using dqh
    have a2 : ¬ (q : ℤ) ∣ -X - h - X := fun hd => hX (hq2 X (by
      have := (dvd_add hd dqh).neg_right; ring_nf at this ⊢; exact this))
    have a3 : (q : ℤ) ∣ X - h - X := by simpa using dqh
    have a4 : ¬ (q : ℤ) ∣ -X + h - X := fun hd => hX (hq2 X (by
      have := (dvd_sub hd dqh).neg_right; ring_nf at this ⊢; exact this))
    have both : ∀ Z : ℤ, (q : ℤ) ∣ Z - X → ¬ (q : ℤ) ∣ -Z - X := fun Z h1 h2 => hX (hq2 X (by
      have := (dvd_add h1 h2).neg_right; ring_nf at this ⊢; exact this))
    have g := hG X
    simp only [G, a1, a2, a3, a4, if_true, if_false] at g
    have fin : ∀ A B : ℂ, ‖A‖ = 1 → ‖B‖ = 1 → ζ ^ (X + h) + ζ ^ (X - h) = A + B →
        A = ζ ^ (X + h) ∨ A = ζ ^ (X - h) := fun A B hA hB e =>
      unit_pair (nrm hh hζ _) (nrm hh hζ _) hA hB e (pq_ne_zero hh hζ X)
    have c1 : ∀ e : ℤ, ζ ^ Y = ζ ^ e → I ζ Y = I ζ e := fun e he => by
      simp only [I, zpow_neg, he]
    have c2 : ∀ e : ℤ, -ζ ^ (-Y) = ζ ^ e → I ζ Y = I ζ e := fun e he => by
      simp only [I, zpow_neg] at he ⊢
      rw [← he, inv_neg, inv_inv]; ring
    by_cases b1 : (q : ℤ) ∣ Y - X
    · have b2 := both Y b1
      by_cases b3 : (q : ℤ) ∣ W - X
      · have b4 := both W b3
        simp only [b1, b2, b3, b4, if_true, if_false] at g
        rcases fin _ _ (nrm hh hζ Y) (nrm hh hζ W) (by linear_combination g) with e | e
        · exact Or.inl (c1 _ e)
        · exact Or.inr (Or.inl (c1 _ e))
      · by_cases b4 : (q : ℤ) ∣ -W - X
        · simp only [b1, b2, b3, b4, if_true, if_false] at g
          rcases fin _ _ (nrm hh hζ Y) (nn (-W)) (by linear_combination g) with e | e
          · exact Or.inl (c1 _ e)
          · exact Or.inr (Or.inl (c1 _ e))
        · simp only [b1, b2, b3, b4, if_true, if_false] at g
          exact absurd (by linear_combination g) (pq_ne_unit hh hζ X (nrm hh hζ Y))
    · by_cases b2 : (q : ℤ) ∣ -Y - X
      · by_cases b3 : (q : ℤ) ∣ W - X
        · have b4 := both W b3
          simp only [b1, b2, b3, b4, if_true, if_false] at g
          rcases fin _ _ (nn (-Y)) (nrm hh hζ W) (by linear_combination g) with e | e
          · exact Or.inl (c2 _ e)
          · exact Or.inr (Or.inl (c2 _ e))
        · by_cases b4 : (q : ℤ) ∣ -W - X
          · simp only [b1, b2, b3, b4, if_true, if_false] at g
            rcases fin _ _ (nn (-Y)) (nn (-W)) (by linear_combination g) with e | e
            · exact Or.inl (c2 _ e)
            · exact Or.inr (Or.inl (c2 _ e))
          · simp only [b1, b2, b3, b4, if_true, if_false] at g
            exact absurd (by linear_combination g) (pq_ne_unit hh hζ X (nn (-Y)))
      · by_cases b3 : (q : ℤ) ∣ W - X
        · have b4 := both W b3
          simp only [b1, b2, b3, b4, if_true, if_false] at g
          exact absurd (by linear_combination g) (pq_ne_unit hh hζ X (nrm hh hζ W))
        · by_cases b4 : (q : ℤ) ∣ -W - X
          · simp only [b1, b2, b3, b4, if_true, if_false] at g
            exact absurd (by linear_combination g) (pq_ne_unit hh hζ X (nn (-W)))
          · simp only [b1, b2, b3, b4, if_true, if_false] at g
            exact absurd (by linear_combination g) (pq_ne_zero hh hζ X)
  · have main : ∀ Y W : ℤ, (∀ r, G q ζ X Y W h r = 0) → ¬ (q' : ℤ) ∣ Y → I ζ Y + I ζ W = 0 := by
      intro Y W hG hY
      have dh : (q' : ℤ) ∣ h := dq.trans dqh
      have a : ∀ e : ℤ, (q' : ℤ) ∣ e → ¬ (q : ℤ) ∣ e - Y := fun e he hd => hY (by
        have := dvd_sub he (dq.trans hd); simpa using this)
      have a1 := a _ (dvd_add hX dh)
      have a2 := a _ (dvd_sub hX.neg_right dh)
      have a3 := a _ (dvd_sub hX dh)
      have a4 := a _ (dvd_add hX.neg_right dh)
      have a5 : ¬ (q : ℤ) ∣ -Y - Y := fun hd => hY (hq2 Y (by
        have := hd.neg_right; ring_nf at this ⊢; exact this))
      have both : (q : ℤ) ∣ W - Y → ¬ (q : ℤ) ∣ -W - Y := fun h1 h2 => hY (hq2 Y (by
        have := (dvd_add h1 h2).neg_right; ring_nf at this ⊢; exact this))
      have g := hG Y
      simp only [G, a1, a2, a3, a4, a5, if_true, if_false, sub_self, dvd_zero] at g
      by_cases b3 : (q : ℤ) ∣ W - Y
      · have b4 := both b3
        simp only [b3, b4, if_true, if_false] at g
        have : ζ ^ W = -ζ ^ Y := by linear_combination -g
        simp only [I, zpow_neg, this, inv_neg]; ring
      · by_cases b4 : (q : ℤ) ∣ -W - Y
        · simp only [b3, b4, if_true, if_false] at g
          have : ζ ^ Y = ζ ^ (-W) := by linear_combination -g
          have h2 : ζ ^ (-Y) = ζ ^ W := by rw [zpow_neg, this, zpow_neg, inv_inv]
          simp only [I, this, h2]; ring
        · simp only [b3, b4, if_false] at g
          exact absurd (by linear_combination -g) (Inz Y)
    by_cases hY : (q' : ℤ) ∣ Y
    · by_cases hW : (q' : ℤ) ∣ W
      · exact Or.inr (Or.inr (Or.inr ⟨hX, hY, hW⟩))
      · refine Or.inr (Or.inr (Or.inl (IX_zero hh hζ X Y W hF ?_)))
        rw [add_comm]
        refine main W Y (fun r => ?_) hW
        rw [← hG r]; simp only [G]; ring
    · exact Or.inr (Or.inr (Or.inl (IX_zero hh hζ X Y W hF (main Y W hG hY))))
end

/-- conclusion of the classification -/
def Concl (ζ : ℂ) (h : ℕ) (X Y W : ℤ) : Prop :=
  I ζ Y = I ζ (X + h) ∨ I ζ Y = I ζ (X - h) ∨ I ζ X = 0 ∨
      (ζ ^ (48 * X) = 1 ∧ ζ ^ (48 * Y) = 1 ∧ ζ ^ (48 * W) = 1)

def I_pow (ζ : ℂ) (p : ℕ) (e : ℤ) : I (ζ ^ p) e = I ζ (p * e) := by
  simp only [I]; rw [← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 2; ring

def descend {p h : ℕ} {ζ : ℂ} {X Y W : ℤ}
    (hd : (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ W) (hF : FF ζ X Y W (p * h : ℕ) 1 = 0)
    (ih : ∀ X Y W : ℤ, FF (ζ ^ p) X Y W h 1 = 0 → Concl (ζ ^ p) h X Y W) :
    Concl ζ (p * h) X Y W := by
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩, ⟨W, rfl⟩⟩ := hd
  have e1 : (p : ℤ) * X + (p * h : ℕ) = p * (X + h) := by push_cast; ring
  have e2 : (p : ℤ) * X - (p * h : ℕ) = p * (X - h) := by push_cast; ring
  have := ih X Y W (by rw [FF_one] at hF ⊢; rw [e1, e2] at hF; simp only [I_pow]; exact hF)
  unfold Concl at this ⊢
  rw [e1, e2]
  simp only [I_pow] at this
  have e3 : ∀ E : ℤ, (ζ ^ p) ^ (48 * E) = ζ ^ (48 * (p * E)) := fun E => by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  rwa [e3, e3, e3] at this

def G_all_zero {q k : ℕ} (hq : 0 < q) (hk : 0 < k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (q * k))
    (X Y W h : ℤ) (hF : ∀ j ∈ Finset.range q, FF ζ X Y W h (1 + j * k) = 0) (r : ℤ) :
    G q ζ X Y W h r = 0 := by
  have := G_id hq hk hζ X Y W h r
  rw [Finset.sum_eq_zero (fun j hj => by rw [hF j hj, mul_zero])] at this
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  exact (mul_eq_zero.1 this.symm).resolve_left hq0

def cop_of {q k : ℕ} (hqk : ∀ r : ℕ, r.Prime → r ∣ q → r ∣ k) (j : ℕ) :
    IsCoprime (1 + (j : ℤ) * k) ((q * k : ℕ) : ℤ) := by
  have : IsCoprime ((1 + j * k : ℕ) : ℤ) ((q * k : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.mul_right ?_ ?_ 
    · refine Nat.Coprime.symm (Nat.Coprime.symm (Nat.coprime_of_dvd fun r hr h1 h2 => ?_))
      have h3 := (hqk r hr h2).mul_left j
      have := (Nat.dvd_add_left h3).1 h1
      exact hr.one_lt.ne' (Nat.dvd_one.1 this)
    · simp
  exact_mod_cast this

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 100000 in
def zmod5 : ∀ x y w : ZMod 5, (∀ r : ZMod 5, r = x ∨ r = -x ∨ r = y ∨ r = -y ∨ r = w ∨ r = -w) →
    (x = 0 ∧ y ≠ -y ∧ y ≠ 0 ∧ y ≠ w ∧ y ≠ -w) ∨ (y = 0 ∧ x ≠ 0 ∧ w ≠ 0 ∧ x ≠ -x ∧ w ≠ -w ∧ x ≠ w ∧ x ≠ -w) ∨
    (w = 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ -x ∧ y ≠ -y ∧ x ≠ y ∧ x ≠ -y) := by decide

def no_three_half {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) (h : 2 * (ζ + ζ⁻¹) = 3) : False := by
  have i1 : IsIntegral ℤ ζ := IsIntegral.of_pow hm (by rw [hζ]; exact isIntegral_one)
  have i2 : IsIntegral ℤ ζ⁻¹ := IsIntegral.of_pow hm (by rw [inv_pow, hζ, inv_one]; exact isIntegral_one)
  have i3 := i1.add i2
  have e : ζ + ζ⁻¹ = algebraMap ℚ ℂ (3 / 2) := by
    simp only [map_div₀, map_ofNat]; linear_combination h / 2
  rw [e] at i3
  have i4 : IsIntegral ℤ (3 / 2 : ℚ) := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 i3
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 i4
  have : (2 * z : ℚ) = 3 := by simp at hz; rw [hz]; norm_num
  have h3 : 2 * z = 3 := by exact_mod_cast this
  omega

def five_case {p h' : ℕ} (hp5' : p = 5) (hh' : 0 < h') {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (8 * (p * h'))) (X Y W : ℤ) (k j0 : ℕ) (K : ℂ)
    (id : ∀ r, (p : ℂ) * G p ζ X Y W (p * h' : ℕ) r = (ζ ^ k) ^ (-(j0 : ℤ) * r) * K)
    (hall : ∀ r : ZMod p, r = X ∨ r = -X ∨ r = Y ∨ r = -Y ∨ r = W ∨ r = -W) : False := by
  subst hp5'
  have hh : 0 < 5 * h' := by positivity
  have hz : ζ ≠ 0 := zne hh hζ
  have hη0 : ζ ^ k ≠ 0 := pow_ne_zero _ hz
  have dv : ∀ a b : ℤ, ((5 : ℕ) : ℤ) ∣ a - b ↔ (a : ZMod 5) = b := by
    intro a b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have hzp : (((5 * h' : ℕ) : ℤ) : ZMod 5) = 0 := by push_cast; rw [show (5 : ZMod 5) = 0 by reduce_mod_char]; simp
  have h5 : (5 : ZMod 5) = 0 := by reduce_mod_char
  have hc : ((5 * h' : ℕ) : ℤ) = 5 * (h' : ℤ) := by push_cast; rfl
  simp only [hc] at id
  have g : ∀ r : ℤ, G 5 ζ X Y W (5 * (h' : ℤ)) r =
      (if (X : ZMod 5) = r then ζ ^ (X + 5 * (h' : ℤ)) else 0)
      - (if -(X : ZMod 5) = r then ζ ^ (-X - 5 * (h' : ℤ)) else 0)
      + (if (X : ZMod 5) = r then ζ ^ (X - 5 * (h' : ℤ)) else 0)
      - (if -(X : ZMod 5) = r then ζ ^ (-X + 5 * (h' : ℤ)) else 0)
      - (if (Y : ZMod 5) = r then ζ ^ Y else 0) + (if -(Y : ZMod 5) = r then ζ ^ (-Y) else 0)
      - (if (W : ZMod 5) = r then ζ ^ W else 0) + (if -(W : ZMod 5) = r then ζ ^ (-W) else 0) := by
    intro r
    simp only [G, dv]
    push_cast
    simp only [h5, zero_mul, add_zero, sub_zero]
  have nG : ∀ r, ‖(5:ℂ) * G 5 ζ X Y W (5 * (h' : ℤ)) r‖ = ‖K‖ := by
    intro r
    have := id r
    push_cast at this
    rw [this, norm_mul, ← zpow_natCast, ← zpow_mul, nrm hh hζ, one_mul]
  have nn : ∀ e : ℤ, ‖ζ ^ e‖ = 1 := nrm hh hζ
  have bad : ∀ a b, G 5 ζ X Y W (5 * (h' : ℤ)) a = ζ ^ (X + (5 * (h' : ℤ))) + ζ ^ (X - (5 * (h' : ℤ))) →
      ‖G 5 ζ X Y W (5 * (h' : ℤ)) b‖ = 1 → False := by
    intro a b ha hb
    have h1 := (nG a).trans (nG b).symm
    rw [norm_mul, norm_mul, hb] at h1
    have h2 : ‖G 5 ζ X Y W (5 * (h' : ℤ)) a‖ = 1 := by
      have : ‖(5:ℂ)‖ ≠ 0 := by norm_num
      exact mul_left_cancel₀ this h1
    exact pq_ne_unit hh hζ X h2 (by rw [hc]; exact ha.symm)
  rcases zmod5 X Y W hall with ⟨h1, h2, h3, h4, h5'⟩ | ⟨h1, h2, h3, h4, h5', h6, h7⟩ | ⟨h1, h2, h3, h4, h5', h6, h7⟩
  · have gY := g Y
    have gY' := g (-Y)
    have g0 := g 0
    have e1 : ¬ (0 : ZMod 5) = Y := fun h => h3 h.symm
    have e2 : ¬ (W : ZMod 5) = Y := fun h => h4 h.symm
    have e3 : ¬ -(W : ZMod 5) = Y := fun h => h5' h.symm
    have e4 : ¬ -(Y : ZMod 5) = Y := fun h => h2 h.symm
    have e5 : ¬ (0 : ZMod 5) = -Y := fun h => h3 (neg_eq_zero.1 h.symm)
    have e6 : ¬ (W : ZMod 5) = -Y := fun h => h5' (by rw [h, neg_neg])
    have e7 : ¬ -(W : ZMod 5) = -Y := fun h => h4 (neg_injective h).symm
    have e8 : ¬ (Y : ZMod 5) = 0 := h3
    have e9 : ¬ -(Y : ZMod 5) = 0 := fun h => h3 (neg_eq_zero.1 h)
    have hW0 : ¬ (W : ZMod 5) = 0 := by
      intro hw
      have := hall
      rw [h1, hw] at this
      revert this
      generalize (Y : ZMod 5) = y
      revert y; decide
    have e10 : ¬ -(W : ZMod 5) = 0 := fun h => hW0 (neg_eq_zero.1 h)
    push_cast at gY gY' g0
    simp only [h1, e1, e2, e3, e4, e5, e6, e7, h2, neg_zero, if_true, if_false, e8, e9, hW0, e10] at gY gY' g0
    have i1 := id Y
    have i2 := id (-Y)
    have i3 := id 0
    push_cast at gY gY' g0 i1 i2 i3
    rw [gY] at i1; rw [gY'] at i2; rw [g0] at i3
    simp only [mul_zero, zpow_zero, one_mul] at i3
    have hpr : (ζ ^ k) ^ (-(j0 : ℤ) * Y) * (ζ ^ k) ^ (-(j0 : ℤ) * -Y) = 1 := by
      rw [← zpow_add₀ hη0]; ring_nf; simp
    have hpr2 : ζ ^ Y * ζ ^ (-Y) = 1 := by rw [← zpow_add₀ hz]; simp
    have hsq : (ζ ^ (X + 5 * (h' : ℤ)) - ζ ^ (-X - 5 * (h' : ℤ)) + ζ ^ (X - 5 * (h' : ℤ)) - ζ ^ (-X + 5 * (h' : ℤ))) ^ 2 = -1 := by
      have h25 : (5:ℂ)^2 * (ζ ^ (X + 5 * (h' : ℤ)) - ζ ^ (-X - 5 * (h' : ℤ)) + ζ ^ (X - 5 * (h' : ℤ)) - ζ ^ (-X + 5 * (h' : ℤ))) ^ 2 = 5 ^ 2 * (-1) := by
        have l1 : (5:ℂ)^2 * (ζ ^ (X + 5 * (h' : ℤ)) - ζ ^ (-X - 5 * (h' : ℤ)) + ζ ^ (X - 5 * (h' : ℤ)) - ζ ^ (-X + 5 * (h' : ℤ))) ^ 2 = K * K := by
          rw [← i3]; ring
        have l2 : K * K = ((ζ ^ k) ^ (-(j0 : ℤ) * Y) * K) * ((ζ ^ k) ^ (-(j0 : ℤ) * -Y) * K) := by
          linear_combination (-K * K) * hpr
        rw [l1, l2, ← i1, ← i2]
        linear_combination (-25 : ℂ) * hpr2
      exact mul_left_cancel₀ (by norm_num) h25
    refine no_three_half (ζ := ζ ^ (2 * X)) (m := 8 * (5 * h')) (by positivity) ?_ ?_
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    · have om := om4 hh hζ
      push_cast at om
      have n1 : ζ ^ X ≠ 0 := zpow_ne_zero _ hz
      have n2 : ζ ^ (5 * (h' : ℤ)) ≠ 0 := zpow_ne_zero _ hz
      have om' : (ζ ^ (5 * (h' : ℤ))) ^ 4 = -1 := by
        rw [← om, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      have hX2 : ζ ^ (2 * X) = (ζ ^ X) ^ 2 := by rw [mul_comm, zpow_mul]; norm_cast
      rw [hX2]
      simp only [zpow_add₀ hz, zpow_sub₀ hz, zpow_neg] at hsq
      generalize ζ ^ X = x at *
      generalize ζ ^ (5 * (h' : ℤ)) = o at *
      have hsq' : (x * x - 1) ^ 2 * (o ^ 2 + 1) ^ 2 = - (x * o) ^ 2 := by
        field_simp at hsq
        linear_combination hsq
      have h3 : o ^ 2 * (2 * (x * x - 1) ^ 2 + x ^ 2) = 0 := by
        linear_combination hsq' - (x * x - 1) ^ 2 * om'
      have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ n2)
      field_simp
      linear_combination h4
  · refine bad X W ?_ ?_
    · have gX := g X
      have e1 : ¬ -(X : ZMod 5) = X := fun h => h4 h.symm
      have e2 : ¬ (0 : ZMod 5) = X := fun h => h2 h.symm
      have e3 : ¬ (W : ZMod 5) = X := fun h => h6 h.symm
      have e4 : ¬ -(W : ZMod 5) = X := fun h => h7 h.symm
      push_cast at gX ⊢
      simp only [h1, e1, e2, e3, e4, neg_zero, if_true, if_false] at gX
      rw [gX]; ring
    · have gW := g W
      have e1 : ¬ (X : ZMod 5) = W := h6
      have e2 : ¬ -(X : ZMod 5) = W := fun h => h7 (by rw [← h, neg_neg])
      have e3 : ¬ (0 : ZMod 5) = W := fun h => h3 h.symm
      have e4 : ¬ -(W : ZMod 5) = W := fun h => h5' h.symm
      push_cast at gW ⊢
      simp only [h1, e1, e2, e3, e4, neg_zero, if_true, if_false] at gW
      rw [gW]
      have := nn W
      simpa using this
  · refine bad X Y ?_ ?_
    · have gX := g X
      have e1 : ¬ -(X : ZMod 5) = X := fun h => h4 h.symm
      have e2 : ¬ (0 : ZMod 5) = X := fun h => h2 h.symm
      have e3 : ¬ (Y : ZMod 5) = X := fun h => h6 h.symm
      have e4 : ¬ -(Y : ZMod 5) = X := fun h => h7 h.symm
      push_cast at gX ⊢
      simp only [h1, e1, e2, e3, e4, neg_zero, if_true, if_false] at gX
      rw [gX]; ring
    · have gW := g Y
      have e1 : ¬ (X : ZMod 5) = Y := h6
      have e2 : ¬ -(X : ZMod 5) = Y := fun h => h7 (by rw [← h, neg_neg])
      have e3 : ¬ (0 : ZMod 5) = Y := fun h => h3 h.symm
      have e4 : ¬ -(Y : ZMod 5) = Y := fun h => h5' h.symm
      push_cast at gW ⊢
      simp only [h1, e1, e2, e3, e4, neg_zero, if_true, if_false] at gW
      rw [gW]
      have := nn Y
      simpa using this

def prime_case {p h' : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hh' : 0 < h') (hnd : ¬ p ∣ h') {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (8 * (p * h'))) (X Y W : ℤ) (hF : FF ζ X Y W (p * h' : ℕ) 1 = 0) (r : ℤ) :
    G p ζ X Y W (p * h' : ℕ) r = 0 := by
  have hh : 0 < p * h' := by positivity
  set k := 8 * h' with hk
  have hkp : 0 < k := by positivity
  have hζ' : IsPrimitiveRoot ζ (p * k) := by rw [show p * k = 8 * (p * h') by rw [hk]; ring]; exact hζ
  have hpk : Nat.Coprime k p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, hk]
    intro hd
    rcases hp.dvd_mul.1 hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h1))
      omega
    · exact hnd h1
  -- the bad j
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.Coprime.eq_one_of_dvd hpk.symm h0; omega
  set j0 := (-(k : ZMod p)⁻¹).val with hj0
  have hj0p : j0 < p := ZMod.val_lt _
  have good : ∀ j < p, j ≠ j0 → FF ζ X Y W (p * h' : ℕ) (1 + (j : ℤ) * k) = 0 := by
    intro j hj hne
    refine FF_zero (by positivity) hζ' X Y W _ hF _ ?_
    have : IsCoprime ((1 + j * k : ℕ) : ℤ) ((p * k : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      refine Nat.Coprime.mul_right ?_ (by simp)
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
      intro h0
      push_cast at h0
      have h1 : (j : ZMod p) = -(k : ZMod p)⁻¹ := by
        have h2 : (j : ZMod p) * k = -1 := by linear_combination h0
        rw [← mul_one (j : ZMod p), ← mul_inv_cancel₀ hk0, ← mul_assoc, h2]; ring
      apply hne
      rw [hj0, ← h1, ZMod.val_natCast, Nat.mod_eq_of_lt hj]
    exact_mod_cast this
  set K := FF ζ X Y W (p * h' : ℕ) (1 + (j0 : ℤ) * k) with hK
  have hz : ζ ≠ 0 := zne hh hζ
  have hη0 : ζ ^ k ≠ 0 := pow_ne_zero _ hz
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have id : ∀ r, (p : ℂ) * G p ζ X Y W (p * h' : ℕ) r = (ζ ^ k) ^ (-(j0 : ℤ) * r) * K := by
    intro r
    rw [← G_id hp.pos hkp hζ' X Y W _ r]
    rw [Finset.sum_eq_single j0]
    · intro j hj hne
      rw [good j (Finset.mem_range.1 hj) hne, mul_zero]
    · intro hn; exact absurd (Finset.mem_range.2 hj0p) hn
  suffices hK0 : K = 0 by
    have := id r; rw [hK0, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hp0
  -- divisibility translation
  have dv : ∀ a b : ℤ, (p : ℤ) ∣ a - b ↔ (a : ZMod p) = b := by
    intro a b
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have hh0 : ((p * h' : ℕ) : ℤ) = (p : ℤ) * h' := by push_cast; rfl
  have hzp : (((p * h' : ℕ) : ℤ) : ZMod p) = 0 := by rw [hh0]; push_cast; simp
  by_cases hall : ∀ r : ZMod p, r = X ∨ r = -X ∨ r = Y ∨ r = -Y ∨ r = W ∨ r = -W
  · exfalso
    have hcard : p ≤ 6 := by
      have : (Finset.univ : Finset (ZMod p)) ⊆ ({(X : ZMod p), -(X : ZMod p), (Y : ZMod p), -(Y : ZMod p), (W : ZMod p), -(W : ZMod p)} : Finset (ZMod p)) := by
        intro r _; simpa using hall r
      have h2 := Finset.card_le_card this
      rw [Finset.card_univ, ZMod.card] at h2
      exact h2.trans Finset.card_le_six
    have hp5' : p = 5 := by
      have : p ≠ 6 := fun h6 => absurd (h6 ▸ hp) (by norm_num)
      omega
    exact five_case hp5' hh' hζ X Y W k j0 K id hall
  · push Not at hall
    obtain ⟨r0, a1, a2, a3, a4, a5, a6⟩ := hall
    have hr : ((r0.val : ℤ) : ZMod p) = r0 := by simp
    have h0 : G p ζ X Y W (p * h' : ℕ) (r0.val : ℤ) = 0 := by
      simp only [G, dv, hr]
      push_cast [hzp]
      simp only [CharP.cast_eq_zero, zero_mul, add_zero, sub_zero, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, if_false]
    have := id (r0.val : ℤ)
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ hη0)

def classify (h : ℕ) : 0 < h → ∀ (ζ : ℂ), IsPrimitiveRoot ζ (8 * h) → ∀ (X Y W : ℤ),
    FF ζ X Y W h 1 = 0 → Concl ζ h X Y W := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro hh ζ hζ X Y W hF
  have step : ∀ (q q' h' : ℕ), h = q' * h' → 1 < q' → q' ∣ q → q ∣ h →
      (∀ a : ℤ, (q : ℤ) ∣ 2 * a → (q' : ℤ) ∣ a) → (∀ r, G q ζ X Y W h r = 0) → Concl ζ h X Y W := by
    intro q q' h' e hq1 hq' hqh hq2 hG
    rcases dich hh hζ hq' hqh hq2 X Y W hF hG with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · subst e
      have hh' : 0 < h' := Nat.pos_of_mul_pos_left hh
      refine descend h1 hF fun X Y W hF' => ih h' (by nlinarith) hh' _ ?_ X Y W hF'
      exact hζ.pow (by positivity) (by ring)
  have stepq : ∀ (q q' h' : ℕ), h = q' * h' → 1 < q' → q' ∣ q → q ∣ h →
      (∀ a : ℤ, (q : ℤ) ∣ 2 * a → (q' : ℤ) ∣ a) → (∀ k, 8 * h = q * k → ∀ r : ℕ, r.Prime → r ∣ q → r ∣ k) →
      Concl ζ h X Y W := by
    intro q q' h' e hq1 hq' hqh hq2 hk
    refine step q q' h' e hq1 hq' hqh hq2 fun r => ?_
    obtain ⟨k, hk1⟩ : q ∣ 8 * h := hqh.mul_left 8
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqh hh
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; omega
      · exact h0
    have hζ' : IsPrimitiveRoot ζ (q * k) := hk1 ▸ hζ
    refine G_all_zero hq0 hk0 hζ' X Y W h (fun j _ => ?_) r
    exact FF_zero (by positivity) hζ' X Y W h hF _ (cop_of (hk k hk1) j)
  by_cases h5 : ∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ h
  · obtain ⟨p, hp, hp5, h', rfl⟩ := h5
    have hodd : ∀ a : ℤ, (p : ℤ) ∣ 2 * a → (p : ℤ) ∣ a := fun a ha => by
      rcases (Nat.prime_iff_prime_int.1 hp).dvd_mul.1 ha with h1 | h1
      · have := Int.le_of_dvd (by norm_num) h1; omega
      · exact h1
    by_cases hd : p ∣ h'
    · refine stepq p p h' rfl hp.one_lt dvd_rfl ⟨h', rfl⟩ hodd ?_
      intro k hk r hr hrp
      rw [(Nat.prime_dvd_prime_iff_eq hr hp).1 hrp]
      have : k = 8 * h' := by
        have : p * k = p * (8 * h') := by rw [← hk]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      rw [this]; exact hd.mul_left 8
    · exact step p p h' rfl hp.one_lt dvd_rfl ⟨h', rfl⟩ hodd
        (prime_case hp hp5 (Nat.pos_of_mul_pos_left hh) hd hζ X Y W hF)
  by_cases h4 : 4 ∣ h
  · obtain ⟨c, rfl⟩ := h4
    refine stepq 4 2 (2 * c) (by ring) (by norm_num) (by norm_num) ⟨c, rfl⟩ (fun a ha => by
      push_cast at ha ⊢; omega) ?_
    intro k hk r hr hr4
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from hr4))
    subst this; omega
  by_cases h9 : 9 ∣ h
  · obtain ⟨c, rfl⟩ := h9
    refine stepq 3 3 (3 * c) (by ring) (by norm_num) (by norm_num) ⟨3 * c, by ring⟩ (fun a ha => by
      push_cast at ha ⊢; omega) ?_
    intro k hk r hr hr4
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 hr4
    subst this; omega
  have h6 : h ∣ 6 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    rcases k with _ | _ | k
    · simp
    · simp at hk ⊢
      have : p < 5 := by by_contra hc; exact h5 ⟨p, hp, by omega, hk⟩
      interval_cases p
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
      · norm_num
      · norm_num
      · exact absurd hp (by norm_num)
    · have hk2 : p ^ 2 ∣ h := (pow_dvd_pow p (by omega)).trans hk
      have hp1 : p ∣ h := (dvd_pow_self p (by norm_num)).trans hk2
      have : p < 5 := by by_contra hc; exact h5 ⟨p, hp, by omega, hp1⟩
      interval_cases p
      · exact absurd hp (by norm_num)
      · exact absurd hp (by norm_num)
      · exact absurd hk2 h4
      · exact absurd hk2 h9
      · exact absurd hp (by norm_num)
  refine Or.inr (Or.inr (Or.inr ?_))
  have : ∀ E : ℤ, ζ ^ (48 * E) = 1 := fun E => by
    rw [hζ.zpow_eq_one_iff_dvd]
    obtain ⟨c, hc⟩ := h6
    exact ⟨c * E, by push_cast; rw [show (48:ℤ) = 8 * 6 by norm_num, show (6:ℤ) = h * c by exact_mod_cast hc]; ring⟩
  exact ⟨this X, this Y, this W⟩
end OMA.Aux338423
namespace OMA.Aux338423

def Sp (n a b c : ℕ) : Prop := ∃ t ∈ SL, 96 * a = t.1 * n ∧ 96 * b = t.2.1 * n ∧ 96 * c = t.2.2 * n

noncomputable def om : ℂ := Complex.exp (2 * Real.pi * Complex.I / 48)

def om_prim : IsPrimitiveRoot om 48 := by
  have := Complex.isPrimitiveRoot_exp 48 (by norm_num); simpa [om] using this

def om_nat (j : ℤ) : om ^ j = om ^ (j % 48).toNat ∧ om ^ (-j) = om ^ (48 - (j % 48).toNat) := by
  have h48 : om ^ (48 : ℤ) = 1 := by
    rw [show (48 : ℤ) = ((48 : ℕ) : ℤ) from rfl, zpow_natCast]; exact om_prim.pow_eq_one
  have e1 : j = (j % 48).toNat + 48 * (j / 48) := by have := Int.emod_add_mul_ediv j 48; lia
  have e2 : -j = ((48 - (j % 48).toNat : ℕ) : ℤ) + 48 * (-(j / 48) - 1) := by
    have := Int.emod_add_mul_ediv j 48; have := Int.emod_nonneg j (by norm_num : (48 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 48); push_cast; lia
  have hz : om ≠ 0 := om_prim.ne_zero (by norm_num)
  constructor
  · conv_lhs => rw [e1]
    rw [zpow_add₀ hz, zpow_mul, h48, one_zpow, mul_one, zpow_natCast]
  · rw [e2, zpow_add₀ hz, zpow_mul, h48, one_zpow, mul_one, zpow_natCast]

def toNat_lt (j : ℤ) : (j % 48).toNat < 48 := by
  have := Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 48); have := Int.emod_nonneg j (by norm_num : (48 : ℤ) ≠ 0); lia

section

def sn_eq_iff {n : ℕ} (hn : 0 < n) (x y : ℤ) : sn n x = sn n y ↔ ∃ t : ℤ, x - y = 8 * n * t ∨ x + y - 4 * n = 8 * n * t := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_ne_zero
  rw [sn, sn, Real.sin_eq_sin_iff]
  constructor
  · rintro ⟨t, h | h⟩
    · refine ⟨-t, Or.inl ?_⟩
      field_simp at h
      have : ((x - y : ℤ) : ℝ) = ((8 * n * (-t) : ℤ) : ℝ) := by push_cast; nlinarith [h]
      exact_mod_cast this
    · refine ⟨t, Or.inr ?_⟩
      field_simp at h
      have : ((x + y - 4 * n : ℤ) : ℝ) = ((8 * n * t : ℤ) : ℝ) := by push_cast; nlinarith [h]
      exact_mod_cast this
  · rintro ⟨t, h | h⟩
    · refine ⟨-t, Or.inl ?_⟩
      have : (x : ℝ) = y + 8 * n * t := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h; push_cast at this; grind
      rw [this]; push_cast; field_simp; grind
    · refine ⟨t, Or.inr ?_⟩
      have : (x : ℝ) = 8 * n * t + 4 * n - y := by
        have := congrArg (fun z : ℤ => (z : ℝ)) h; push_cast at this; grind
      rw [this]; field_simp; grind

def dv8 {n : ℕ} (hn : 0 < n) (z : ℤ) (h1 : -24 * (n : ℤ) < z) (h2 : z < 24 * n) :
    (∃ t : ℤ, z = 8 * n * t) ↔ z = -16 * n ∨ z = -8 * n ∨ z = 0 ∨ z = 8 * n ∨ z = 16 * n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨t, rfl⟩
    have a : t < 3 := by by_contra hc; nlinarith
    have b : -3 < t := by by_contra hc; nlinarith
    interval_cases t <;> lia
  · rintro (h | h | h | h | h)
    exacts [⟨-2, by rw [h]; grind⟩, ⟨-1, by rw [h]; grind⟩, ⟨0, by rw [h]; grind⟩, ⟨1, by rw [h]; grind⟩, ⟨2, by rw [h]; grind⟩]

def sn_eq_iff' {n : ℕ} (hn : 0 < n) (x y : ℤ) (h1 : -24 * (n : ℤ) < x - y) (h2 : x - y < 24 * n) (h3 : -24 * (n : ℤ) < x + y - 4 * n)
    (h4 : x + y - 4 * n < 24 * n) : sn n x = sn n y ↔
    ((x - y = -16 * n ∨ x - y = -8 * n ∨ x - y = 0 ∨ x - y = 8 * n ∨ x - y = 16 * n) ∨
     (x + y - 4 * n = -16 * n ∨ x + y - 4 * n = -8 * n ∨ x + y - 4 * n = 0 ∨ x + y - 4 * n = 8 * n ∨ x + y - 4 * n = 16 * n)) := by
  rw [sn_eq_iff hn, exists_or, dv8 hn _ h1 h2, dv8 hn _ h3 h4]

def snpm {n : ℕ} (hn : 0 < n) (X : ℤ) : sn n (X + n) + sn n (X - n) = √2 * sn n X := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : sn n (X + n) = Real.sin (Real.pi * X / (4 * n) + Real.pi / 4) := by
    rw [sn]; congr 1; push_cast; field_simp
  have e2 : sn n (X - n) = Real.sin (Real.pi * X / (4 * n) - Real.pi / 4) := by
    rw [sn]; congr 1; push_cast; field_simp
  rw [e1, e2, sn, Real.sin_add, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; grind

section atoms
def at1 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((a : ℤ) + c - b) + n) ↔
    ((c = 0 ∨ 2 * c = n) ∨ (8 * a + 7 * n = 8 * b ∨ 8 * a + 3 * n = 8 * b ∨ 8 * a = 8 * b + n ∨ 8 * a = 8 * b + 5 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
def at2 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((c : ℤ) - b - a) - n) = sn n (8 * ((a : ℤ) + c - b) - n) ↔
    ((a = 0 ∨ 2 * a = n) ∨ (8 * c + 5 * n = 8 * b ∨ 8 * c + n = 8 * b ∨ 8 * c = 8 * b + 3 * n ∨ 8 * c = 8 * b + 7 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
def at3 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((a : ℤ) + c - b) - n) ↔
    ((8 * c = n ∨ 8 * c = 5 * n) ∨ (8 * a + 6 * n = 8 * b ∨ 8 * a + 2 * n = 8 * b ∨ 8 * a = 8 * b + 2 * n ∨ 8 * a = 8 * b + 6 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
def at4 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((c : ℤ) - b - a) - n) = sn n (8 * ((a : ℤ) + c - b) + n) ↔
    ((8 * a = 3 * n ∨ 8 * a = 7 * n) ∨ (8 * c + 6 * n = 8 * b ∨ 8 * c + 2 * n = 8 * b ∨ 8 * c = 8 * b + 2 * n ∨ 8 * c = 8 * b + 6 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
def at5 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((a : ℤ) + c - b)) = 0 ↔
    (8 * a + 8 * c + 4 * n = 8 * b ∨ 8 * a + 8 * c = 8 * b ∨ 8 * a + 8 * c = 8 * b + 4 * n ∨ 8 * a + 8 * c = 8 * b + 8 * n ∨ 8 * a + 8 * c = 8 * b + 12 * n) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have ha' : (a : ℤ) < n := by exact_mod_cast ha
  have hb' : (b : ℤ) < n := by exact_mod_cast hb
  have hc' : (c : ℤ) < n := by exact_mod_cast hc
  rw [sn_zero_iff hn]
  constructor
  · rintro ⟨t, ht⟩
    have u : t < 4 := by by_contra hcc; nlinarith
    have v : -2 < t := by by_contra hcc; nlinarith
    interval_cases t <;> lia
  · intro h
    rcases h with h | h | h | h | h
    exacts [⟨-1, by lia⟩, ⟨0, by lia⟩, ⟨1, by lia⟩, ⟨2, by lia⟩, ⟨3, by lia⟩]
def at6 {n : ℕ} (hn : 0 < n) (a : ℕ) (b : ℕ) (c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) : sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((c : ℤ) - b - a) - n + 4 * n) ↔
    ((b = 0 ∨ 2 * b = n) ∨ (8 * a + 7 * n = 8 * c ∨ 8 * a + 3 * n = 8 * c ∨ 8 * a = 8 * c + n ∨ 8 * a = 8 * c + 5 * n)) := by
  rw [sn_eq_iff' hn _ _ (by lia) (by lia) (by lia) (by lia)]; lia
end atoms

/-- the three families, real form -/
def Fm_iff {n : ℕ} (hn : 0 < n) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) :
    Fm n a b c ↔
    (sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((a : ℤ) + c - b) + n) ∧ sn n (8 * ((c : ℤ) - b - a) - n) = sn n (8 * ((a : ℤ) + c - b) - n)) ∨
    (sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((a : ℤ) + c - b) - n) ∧ sn n (8 * ((c : ℤ) - b - a) - n) = sn n (8 * ((a : ℤ) + c - b) + n)) ∨
    (sn n (8 * ((a : ℤ) + c - b)) = 0 ∧ sn n (8 * ((a : ℤ) - b - c) + n) = sn n (8 * ((c : ℤ) - b - a) - n + 4 * n)) := by
  rw [at1 hn a b c ha hb hc, at2 hn a b c ha hb hc, at3 hn a b c ha hb hc, at4 hn a b c ha hb hc, at5 hn a b c ha hb hc,
    at6 hn a b c ha hb hc]
  rfl

def E_zpow {n : ℕ} (hn : 0 < n) (e : ℤ) : (E n 1) ^ e = E n e := by
  rw [E, E, ← Complex.exp_int_mul]; congr 1; push_cast; grind

def E1_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (E n 1) (8 * n) := by
  have : E n 1 = Complex.exp (2 * Real.pi * Complex.I / ((8 * n : ℕ) : ℂ)) := by
    rw [E]; congr 1; have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp; grind
  rw [this]; exact Complex.isPrimitiveRoot_exp _ (by positivity)

def I_E {n : ℕ} (hn : 0 < n) (e : ℤ) : I (E n 1) e = 2 * Complex.I * (sn n e : ℂ) := by
  rw [I, E_zpow hn, E_zpow hn]
  apply Complex.ext
  · simp only [Complex.sub_re, E_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    push_cast
    rw [show Real.pi * -(e : ℝ) / (4 * n) = -(Real.pi * e / (4 * n)) by grind, Real.cos_neg]; grind
  · simp only [Complex.sub_im, E_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, sn]
    push_cast
    rw [show Real.pi * -(e : ℝ) / (4 * n) = -(Real.pi * e / (4 * n)) by grind, Real.sin_neg]; grind

def I_inj {n : ℕ} (hn : 0 < n) {x y : ℤ} (h : I (E n 1) x = I (E n 1) y) : sn n x = sn n y := by
  rw [I_E hn, I_E hn] at h
  have : (sn n x : ℂ) = sn n y := mul_left_cancel₀ (by simp) h
  exact_mod_cast this

def E_om {n : ℕ} (hn : 0 < n) (e j : ℤ) (h : 6 * e = n * j) : E n e = om ^ j := by
  rw [om, ← Complex.exp_int_mul, E]
  congr 1
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' : (6 : ℂ) * e = n * j := by exact_mod_cast h
  have : (e : ℂ) = n * j / 6 := by rw [← h']; grind
  push_cast; rw [this]; field_simp; grind

def h1_scale {n : ℕ} (hn : 0 < n) (m k l : ℕ) (hm : 0 < m) : h1 (m * n) (m * k) (m * l) ↔ h1 n k l := by
  simp only [h1, Nat.mul_left_comm _ m, ← Nat.mul_add, Nat.mul_lt_mul_left hm, Nat.mul_right_inj hm.ne', Nat.mul_le_mul_left_iff hm]
def h2_scale {n : ℕ} (hn : 0 < n) (m k l : ℕ) (hm : 0 < m) : h2 (m * n) (m * k) (m * l) ↔ h2 n k l := by
  simp only [h2, Nat.mul_left_comm _ m, ← Nat.mul_add, Nat.mul_lt_mul_left hm, Nat.mul_right_inj hm.ne', Nat.mul_le_mul_left_iff hm,
    Nat.mul_pos_iff_of_pos_left hm]
def ng_scale {n : ℕ} (hn : 0 < n) (m k : ℕ) (hm : 0 < m) : ng (m * n) (m * k) = m * ng n k := by
  unfold ng
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk, if_neg (by positivity), Nat.mul_sub]
def h3_scale {n : ℕ} (hn : 0 < n) (m k l : ℕ) (hm : 0 < m) : h3 (m * n) (m * k) (m * l) ↔ h3 n k l := by
  unfold h3; rw [ng_scale hn m k hm, ng_scale hn m l hm, h1_scale hn m _ _ hm]
def Fm_scale {n : ℕ} (hn : 0 < n) (m a b c : ℕ) (hm : 0 < m) : Fm (m * n) (m * a) (m * b) (m * c) ↔ Fm n a b c := by
  simp only [Fm, Nat.mul_left_comm _ m, ← Nat.mul_add, Nat.mul_right_inj hm.ne', mul_eq_zero, hm.ne', false_or]
end

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

section

def DD_pm {n : ℕ} (hn : 0 < n) (a b c : ℕ) : DD n a b c ↔ √2 * sn n (8 * ((a : ℤ) + c - b)) = sn n (8 * ((a : ℤ) - b - c) + n) + sn n (8 * ((c : ℤ) - b - a) - n) := by
  rw [DD, snpm hn]

def snv {n : ℕ} (hn : 0 < n) (e j r : ℤ) (h : 6 * e = n * j) (hr : j % 48 = r) : sn n e = Real.sin (Real.pi * r / 24) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : (e : ℝ) = n * j / 6 := by
    have : ((6 * e : ℤ) : ℝ) = ((n * j : ℤ) : ℝ) := by rw [h]
    push_cast at this; linarith
  have e2 : j = r + 48 * (j / 48) := by have := Int.emod_add_mul_ediv j 48; lia
  rw [sn, e1, e2]
  rw [show Real.pi * ((n : ℝ) * ((r + 48 * (j / 48) : ℤ) : ℝ) / 6) / (4 * n) = Real.pi * r / 24 + ((j / 48 : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; field_simp; ring]
  exact Real.sin_add_int_mul_two_pi _ _
end

def sv24 : Real.sin (Real.pi * (24 : ℤ) / 24) = 0 := by
  rw [show Real.pi * ((24 : ℤ) : ℝ) / 24 = Real.pi by push_cast; ring, Real.sin_pi]
def sv0 : Real.sin (Real.pi * (0 : ℤ) / 24) = 0 := by simp
def sv4 : Real.sin (Real.pi * (4 : ℤ) / 24) = 1 / 2 := by
  rw [show Real.pi * ((4 : ℤ) : ℝ) / 24 = Real.pi / 6 by push_cast; ring, Real.sin_pi_div_six]
def sv20 : Real.sin (Real.pi * (20 : ℤ) / 24) = 1 / 2 := by
  rw [show Real.pi * ((20 : ℤ) : ℝ) / 24 = Real.pi - Real.pi / 6 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_six]
def sv28 : Real.sin (Real.pi * (28 : ℤ) / 24) = -1 / 2 := by
  rw [show Real.pi * ((28 : ℤ) : ℝ) / 24 = Real.pi / 6 + Real.pi by push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_six]; ring
def sv44 : Real.sin (Real.pi * (44 : ℤ) / 24) = -1 / 2 := by
  rw [show Real.pi * ((44 : ℤ) : ℝ) / 24 = (Real.pi - Real.pi / 6) + Real.pi by push_cast; ring, Real.sin_add_pi,
    Real.sin_pi_sub, Real.sin_pi_div_six]; ring
def sv6 : Real.sin (Real.pi * (6 : ℤ) / 24) = √2 / 2 := by
  rw [show Real.pi * ((6 : ℤ) : ℝ) / 24 = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_four]
def sv18 : Real.sin (Real.pi * (18 : ℤ) / 24) = √2 / 2 := by
  rw [show Real.pi * ((18 : ℤ) : ℝ) / 24 = Real.pi - Real.pi / 4 by push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_four]
def sv30 : Real.sin (Real.pi * (30 : ℤ) / 24) = -(√2 / 2) := by
  rw [show Real.pi * ((30 : ℤ) : ℝ) / 24 = Real.pi / 4 + Real.pi by push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_four]
def sv42 : Real.sin (Real.pi * (42 : ℤ) / 24) = -(√2 / 2) := by
  rw [show Real.pi * ((42 : ℤ) : ℝ) / 24 = (Real.pi - Real.pi / 4) + Real.pi by push_cast; ring, Real.sin_add_pi,
    Real.sin_pi_sub, Real.sin_pi_div_four]

def DD_sp {n : ℕ} (hn : 0 < n) (a b c : ℕ) (h : Sp n a b c) : DD n a b c := by
  rw [DD_pm hn]
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨t, ht, h1, h2, h3⟩ := h
  simp only [SL, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h1 h2 h3
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (-4) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-48) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-18) := by lia
    rw [snv hn _ _ 44 hX (by norm_num), snv hn _ _ 0 hY (by norm_num), snv hn _ _ 30 hW (by norm_num)]; simp only [sv44, sv0, sv30]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (-6) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-52) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-20) := by lia
    rw [snv hn _ _ 42 hX (by norm_num), snv hn _ _ 44 hY (by norm_num), snv hn _ _ 28 hW (by norm_num)]; simp only [sv42, sv44, sv28]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (-4) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-54) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-24) := by lia
    rw [snv hn _ _ 44 hX (by norm_num), snv hn _ _ 42 hY (by norm_num), snv hn _ _ 24 hW (by norm_num)]; simp only [sv44, sv42, sv24]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (4) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-42) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-24) := by lia
    rw [snv hn _ _ 4 hX (by norm_num), snv hn _ _ 6 hY (by norm_num), snv hn _ _ 24 hW (by norm_num)]; simp only [sv4, sv6, sv24]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (6) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-44) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-28) := by lia
    rw [snv hn _ _ 6 hX (by norm_num), snv hn _ _ 4 hY (by norm_num), snv hn _ _ 20 hW (by norm_num)]; simp only [sv6, sv4, sv20]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (4) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-48) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-30) := by lia
    rw [snv hn _ _ 4 hX (by norm_num), snv hn _ _ 0 hY (by norm_num), snv hn _ _ 18 hW (by norm_num)]; simp only [sv4, sv0, sv18]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (44) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-18) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (0) := by lia
    rw [snv hn _ _ 44 hX (by norm_num), snv hn _ _ 30 hY (by norm_num), snv hn _ _ 0 hW (by norm_num)]; simp only [sv44, sv30, sv0]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (20) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-30) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-24) := by lia
    rw [snv hn _ _ 20 hX (by norm_num), snv hn _ _ 18 hY (by norm_num), snv hn _ _ 24 hW (by norm_num)]; simp only [sv20, sv18, sv24]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (52) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-24) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (6) := by lia
    rw [snv hn _ _ 4 hX (by norm_num), snv hn _ _ 24 hY (by norm_num), snv hn _ _ 6 hW (by norm_num)]; simp only [sv4, sv24, sv6]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (42) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-20) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-4) := by lia
    rw [snv hn _ _ 42 hX (by norm_num), snv hn _ _ 28 hY (by norm_num), snv hn _ _ 44 hW (by norm_num)]; simp only [sv42, sv28, sv44]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (28) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-24) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-18) := by lia
    rw [snv hn _ _ 28 hX (by norm_num), snv hn _ _ 24 hY (by norm_num), snv hn _ _ 30 hW (by norm_num)]; simp only [sv28, sv24, sv30]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (18) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-28) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-28) := by lia
    rw [snv hn _ _ 18 hX (by norm_num), snv hn _ _ 20 hY (by norm_num), snv hn _ _ 20 hW (by norm_num)]; simp only [sv18, sv20, sv20]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (54) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-28) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (4) := by lia
    rw [snv hn _ _ 6 hX (by norm_num), snv hn _ _ 20 hY (by norm_num), snv hn _ _ 4 hW (by norm_num)]; simp only [sv6, sv20, sv4]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (44) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-24) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-6) := by lia
    rw [snv hn _ _ 44 hX (by norm_num), snv hn _ _ 24 hY (by norm_num), snv hn _ _ 42 hW (by norm_num)]; simp only [sv44, sv24, sv42]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (30) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-20) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-20) := by lia
    rw [snv hn _ _ 30 hX (by norm_num), snv hn _ _ 28 hY (by norm_num), snv hn _ _ 28 hW (by norm_num)]; simp only [sv30, sv28, sv28]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (20) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-24) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-30) := by lia
    rw [snv hn _ _ 20 hX (by norm_num), snv hn _ _ 24 hY (by norm_num), snv hn _ _ 18 hW (by norm_num)]; simp only [sv20, sv24, sv18]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (52) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-30) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (0) := by lia
    rw [snv hn _ _ 4 hX (by norm_num), snv hn _ _ 18 hY (by norm_num), snv hn _ _ 0 hW (by norm_num)]; simp only [sv4, sv18, sv0]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (28) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-18) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-24) := by lia
    rw [snv hn _ _ 28 hX (by norm_num), snv hn _ _ 30 hY (by norm_num), snv hn _ _ 24 hW (by norm_num)]; simp only [sv28, sv30, sv24]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (18) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (4) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-44) := by lia
    rw [snv hn _ _ 18 hX (by norm_num), snv hn _ _ 4 hY (by norm_num), snv hn _ _ 4 hW (by norm_num)]; simp only [sv18, sv4, sv4]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (20) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (0) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-42) := by lia
    rw [snv hn _ _ 20 hX (by norm_num), snv hn _ _ 0 hY (by norm_num), snv hn _ _ 6 hW (by norm_num)]; simp only [sv20, sv0, sv6]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (20) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (6) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-48) := by lia
    rw [snv hn _ _ 20 hX (by norm_num), snv hn _ _ 6 hY (by norm_num), snv hn _ _ 0 hW (by norm_num)]; simp only [sv20, sv6, sv0]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (28) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-6) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-48) := by lia
    rw [snv hn _ _ 28 hX (by norm_num), snv hn _ _ 42 hY (by norm_num), snv hn _ _ 0 hW (by norm_num)]; simp only [sv28, sv42, sv0]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (28) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (0) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-54) := by lia
    rw [snv hn _ _ 28 hX (by norm_num), snv hn _ _ 0 hY (by norm_num), snv hn _ _ 42 hW (by norm_num)]; simp only [sv28, sv0, sv42]
    nlinarith [s2]
  · have hX : 6 * (8 * ((a : ℤ) + c - b)) = n * (30) := by lia
    have hY : 6 * (8 * ((a : ℤ) - b - c) + n) = n * (-4) := by lia
    have hW : 6 * (8 * ((c : ℤ) - b - a) - n) = n * (-52) := by lia
    rw [snv hn _ _ 30 hX (by norm_num), snv hn _ _ 44 hY (by norm_num), snv hn _ _ 44 hW (by norm_num)]; simp only [sv30, sv44, sv44]
    nlinarith [s2]

def DD_fm {n : ℕ} (hn : 0 < n) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n) (h : Fm n a b c) : DD n a b c := by
  rw [Fm_iff hn a b c ha hb hc] at h
  rw [DD]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring
  · have := snpm hn (8 * ((a : ℤ) + c - b))
    rw [h1, mul_zero] at this
    rw [h2, sn_shift hn]
    push_cast at this ⊢
    linarith

def DD_fwd {n : ℕ} (hn : 0 < n) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n)
    (hh : (h1 n a b ∧ h2 n a c) ∨ (h1 n b c ∧ h3 n b a) ∨ (h2 n c a ∧ h3 n c b)) (hD : DD n a b c) : Fm n a b c ∨ Sp n a b c := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  set X : ℤ := 8 * ((a : ℤ) + c - b) with hX
  set Y : ℤ := 8 * ((a : ℤ) - b - c) + n with hY
  set W : ℤ := 8 * ((c : ℤ) - b - a) - n with hW
  have hD' : sn n (X + n) + sn n (X - n) = sn n Y + sn n W := by rw [hX, hY, hW]; exact hD
  have hF : FF (E n 1) X Y W n 1 = 0 := by
    rw [FF_one, I_E hn, I_E hn, I_E hn, I_E hn]
    have : ((sn n (X + n) : ℝ) : ℂ) + (sn n (X - n) : ℝ) = (sn n Y : ℝ) + (sn n W : ℝ) := by exact_mod_cast hD'
    linear_combination 2 * Complex.I * this
  rcases classify n hn (E n 1) (E1_prim hn) X Y W hF with c1 | c1 | c1 | ⟨c1, c2, c3⟩
  · left
    have e1 := I_inj hn c1
    rw [Fm_iff hn a b c ha hb hc]
    left
    have e2 : sn n W = sn n (X - n) := by linarith
    exact ⟨e1, e2⟩
  · left
    have e1 := I_inj hn c1
    rw [Fm_iff hn a b c ha hb hc]
    right; left
    have e2 : sn n W = sn n (X + n) := by linarith
    exact ⟨e1, e2⟩
  · left
    have e1 : sn n X = 0 := by
      have := I_inj hn (x := X) (y := 0) (by rw [c1]; simp [I])
      rw [this]; simp [sn]
    rw [Fm_iff hn a b c ha hb hc]
    right; right
    refine ⟨e1, ?_⟩
    rw [sn_shift hn, ← hY, ← hW]
    have := snpm hn X
    rw [e1, mul_zero] at this
    linarith
  · have dv : ∀ Z : ℤ, (E n 1) ^ (48 * Z) = 1 → ∃ z : ℤ, 6 * Z = n * z := by
      intro Z hZ
      rw [E_zpow hn, show (1 : ℂ) = E n 0 by simp [E], E_eq_iff hn] at hZ
      obtain ⟨z, hz⟩ := hZ
      exact ⟨z, by linarith⟩
    obtain ⟨x, hx⟩ := dv X c1
    obtain ⟨y, hy⟩ := dv Y c2
    obtain ⟨w, hw⟩ := dv W c3
    have ka : 96 * (a : ℤ) = n * (x - w - 6) := by rw [hX, hW] at *; linarith
    have kb : 96 * (b : ℤ) = n * (-(y + w)) := by rw [hY, hW] at *; linarith
    have kc : 96 * (c : ℤ) = n * (x - y + 6) := by rw [hX, hY] at *; linarith
    have bd : ∀ (u : ℕ) (κ : ℤ), u < n → 96 * (u : ℤ) = n * κ → 0 ≤ κ ∧ κ < 96 := by
      intro u κ hu e
      have hu' : (u : ℤ) < n := by exact_mod_cast hu
      constructor <;> nlinarith
    obtain ⟨ba1, ba2⟩ := bd a _ ha ka
    obtain ⟨bb1, bb2⟩ := bd b _ hb kb
    obtain ⟨bc1, bc2⟩ := bd c _ hc kc
    obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = x - w - 6 := ⟨(x - w - 6).toNat, by lia⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = -(y + w) := ⟨(-(y + w)).toNat, by lia⟩
    obtain ⟨C, hC⟩ : ∃ C : ℕ, (C : ℤ) = x - y + 6 := ⟨(x - y + 6).toNat, by lia⟩
    have nA : 96 * a = n * A := by have : ((96 * a : ℕ) : ℤ) = ((n * A : ℕ) : ℤ) := by push_cast; rw [hA]; exact ka
                                   exact_mod_cast this
    have nB : 96 * b = n * B := by have : ((96 * b : ℕ) : ℤ) = ((n * B : ℕ) : ℤ) := by push_cast; rw [hB]; exact kb
                                   exact_mod_cast this
    have nC : 96 * c = n * C := by have : ((96 * c : ℕ) : ℤ) = ((n * C : ℕ) : ℤ) := by push_cast; rw [hC]; exact kc
                                   exact_mod_cast this
    -- the relation mod p
    have rel : (om ^ (x + 6) - om ^ (-(x + 6))) + (om ^ (x - 6) - om ^ (-(x - 6))) =
        (om ^ y - om ^ (-y)) + (om ^ w - om ^ (-w)) := by
      have h1' := E_om hn (X + n) (x + 6) (by linarith)
      have h2' := E_om hn (X - n) (x - 6) (by linarith)
      have h3' := E_om hn (-(X + n)) (-(x + 6)) (by linarith)
      have h4' := E_om hn (-(X - n)) (-(x - 6)) (by linarith)
      have h5' := E_om hn Y y (by linarith)
      have h6' := E_om hn W w (by linarith)
      have h7' := E_om hn (-Y) (-y) (by linarith)
      have h8' := E_om hn (-W) (-w) (by linarith)
      rw [FF_one] at hF
      simp only [I, E_zpow hn] at hF
      rw [← h1', ← h2', ← h3', ← h4', ← h5', ← h6', ← h7', ← h8']
      rw [show -(X - (n : ℤ)) = -X + n by ring, show -(X + (n : ℤ)) = -X - n by ring] at *
      linear_combination hF
    obtain ⟨o1, o1'⟩ := om_nat (x + 6)
    obtain ⟨o2, o2'⟩ := om_nat (x - 6)
    obtain ⟨o3, o3'⟩ := om_nat y
    obtain ⟨o4, o4'⟩ := om_nat w
    rw [o1, o1', o2, o2', o3, o3', o4, o4'] at rel
    have md := modp' om_prim (toNat_lt _) (toNat_lt _) (toNat_lt _) (toNat_lt _) rel
    obtain ⟨x', hx'⟩ : ∃ x' : ℕ, (x' : ℤ) = x % 48 := ⟨(x % 48).toNat, by lia⟩
    obtain ⟨y', hy'⟩ : ∃ y' : ℕ, (y' : ℤ) = y % 48 := ⟨(y % 48).toNat, by lia⟩
    obtain ⟨w', hw'⟩ : ∃ w' : ℕ, (w' : ℤ) = w % 48 := ⟨(w % 48).toNat, by lia⟩
    have q1 : ((x + 6) % 48).toNat = (x' + 6) % 48 := by lia
    have q2 : ((x - 6) % 48).toNat = (x' + 42) % 48 := by lia
    have q3 : (y % 48).toNat = y' := by lia
    have q4 : (w % 48).toNat = w' := by lia
    rw [q1, q2, q3, q4] at md
    have hh' : (h1 96 A B ∧ h2 96 A C) ∨ (h1 96 B C ∧ h3 96 B A) ∨ (h2 96 C A ∧ h3 96 C B) := by
      rw [← h1_scale (by norm_num : 0 < 96) n A B hn, ← h2_scale (by norm_num : 0 < 96) n A C hn,
        ← h1_scale (by norm_num : 0 < 96) n B C hn, ← h3_scale (by norm_num : 0 < 96) n B A hn,
        ← h2_scale (by norm_num : 0 < 96) n C A hn, ← h3_scale (by norm_num : 0 < 96) n C B hn,
        ← nA, ← nB, ← nC, mul_comm n 96, h1_scale hn _ _ _ (by norm_num), h2_scale hn _ _ _ (by norm_num),
        h1_scale hn _ _ _ (by norm_num), h3_scale hn _ _ _ (by norm_num),
        h2_scale hn _ _ _ (by norm_num), h3_scale hn _ _ _ (by norm_num)]
      exact hh
    have r := chk_sound (x := x') (y := y') (w := w') (by lia) (by lia) (by lia) (by lia) (by lia) (by lia) md
      (by lia) (by lia) (by lia) hh'
    rcases r with r | r
    · left
      rw [← Fm_scale (by norm_num : 0 < 96) n A B C hn, ← nA, ← nB, ← nC, mul_comm n 96, Fm_scale hn 96 a b c (by norm_num)] at r
      exact r
    · right
      exact ⟨(A, B, C), r, by rw [nA, mul_comm], by rw [nB, mul_comm], by rw [nC, mul_comm]⟩

def DD_iff_fs {n : ℕ} (hn : 0 < n) (a b c : ℕ) (ha : a < n) (hb : b < n) (hc : c < n)
    (hh : (h1 n a b ∧ h2 n a c) ∨ (h1 n b c ∧ h3 n b a) ∨ (h2 n c a ∧ h3 n c b)) :
    DD n a b c ↔ Fm n a b c ∨ Sp n a b c :=
  ⟨DD_fwd hn a b c ha hb hc hh, fun h => h.elim (DD_fm hn a b c ha hb hc) (DD_sp hn a b c)⟩
end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

/-- number of l < n with A < 8 l < B -/
def cI (n A B : ℕ) : ℕ := min n ((B + 7) / 8) - (A / 8 + 1)
def b2n (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

def c1f (n k : ℕ) : ℕ :=
  if 8 * k < 3 * n then cI n (5 * n) (8 * k + 6 * n) + min n ((8 * k + 7 - 2 * n) / 8)
  else if 8 * k = 3 * n then 0
  else if 8 * k < 7 * n then
    (if 8 * k = 4 * n then cI n (3 * n) (5 * n) else if 8 * k = 5 * n then cI n (4 * n) (5 * n)
     else cI n (8 * k - 2 * n) (5 * n) - b2n (4 * n < 8 * k ∧ 8 * k < 5 * n ∧ n % 8 = 0)
       - b2n (5 * n < 8 * k ∧ 8 * k < 6 * n ∧ n % 2 = 0))
  else if 8 * k = 7 * n then 0
  else cI n (5 * n) (8 * k - 2 * n)

def c2f (n k : ℕ) : ℕ :=
  if k = 0 ∨ 8 * k = 4 * n then 0
  else if 8 * k < 4 * n then
    (if 8 * k = 3 * n then cI n (4 * n) (5 * n)
     else cI n (4 * n) (8 * k + 4 * n) - b2n (n < 8 * k ∧ 8 * k < 3 * n ∧ n % 8 = 0))
  else if 8 * k = 5 * n then cI n (3 * n) (4 * n)
  else cI n (8 * k - 4 * n) (4 * n) - b2n (5 * n < 8 * k ∧ 8 * k < 7 * n ∧ n % 8 = 0)

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def card_iv (n A B : ℕ) : ((Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B)).card = cI n A B := by
  have : (Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B) = Finset.Ico (A / 8 + 1) (min n ((B + 7) / 8)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; rfl

def card_lo (n C D : ℕ) : ((Finset.range n).filter (fun l => 8 * l + C < D)).card = min n ((D + 7 - C) / 8) := by
  have : (Finset.range n).filter (fun l => 8 * l + C < D) = Finset.range (min n ((D + 7 - C) / 8)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

def card_iv_pt (n A B C : ℕ) :
    ((Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B ∧ 8 * l ≠ C)).card =
      cI n A B - (if C % 8 = 0 ∧ A < C ∧ C < B ∧ C < 8 * n then 1 else 0) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B))
    (fun l => 8 * l ≠ C)
  rw [Finset.filter_filter, Finset.filter_filter, card_iv] at h
  have e1 : (Finset.range n).filter (fun l => (A < 8 * l ∧ 8 * l < B) ∧ ¬ 8 * l ≠ C) =
      if C % 8 = 0 ∧ A < C ∧ C < B ∧ C < 8 * n then {C / 8} else ∅ := by
    ext l; split_ifs with h
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
  have e2 : (Finset.range n).filter (fun l => (A < 8 * l ∧ 8 * l < B) ∧ 8 * l ≠ C) =
      (Finset.range n).filter (fun l => A < 8 * l ∧ 8 * l < B ∧ 8 * l ≠ C) := by
    apply Finset.filter_congr; intro l _; exact and_assoc
  rw [e1, e2] at h
  split_ifs at h ⊢
  · rw [Finset.card_singleton] at h; omega
  · rw [Finset.card_empty] at h; omega

def card_or (n : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ l, P l → ¬ Q l) :
    ((Finset.range n).filter (fun l => P l ∨ Q l)).card =
      ((Finset.range n).filter P).card + ((Finset.range n).filter Q).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.2 (fun l _ hp hq => h l hp hq)

def fc {n : ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ l, l < n → (P l ↔ Q l)) :
    (Finset.range n).filter P = (Finset.range n).filter Q :=
  Finset.filter_congr (fun l hl => h l (Finset.mem_range.1 hl))

def c1_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : ((Finset.range n).filter (h1 n k)).card = c1f n k := by
  unfold c1f
  split_ifs with r1 r2 r3 r4 r5 r6
  · rw [fc (Q := fun l => (5 * n < 8 * l ∧ 8 * l < 8 * k + 6 * n) ∨ 8 * l + 2 * n < 8 * k)
      (fun l hl => by unfold h1; clear hk; omega),
      card_or _ _ _ (fun l h h' => by clear hk; omega), card_iv, card_lo]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro l _; unfold h1; clear hk; omega
  · rw [fc (Q := fun l => 3 * n < 8 * l ∧ 8 * l < 5 * n) (fun l hl => by unfold h1; clear hk; omega), card_iv]
  · rw [fc (Q := fun l => 4 * n < 8 * l ∧ 8 * l < 5 * n) (fun l hl => by unfold h1; clear hk; omega), card_iv]
  · by_cases q1 : 4 * n < 8 * k ∧ 8 * k < 5 * n
    · rw [fc (Q := fun l => 8 * k - 2 * n < 8 * l ∧ 8 * l < 5 * n ∧ 8 * l ≠ 3 * n) (fun l hl => by unfold h1; clear hk; omega),
        card_iv_pt]
      unfold b2n; split_ifs <;> omega
    by_cases q2 : 5 * n < 8 * k ∧ 8 * k < 6 * n
    · rw [fc (Q := fun l => 8 * k - 2 * n < 8 * l ∧ 8 * l < 5 * n ∧ 8 * l ≠ 4 * n) (fun l hl => by unfold h1; clear hk; omega),
        card_iv_pt]
      unfold b2n; split_ifs <;> omega
    · rw [fc (Q := fun l => 8 * k - 2 * n < 8 * l ∧ 8 * l < 5 * n) (fun l hl => by unfold h1; clear hk; omega), card_iv]
      unfold b2n; split_ifs <;> omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro l _; unfold h1; clear hk; omega
  · rw [fc (Q := fun l => 5 * n < 8 * l ∧ 8 * l < 8 * k - 2 * n) (fun l hl => by unfold h1; clear hk; omega), card_iv]

def c2_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : ((Finset.range n).filter (h2 n k)).card = c2f n k := by
  unfold c2f
  split_ifs with r1 r2 r3 r4
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro l _; unfold h2; clear hk; omega
  · rw [fc (Q := fun l => 4 * n < 8 * l ∧ 8 * l < 5 * n) (fun l hl => by unfold h2; clear hk; omega), card_iv]
  · by_cases q : 8 * k < 3 * n
    · rw [fc (Q := fun l => 4 * n < 8 * l ∧ 8 * l < 8 * k + 4 * n ∧ 8 * l ≠ 5 * n) (fun l hl => by unfold h2; clear hk; omega),
        card_iv_pt]
      unfold b2n; split_ifs <;> omega
    · rw [fc (Q := fun l => 4 * n < 8 * l ∧ 8 * l < 8 * k + 4 * n) (fun l hl => by unfold h2; clear hk; omega), card_iv]
      unfold b2n; split_ifs <;> omega
  · rw [fc (Q := fun l => 3 * n < 8 * l ∧ 8 * l < 4 * n) (fun l hl => by unfold h2; clear hk; omega), card_iv]
  · by_cases q : 5 * n < 8 * k
    · rw [fc (Q := fun l => 8 * k - 4 * n < 8 * l ∧ 8 * l < 4 * n ∧ 8 * l ≠ 3 * n) (fun l hl => by unfold h2; clear hk; omega),
        card_iv_pt]
      unfold b2n; split_ifs <;> omega
    · rw [fc (Q := fun l => 8 * k - 4 * n < 8 * l ∧ 8 * l < 4 * n) (fun l hl => by unfold h2; clear hk; omega), card_iv]
      unfold b2n; split_ifs <;> omega

def ng_lt {n k : ℕ} (hn : 0 < n) (hk : k < n) : ng n k < n := by unfold ng; split_ifs <;> omega
def ng_ng {n k : ℕ} (hk : k < n) : ng n (ng n k) = k := by unfold ng; split_ifs <;> omega

def c3_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : ((Finset.range n).filter (h3 n k)).card = c1f n (ng n k) := by
  rw [← c1_card hn (ng_lt hn hk)]
  apply Finset.card_nbij' (ng n) (ng n)
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hl ⊢
    exact ⟨ng_lt hn hl.1, hl.2⟩
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hl ⊢
    refine ⟨ng_lt hn hl.1, ?_⟩
    show h1 n (ng n k) (ng n (ng n l)); rw [ng_ng hl.1]; exact hl.2
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hl
    exact ng_ng hl.1
  · intro l hl
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hl
    exact ng_ng hl.1

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def XF1 (n k : ℕ) (x : ℕ × ℕ) : Prop := 2 * k = n ∧ x.1 + x.2 = n ∧ 3 * n < 8 * x.1 ∧ 8 * x.1 < 5 * n
def XF2 (n k : ℕ) (x : ℕ × ℕ) : Prop := 2 * x.1 = n ∧ 2 * x.2 = n ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n
def XF3 (n k : ℕ) (x : ℕ × ℕ) : Prop := k = 0 ∧ x.1 + x.2 = n ∧ 5 * n < 8 * x.1 ∧ 8 * x.1 < 6 * n
def XF4 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * x.1 = 8 * x.2 + 3 * n ∧ k + n = x.1 + x.2 ∧ 0 < k ∧ 8 * k < 3 * n ∧ 8 * k ≠ n
def XF5 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * x.1 = 8 * x.2 + 3 * n ∧ k = x.1 + x.2 ∧ 5 * n < 8 * k ∧ 8 * k ≠ 7 * n
def XF6 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * x.2 = 8 * x.1 + n ∧ 8 * k + 4 * n = 8 * x.1 + 8 * x.2 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n
def XF7 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * k = 8 * x.1 + n ∧ 8 * x.2 = 8 * k + n ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n
def XF8 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * x.1 = 8 * k + 3 * n ∧ 8 * x.2 = 8 * k + n ∧ 2 * n < 8 * k ∧ 8 * k < 3 * n
def XF9 (n k : ℕ) (x : ℕ × ℕ) : Prop := 8 * k = 8 * x.1 + n ∧ 8 * k = 8 * x.2 + 3 * n ∧ 5 * n < 8 * k ∧ 8 * k < 6 * n
def XE (n k l p : ℕ) : Prop :=
  XF1 n k (l, p) ∨ XF2 n k (l, p) ∨ XF3 n k (l, p) ∨ XF4 n k (l, p) ∨ XF5 n k (l, p) ∨ XF6 n k (l, p) ∨
  XF7 n k (l, p) ∨ XF8 n k (l, p) ∨ XF9 n k (l, p)

instance (n k l p : ℕ) : Decidable (XE n k l p) := by
  unfold XE XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9; infer_instance
instance (n a b c : ℕ) : Decidable (Sp n a b c) := by unfold Sp; infer_instance

set_option maxHeartbeats 4000000 in
def XA1 {n k l p : ℕ} (hk : k < n) (hl : l < n) (hp : p < n) :
    (h1 n k l ∧ h3 n k p ∧ Fm n p k l) → XE n k l p := by
  rintro ⟨H1, H3, hF⟩
  unfold h3 ng at H3
  unfold h1 at H1 H3
  unfold XE XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9
  dsimp only
  rcases hF with ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨a|a|a|a|a, (b|b)|b|b|b|b⟩ <;>
    split_ifs at H3 <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia) | (by_cases e2k : 2 * k = n <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia))))


def XA2 {n k l p : ℕ} (hk : k < n) (hl : l < n) (hp : p < n) (h : XE n k l p) :
    h1 n k l ∧ h3 n k p ∧ Fm n p k l := by
  unfold XE XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9 at h
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · unfold h1; rcases h with h|h|h|h|h|h|h|h|h <;> lia
  · unfold h3 ng h1; split_ifs <;> rcases h with h|h|h|h|h|h|h|h|h <;> first | lia | omega
  · unfold Fm; rcases h with h|h|h|h|h|h|h|h|h <;> lia

def XE_scale (n m k l p : ℕ) (hm : 0 < m) : XE (m * n) (m * k) (m * l) (m * p) ↔ XE n k l p := by
  simp only [XE, XF1, XF2, XF3, XF4, XF5, XF6, XF7, XF8, XF9, Nat.mul_left_comm _ m, ← Nat.mul_add,
    Nat.mul_lt_mul_left hm, Nat.mul_right_inj hm.ne', ne_eq, mul_eq_zero, hm.ne', false_or, Nat.mul_pos_iff_of_pos_left hm]

def SL_X : ∀ t ∈ SL, h1 96 t.2.1 t.2.2 ∧ h3 96 t.2.1 t.1 ∧ ¬ XE 96 t.2.1 t.2.2 t.1 := by
  unfold XE XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9; decide

def Sp_X {n : ℕ} (hn : 0 < n) {k l p : ℕ} (h : Sp n p k l) : h1 n k l ∧ h3 n k p ∧ ¬ XE n k l p := by
  obtain ⟨t, ht, ea, eb, ec⟩ := h
  obtain ⟨q1, q3, q4⟩ := SL_X t ht
  have e96 : (96 : ℕ) * n = n * 96 := Nat.mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1_scale hn 96 k l (by norm_num), eb, ec, e96, Nat.mul_comm t.2.1, Nat.mul_comm t.2.2,
      h1_scale (by norm_num) n _ _ hn]; exact q1
  · rw [← h3_scale hn 96 k p (by norm_num), eb, ea, e96, Nat.mul_comm t.2.1, Nat.mul_comm t.1,
      h3_scale (by norm_num) n _ _ hn]; exact q3
  · rw [← XE_scale n 96 k l p (by norm_num), eb, ec, ea, e96, Nat.mul_comm t.2.1, Nat.mul_comm t.2.2,
      Nat.mul_comm t.1, XE_scale 96 n _ _ _ hn]; exact q4

def X13_eq {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    X13 n k = (Finset.range n ×ˢ Finset.range n).filter (fun x => XE n k x.1 x.2 ∨ Sp n x.2 k x.1) := by
  classical
  ext ⟨l, p⟩
  simp only [X13, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hl, H1⟩, hp, H3⟩, hD⟩
    refine ⟨⟨hl, hp⟩, ?_⟩
    rcases (DD_iff_fs hn p k l hp hk hl (Or.inr (Or.inl ⟨H1, H3⟩))).1 hD with h | h
    · exact Or.inl (XA1 hk hl hp ⟨H1, H3, h⟩)
    · exact Or.inr h
  · rintro ⟨⟨hl, hp⟩, h | h⟩
    · obtain ⟨H1, H3, hF⟩ := XA2 hk hl hp h
      exact ⟨⟨⟨hl, H1⟩, hp, H3⟩, (DD_iff_fs hn p k l hp hk hl (Or.inr (Or.inl ⟨H1, H3⟩))).2 (Or.inl hF)⟩
    · obtain ⟨H1, H3, -⟩ := Sp_X hn h
      exact ⟨⟨⟨hl, H1⟩, hp, H3⟩, (DD_iff_fs hn p k l hp hk hl (Or.inr (Or.inl ⟨H1, H3⟩))).2 (Or.inr h)⟩

def card_or2 {α : Type} [DecidableEq α] (s : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ s, P x → ¬ Q x) :
    (s.filter (fun x => P x ∨ Q x)).card = (s.filter P).card + (s.filter Q).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter.2 h

def card_pt (n a b : ℕ) (C : Prop) [Decidable C] (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ x : ℕ × ℕ, x.1 < n → x.2 < n → (P x ↔ x.1 = a ∧ x.2 = b ∧ C)) :
    ((Finset.range n ×ˢ Finset.range n).filter P).card = if C ∧ a < n ∧ b < n then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨(a, b), ?_⟩
    ext ⟨l, p⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hl, hp⟩, hx⟩; exact ((hP (l, p) hl hp).1 hx).imp_right And.left
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨h.2.1, h.2.2⟩, (hP (l, p) h.2.1 h.2.2).2 ⟨rfl, rfl, h.1⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨l, p⟩ hx hP'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨rfl, rfl, hC⟩ := (hP (l, p) hx.1 hx.2).1 hP'
    exact h ⟨hC, hx.1, hx.2⟩

def card_line (n A B : ℕ) (C : Prop) [Decidable C] (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ x : ℕ × ℕ, x.1 < n → x.2 < n → (P x ↔ C ∧ x.1 + x.2 = n ∧ A < 8 * x.1 ∧ 8 * x.1 < B)) :
    ((Finset.range n ×ˢ Finset.range n).filter P).card = if C then cI n A B else 0 := by
  split_ifs with hC
  · rw [← card_iv n A B]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · rintro ⟨l, p⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      have := (hP (l, p) hx.1.1 hx.1.2).1 hx.2
      exact ⟨hx.1.1, this.2.2⟩
    · rintro ⟨l, p⟩ hx ⟨l', p'⟩ hx' e
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hx'
      have h1 := (hP (l, p) hx.1.1 hx.1.2).1 hx.2
      have h2 := (hP (l', p') hx'.1.1 hx'.1.2).1 hx'.2
      simp only at e h1 h2
      ext <;> simp only <;> lia
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      refine ⟨(l, n - l), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have hl0 : n - l < n := by lia
      exact ⟨⟨hl.1, hl0⟩, (hP (l, n - l) hl.1 hl0).2 ⟨hC, by simp only; lia, hl.2⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨l, p⟩ hx hP'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact hC ((hP (l, p) hx.1 hx.2).1 hP').1

instance (n k : ℕ) : DecidablePred (XF1 n k) := fun x => by unfold XF1; infer_instance
instance (n k : ℕ) : DecidablePred (XF2 n k) := fun x => by unfold XF2; infer_instance
instance (n k : ℕ) : DecidablePred (XF3 n k) := fun x => by unfold XF3; infer_instance
instance (n k : ℕ) : DecidablePred (XF4 n k) := fun x => by unfold XF4; infer_instance
instance (n k : ℕ) : DecidablePred (XF5 n k) := fun x => by unfold XF5; infer_instance
instance (n k : ℕ) : DecidablePred (XF6 n k) := fun x => by unfold XF6; infer_instance
instance (n k : ℕ) : DecidablePred (XF7 n k) := fun x => by unfold XF7; infer_instance
instance (n k : ℕ) : DecidablePred (XF8 n k) := fun x => by unfold XF8; infer_instance
instance (n k : ℕ) : DecidablePred (XF9 n k) := fun x => by unfold XF9; infer_instance

def xe (n k : ℕ) : ℕ :=
  (if 2 * k = n then cI n (3 * n) (5 * n) else 0) +
  (if (3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n ∧ n % 2 = 0) ∧ n / 2 < n ∧ n / 2 < n then 1 else 0) +
  (if k = 0 then cI n (5 * n) (6 * n) else 0) +
  (if (n % 8 = 0 ∧ (8 * k + 11 * n) % 16 = 0 ∧ 0 < k ∧ 8 * k < 3 * n ∧ 8 * k ≠ n) ∧ (8 * k + 11 * n) / 16 < n ∧ (8 * k + 5 * n) / 16 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ (8 * k + 3 * n) % 16 = 0 ∧ 5 * n < 8 * k ∧ 8 * k ≠ 7 * n) ∧ (8 * k + 3 * n) / 16 < n ∧ (8 * k - 3 * n) / 16 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ (8 * k + 3 * n) % 16 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n) ∧ (8 * k + 3 * n) / 16 < n ∧ (8 * k + 5 * n) / 16 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n) ∧ (8 * k - n) / 8 < n ∧ (8 * k + n) / 8 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ 2 * n < 8 * k ∧ 8 * k < 3 * n) ∧ (8 * k + 3 * n) / 8 < n ∧ (8 * k + n) / 8 < n then 1 else 0) +
  (if (n % 8 = 0 ∧ 5 * n < 8 * k ∧ 8 * k < 6 * n) ∧ (8 * k - n) / 8 < n ∧ (8 * k - 3 * n) / 8 < n then 1 else 0)

def XE_card (n k : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter (fun x => XE n k x.1 x.2)).card = xe n k := by
  have d : ∀ x : ℕ × ℕ, XE n k x.1 x.2 ↔ XF1 n k x ∨ XF2 n k x ∨ XF3 n k x ∨ XF4 n k x ∨ XF5 n k x ∨
      XF6 n k x ∨ XF7 n k x ∨ XF8 n k x ∨ XF9 n k x := fun x => Iff.rfl
  simp only [d]
  unfold xe
  rw [card_or2 _ _ _ (by intro x _; unfold XF1 XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF2 XF3 XF4 XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF3 XF4 XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF4 XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF5 XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF6 XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF7 XF8 XF9; lia),
    card_or2 _ _ _ (by intro x _; unfold XF8 XF9; lia)]
  rw [card_line n (3 * n) (5 * n) (2 * k = n) _ (by intro x _ _; unfold XF1; lia),
    card_pt n (n / 2) (n / 2) (3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n ∧ n % 2 = 0) _ (by intro x _ _; unfold XF2; lia),
    card_line n (5 * n) (6 * n) (k = 0) _ (by intro x _ _; unfold XF3; lia),
    card_pt n ((8 * k + 11 * n) / 16) ((8 * k + 5 * n) / 16) (n % 8 = 0 ∧ (8 * k + 11 * n) % 16 = 0 ∧ 0 < k ∧ 8 * k < 3 * n ∧ 8 * k ≠ n) _ (by intro x _ _; unfold XF4; lia),
    card_pt n ((8 * k + 3 * n) / 16) ((8 * k - 3 * n) / 16) (n % 8 = 0 ∧ (8 * k + 3 * n) % 16 = 0 ∧ 5 * n < 8 * k ∧ 8 * k ≠ 7 * n) _ (by intro x _ _; unfold XF5; lia),
    card_pt n ((8 * k + 3 * n) / 16) ((8 * k + 5 * n) / 16) (n % 8 = 0 ∧ (8 * k + 3 * n) % 16 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n) _ (by intro x _ _; unfold XF6; lia),
    card_pt n ((8 * k - n) / 8) ((8 * k + n) / 8) (n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 5 * n ∧ 2 * k ≠ n) _ (by intro x _ _; unfold XF7; lia),
    card_pt n ((8 * k + 3 * n) / 8) ((8 * k + n) / 8) (n % 8 = 0 ∧ 2 * n < 8 * k ∧ 8 * k < 3 * n) _ (by intro x _ _; unfold XF8; lia),
    card_pt n ((8 * k - n) / 8) ((8 * k - 3 * n) / 8) (n % 8 = 0 ∧ 5 * n < 8 * k ∧ 8 * k < 6 * n) _ (by intro x _ _; unfold XF9; lia)]
  simp only [Nat.add_assoc]

def xcond (n k : ℕ) (t : ℕ × ℕ × ℕ) : Bool := 96 * k == t.2.1 * n && t.2.2 * n % 96 == 0 && t.1 * n % 96 == 0
def xsp (n k : ℕ) : ℕ := (SL.filter (xcond n k)).length

def SL_lt : ∀ t ∈ SL, t.1 < 96 ∧ t.2.1 < 96 ∧ t.2.2 < 96 := by decide
def SL_nd : SL.Nodup := by decide

def Sp_card {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter (fun x => Sp n x.2 k x.1)).card = xsp n k := by
  have e : (Finset.range n ×ˢ Finset.range n).filter (fun x => Sp n x.2 k x.1) =
      (SL.filter (xcond n k)).toFinset.image (fun t => (t.2.2 * n / 96, t.1 * n / 96)) := by
    ext ⟨l, p⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_image]
    simp only [List.mem_toFinset, List.mem_filter, Sp, xcond, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨-, t, ht, ea, eb, ec⟩
      exact ⟨t, ⟨ht, ⟨eb, by lia⟩, by lia⟩, by lia, by lia⟩
    · rintro ⟨t, ⟨ht, ⟨eb, ec⟩, ea⟩, rfl, rfl⟩
      obtain ⟨b1, -, b3⟩ := SL_lt t ht
      have : t.2.2 * n < 96 * n := Nat.mul_lt_mul_of_pos_right b3 hn
      have : t.1 * n < 96 * n := Nat.mul_lt_mul_of_pos_right b1 hn
      exact ⟨⟨by lia, by lia⟩, t, ht, by lia, eb, by lia⟩
  rw [e, Finset.card_image_of_injOn, List.toFinset_card_of_nodup (SL_nd.filter _)]
  · rfl
  · rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht' h
    simp only [Finset.coe_image, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, xcond, Bool.and_eq_true,
      beq_iff_eq, Prod.mk.injEq] at ht ht' h
    have hb : b * n = b' * n := by lia
    have hc : c * n = c' * n := by lia
    have ha : a * n = a' * n := by lia
    rw [Nat.mul_right_cancel hn hb, Nat.mul_right_cancel hn hc, Nat.mul_right_cancel hn ha]

def xf (n k : ℕ) : ℕ := xe n k + xsp n k

def X13_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : (X13 n k).card = xf n k := by
  classical
  rw [X13_eq hn hk, card_or2 _ _ _ (fun x _ hx hs => (Sp_X hn hs).2.2 hx), XE_card, Sp_card hn]
  rfl

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def UX (n k m : ℕ) : Prop :=
  (k + m = n ∧ 2 * n < 8 * k ∧ 8 * k < 6 * n ∧ 2 * k ≠ n ∧ 8 * k ≠ 3 * n ∧ 8 * k ≠ 5 * n ∧
      (n % 2 = 0 ∨ 8 * k < 3 * n ∨ 5 * n < 8 * k)) ∨
  (8 * m = 8 * k + 3 * n ∧ n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 2 * n ∧ 8 * k ≠ 3 * n) ∨
  (8 * k = 8 * m + 3 * n ∧ 4 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k ≠ 5 * n ∧ 8 * k ≠ 6 * n) ∨
  (n % 8 = 0 ∧ 8 * m = 8 * k + 2 * n ∧ 2 * n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 3 * n) ∨
  (n % 8 = 0 ∧ 8 * k = 8 * m + 2 * n ∧ 4 * n < 8 * k ∧ 8 * k < 6 * n ∧ 8 * k ≠ 5 * n) ∨
  (8 * m = 8 * k + n ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n) ∨
  (8 * k = 8 * m + n ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n) ∨
  (8 * m = 5 * n ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n) ∨
  (8 * m = 3 * n ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n)

set_option maxHeartbeats 4000000 in
def UA1 {n k m l : ℕ} (hk : k < n) (hm : m < n) (hl : l < n) (H2 : h2 n k m) (H1 : h1 n k l)
    (hF : Fm n k l m) : UX n k m := by
  unfold h1 at H1
  unfold h2 at H2
  unfold UX
  rcases hF with ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨a|a|a|a|a, (b|b)|b|b|b|b⟩ <;>
    (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia) | (by_cases e2k : 2 * k = n <;> by_cases e3 : 8 * k < 3 * n <;> by_cases e5 : 5 * n < 8 * k <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia))))

set_option maxHeartbeats 4000000 in
def UA2 {n k m p : ℕ} (hk : k < n) (hm : m < n) (hp : p < n) (H2 : h2 n k m) (H3 : h3 n k p)
    (hF : Fm n m p k) : UX n k m := by
  unfold h3 ng at H3
  unfold h1 at H3
  unfold h2 at H2
  unfold UX
  rcases hF with ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨(a|a)|a|a|a|a, (b|b)|b|b|b|b⟩ | ⟨a|a|a|a|a, (b|b)|b|b|b|b⟩ <;>
    split_ifs at H3 <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia) | (by_cases e2k : 2 * k = n <;> by_cases e3 : 8 * k < 3 * n <;> by_cases e5 : 5 * n < 8 * k <;> (first | (exfalso; lia) | (left; lia) | (right; left; lia) | (right; right; left; lia) | (right; right; right; left; lia) | (right; right; right; right; left; lia) | (right; right; right; right; right; left; lia) | (right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; left; lia) | (right; right; right; right; right; right; right; right; lia))))


def h3_of {n k p k' p' : ℕ} (hk : 0 < k) (hp : 0 < p) (e1 : k + k' = n) (e2 : p + p' = n)
    (h : h1 n k' p') : h3 n k p := by
  unfold h3 ng
  rw [if_neg (by lia), if_neg (by lia), show n - k = k' by lia, show n - p = p' by lia]
  exact h

def h3_of0 {n k k' : ℕ} (hk : 0 < k) (e1 : k + k' = n) (h : h1 n k' 0) : h3 n k 0 := by
  unfold h3 ng
  rw [if_neg (by lia), if_pos rfl, show n - k = k' by lia]
  exact h

set_option maxHeartbeats 1000000 in
def UA3 {n k m : ℕ} (hk : k < n) (hm : m < n) (h : UX n k m) :
    h2 n k m ∧ ((∃ l, l < n ∧ h1 n k l ∧ Fm n k l m) ∨ (∃ p, p < n ∧ h3 n k p ∧ Fm n m p k)) := by
  unfold UX at h
  rcases h with h|h|h|h|h|h|h|h|h <;> refine ⟨by unfold h2; lia, ?_⟩ <;>
    obtain ⟨k', hk'⟩ : ∃ k', k + k' = n := ⟨n - k, by omega⟩
  · rcases Nat.lt_or_ge (8 * k) (3 * n) with r | r
    · exact Or.inl ⟨0, by lia, by unfold h1; lia, by unfold Fm; lia⟩
    rcases Nat.lt_or_ge (5 * n) (8 * k) with r' | r'
    · exact Or.inr ⟨0, by lia, h3_of0 (by lia) hk' (by unfold h1; lia), by unfold Fm; lia⟩
    · obtain ⟨w, hw⟩ : ∃ w, 2 * w = n := ⟨n / 2, by omega⟩
      exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · rcases Nat.lt_or_ge (16 * k) (5 * n) with r | r
    · obtain ⟨w, hw⟩ : ∃ w, 8 * w = 16 * k + 3 * n := ⟨(16 * k + 3 * n) / 8, by omega⟩
      exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
    · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 5 * n = 16 * k := ⟨(16 * k - 5 * n) / 8, by omega⟩
      exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · rcases Nat.lt_trichotomy (16 * k) (11 * n) with r | r | r
    · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 3 * n = 16 * k := ⟨(16 * k - 3 * n) / 8, by omega⟩
      obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
      exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩
    · exact Or.inr ⟨0, by lia, h3_of0 (by lia) hk' (by unfold h1; lia), by unfold Fm; lia⟩
    · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 11 * n = 16 * k := ⟨(16 * k - 11 * n) / 8, by omega⟩
      obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
      exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w = 8 * k + n := ⟨k + n / 8, by omega⟩
    obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
    exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w + n = 8 * k := ⟨k - n / 8, by omega⟩
    exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 3 * n = 16 * k := ⟨(16 * k - 3 * n) / 8, by omega⟩
    obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
    exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w + 5 * n = 16 * k := ⟨(16 * k - 5 * n) / 8, by omega⟩
    exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w = 3 * n := ⟨3 * n / 8, by omega⟩
    exact Or.inl ⟨w, by lia, by unfold h1; lia, by unfold Fm; lia⟩
  · obtain ⟨w, hw⟩ : ∃ w, 8 * w = 5 * n := ⟨5 * n / 8, by omega⟩
    obtain ⟨p', hp'⟩ : ∃ p', w + p' = n := ⟨n - w, by omega⟩
    exact Or.inr ⟨w, by lia, h3_of (by lia) (by lia) hk' hp' (by unfold h1; lia), by unfold Fm; lia⟩

def UF0 (n k m : ℕ) : Prop :=
  k + m = n ∧ 2 * n < 8 * k ∧ 8 * k < 6 * n ∧ 2 * k ≠ n ∧ 8 * k ≠ 3 * n ∧ 8 * k ≠ 5 * n ∧
      (n % 2 = 0 ∨ 8 * k < 3 * n ∨ 5 * n < 8 * k)
instance (n k m : ℕ) : Decidable (UF0 n k m) := by unfold UF0; infer_instance
def UF1 (n k m : ℕ) : Prop :=
  8 * m = 8 * k + 3 * n ∧ n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 2 * n ∧ 8 * k ≠ 3 * n ∧ 16 * k ≠ 5 * n
instance (n k m : ℕ) : Decidable (UF1 n k m) := by unfold UF1; infer_instance
def UF2 (n k m : ℕ) : Prop :=
  8 * k = 8 * m + 3 * n ∧ 4 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k ≠ 5 * n ∧ 8 * k ≠ 6 * n ∧ 16 * k ≠ 11 * n
instance (n k m : ℕ) : Decidable (UF2 n k m) := by unfold UF2; infer_instance
def UF3 (n k m : ℕ) : Prop :=
  n % 8 = 0 ∧ 8 * m = 8 * k + 2 * n ∧ 2 * n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 3 * n
instance (n k m : ℕ) : Decidable (UF3 n k m) := by unfold UF3; infer_instance
def UF4 (n k m : ℕ) : Prop :=
  n % 8 = 0 ∧ 8 * k = 8 * m + 2 * n ∧ 4 * n < 8 * k ∧ 8 * k < 6 * n ∧ 8 * k ≠ 5 * n
instance (n k m : ℕ) : Decidable (UF4 n k m) := by unfold UF4; infer_instance
def UF5 (n k m : ℕ) : Prop :=
  8 * m = 8 * k + n ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n ∧ 16 * k ≠ 7 * n
instance (n k m : ℕ) : Decidable (UF5 n k m) := by unfold UF5; infer_instance
def UF6 (n k m : ℕ) : Prop :=
  8 * k = 8 * m + n ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n ∧ 16 * k ≠ 9 * n
instance (n k m : ℕ) : Decidable (UF6 n k m) := by unfold UF6; infer_instance
def UF7 (n k m : ℕ) : Prop :=
  8 * m = 5 * n ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n
instance (n k m : ℕ) : Decidable (UF7 n k m) := by unfold UF7; infer_instance
def UF8 (n k m : ℕ) : Prop :=
  8 * m = 3 * n ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n
instance (n k m : ℕ) : Decidable (UF8 n k m) := by unfold UF8; infer_instance
def UE (n k m : ℕ) : Prop :=
  UF0 n k m ∨ UF1 n k m ∨ UF2 n k m ∨ UF3 n k m ∨ UF4 n k m ∨ UF5 n k m ∨ UF6 n k m ∨ UF7 n k m ∨ UF8 n k m

instance (n k m : ℕ) : Decidable (UE n k m) := by unfold UE; infer_instance

def UE_of_UX {n k m : ℕ} (hk : k < n) (hm : m < n) (h : UX n k m) : UE n k m := by
  unfold UX at h
  unfold UE UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8
  rcases h with h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · by_cases e : 16 * k = 5 * n
    · left; lia
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, e⟩)
  · by_cases e : 16 * k = 11 * n
    · left; lia
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · by_cases e : 16 * k = 7 * n
    · left; lia
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, e⟩)))))
  · by_cases e : 16 * k = 9 * n
    · left; lia
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2, e⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

def UX_of_UE {n k m : ℕ} (h : UE n k m) : UX n k m := by
  unfold UE UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8 at h
  unfold UX
  rcases h with h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

def LUQ : List (ℕ × ℕ × ℕ) := [(8, 50, 66), (8, 52, 72), (14, 56, 78), (20, 62, 42), (22, 52, 66), (26, 56, 42), (28, 56, 72), (28, 58, 78), (34, 76, 54), (38, 56, 54), (38, 68, 18), (40, 58, 42), (40, 68, 24), (40, 70, 54), (40, 82, 18), (44, 50, 54), (44, 74, 30), (44, 88, 24), (46, 52, 42), (46, 88, 30), (50, 8, 66), (50, 44, 54), (52, 8, 72), (52, 22, 66), (52, 46, 42), (56, 14, 78), (56, 26, 42), (56, 28, 72), (56, 38, 54), (58, 28, 78), (58, 40, 42), (62, 20, 42), (68, 38, 18), (68, 40, 24), (70, 40, 54), (74, 44, 30), (76, 34, 54), (82, 40, 18), (88, 44, 24), (88, 46, 30)]

def RQ (n k : ℕ) (q : ℕ × ℕ × ℕ) (m : ℕ) : Prop := 96 * k = q.1 * n ∧ 96 * m = q.2.1 * n ∧ ∃ l, 96 * l = q.2.2 * n

def SpQ (n k m : ℕ) : Prop := ∃ q ∈ LUQ, RQ n k q m

def UE_mul {j N x y : ℕ} (hj : 0 < j) (hN8 : N % 8 = 0) (hjN8 : (j * N) % 8 = 0) :
    UE (j * N) (j * x) (j * y) ↔ UE N x y := by
  have a1 : N % 2 = 0 := by omega
  have a2 : (j * N) % 2 = 0 := by omega
  unfold UE UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8
  simp only [hN8, hjN8, a1, a2, true_and, true_or, and_true, Nat.mul_left_comm _ j, ← Nat.mul_add,
    Nat.mul_lt_mul_left hj, Nat.mul_right_inj hj.ne', ne_eq]

def UE_tr {n k m x y : ℕ} (hn : 0 < n) (h8 : n % 8 = 0) (e1 : 96 * k = x * n) (e2 : 96 * m = y * n) :
    UE n k m ↔ UE 96 x y := by
  rw [← UE_mul (j := 96) (by norm_num) h8 (by omega), e1, e2, Nat.mul_comm 96 n, Nat.mul_comm x n, Nat.mul_comm y n,
    UE_mul hn (by norm_num) (by omega)]

def h1_tr {n k l x y : ℕ} (hn : 0 < n) (e1 : 96 * k = x * n) (e2 : 96 * l = y * n) : h1 n k l ↔ h1 96 x y := by
  rw [← h1_scale hn 96 k l (by norm_num), e1, e2, Nat.mul_comm 96 n, Nat.mul_comm x n, Nat.mul_comm y n,
    h1_scale (by norm_num : 0 < 96) n x y hn]
def h2_tr {n k l x y : ℕ} (hn : 0 < n) (e1 : 96 * k = x * n) (e2 : 96 * l = y * n) : h2 n k l ↔ h2 96 x y := by
  rw [← h2_scale hn 96 k l (by norm_num), e1, e2, Nat.mul_comm 96 n, Nat.mul_comm x n, Nat.mul_comm y n,
    h2_scale (by norm_num : 0 < 96) n x y hn]
def h3_tr {n k l x y : ℕ} (hn : 0 < n) (e1 : 96 * k = x * n) (e2 : 96 * l = y * n) : h3 n k l ↔ h3 96 x y := by
  rw [← h3_scale hn 96 k l (by norm_num), e1, e2, Nat.mul_comm 96 n, Nat.mul_comm x n, Nat.mul_comm y n,
    h3_scale (by norm_num : 0 < 96) n x y hn]

def n8_tab : ∀ c < 32, ∀ r < 32, c % 8 ≠ 0 → (c * r) % 32 = 0 → r % 8 = 0 := by decide

def n8_of {n a x : ℕ} (e : 96 * a = x * n) (hx : x % 8 ≠ 0) : n % 8 = 0 := by
  have k : ((x % 32) * (n % 32)) % 32 = 0 := by
    rw [← Nat.mul_mod, ← e]
    omega
  have := n8_tab (x % 32) (Nat.mod_lt _ (by norm_num)) (n % 32) (Nat.mod_lt _ (by norm_num)) (by omega) k
  omega

def SL_odd : ∀ t ∈ SL, t.1 % 8 ≠ 0 ∨ t.2.1 % 8 ≠ 0 ∨ t.2.2 % 8 ≠ 0 := by decide

def n8_SL {n a b c : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ SL) (e1 : 96 * a = t.1 * n) (e2 : 96 * b = t.2.1 * n)
    (e3 : 96 * c = t.2.2 * n) : n % 8 = 0 := by
  rcases SL_odd t ht with h | h | h
  · exact n8_of e1 h
  · exact n8_of e2 h
  · exact n8_of e3 h

def UE_up {n k m : ℕ} (h : UE n k m) : UE (96 * n) (96 * k) (96 * m) := by
  have a1 : (96 * n) % 8 = 0 := by omega
  have a2 : (96 * n) % 2 = 0 := by omega
  unfold UE UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8 at *
  simp only [a1, a2, true_and, true_or, and_true, Nat.mul_left_comm _ 96, ← Nat.mul_add,
    Nat.mul_lt_mul_left (show 0 < 96 by norm_num), Nat.mul_right_inj (show 96 ≠ 0 by norm_num), ne_eq]
  rcases h with h|h|h|h|h|h|h|h|h
  · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

def SL_U1 : ∀ t ∈ SL, h1 96 t.1 t.2.1 → h2 96 t.1 t.2.2 → UE 96 t.1 t.2.2 ∨ (t.1, t.2.2, t.2.1) ∈ LUQ := by
  decide
def SL_U2 : ∀ t ∈ SL, h3 96 t.2.2 t.2.1 → h2 96 t.2.2 t.1 → UE 96 t.2.2 t.1 ∨ (t.2.2, t.1, t.2.1) ∈ LUQ := by
  decide
def LUQ_back : ∀ q ∈ LUQ, ((h1 96 q.1 q.2.2 ∧ h2 96 q.1 q.2.1 ∧ (q.1, q.2.2, q.2.1) ∈ SL) ∨
    (h3 96 q.1 q.2.2 ∧ h2 96 q.1 q.2.1 ∧ (q.2.1, q.2.2, q.1) ∈ SL)) ∧ q.2.2 < 96 ∧ ¬ UE 96 q.1 q.2.1 := by
  decide

def SpU1 {n k l m : ℕ} (hn : 0 < n) (H1 : h1 n k l) (H2 : h2 n k m)
    (hS : Sp n k l m) : UE n k m ∨ SpQ n k m := by
  obtain ⟨t, ht, e1, e2, e3⟩ := hS
  have h8 := n8_SL ht e1 e2 e3
  rcases SL_U1 t ht ((h1_tr hn e1 e2).1 H1) ((h2_tr hn e1 e3).1 H2) with hU | hq
  · exact Or.inl ((UE_tr hn h8 e1 e3).2 hU)
  · exact Or.inr ⟨_, hq, e1, e3, l, e2⟩

def SpU2 {n k p m : ℕ} (hn : 0 < n) (H3 : h3 n k p) (H2 : h2 n k m)
    (hS : Sp n m p k) : UE n k m ∨ SpQ n k m := by
  obtain ⟨t, ht, e1, e2, e3⟩ := hS
  have h8 := n8_SL ht e1 e2 e3
  rcases SL_U2 t ht ((h3_tr hn e3 e2).1 H3) ((h2_tr hn e3 e1).1 H2) with hU | hq
  · exact Or.inl ((UE_tr hn h8 e3 e1).2 hU)
  · exact Or.inr ⟨_, hq, e3, e1, p, e2⟩

def SpQ_bwd {n k m : ℕ} (hn : 0 < n) (h : SpQ n k m) :
    h2 n k m ∧ ((∃ l, l < n ∧ h1 n k l ∧ Sp n k l m) ∨ (∃ p, p < n ∧ h3 n k p ∧ Sp n m p k)) := by
  obtain ⟨q, hq, e1, e2, l, e3⟩ := h
  obtain ⟨hb, hz, -⟩ := LUQ_back q hq
  have hl : l < n := by
    have : q.2.2 * n < 96 * n := Nat.mul_lt_mul_of_pos_right hz hn
    lia
  rcases hb with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · exact ⟨(h2_tr hn e1 e2).2 a2, Or.inl ⟨l, hl, (h1_tr hn e1 e3).2 a1, _, a3, e1, e3, e2⟩⟩
  · exact ⟨(h2_tr hn e1 e2).2 a2, Or.inr ⟨l, hl, (h3_tr hn e1 e3).2 a1, _, a3, e2, e3, e1⟩⟩

def SpQ_nUE {n k m : ℕ} (hn : 0 < n) (h : SpQ n k m) : ¬ UE n k m := by
  obtain ⟨q, hq, e1, e2, l, e3⟩ := h
  intro hU
  have h := UE_up hU
  rw [e1, e2, Nat.mul_comm 96 n, Nat.mul_comm q.1 n, Nat.mul_comm q.2.1 n, UE_mul hn (by norm_num) (by omega)] at h
  exact (LUQ_back q hq).2.2 h

open Classical in
def U2_eq {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    U2 n k = (Finset.range n).filter (fun m => UE n k m ∨ SpQ n k m) := by
  ext m
  simp only [U2, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hm, H2⟩, ⟨l, ⟨hl, H1⟩, hD⟩ | ⟨p, ⟨hp, H3⟩, hD⟩⟩
    · rw [DD_iff_fs hn k l m hk hl hm (Or.inl ⟨H1, H2⟩)] at hD
      rcases hD with hF | hS
      · exact ⟨hm, Or.inl (UE_of_UX hk hm (UA1 hk hm hl H2 H1 hF))⟩
      · exact ⟨hm, SpU1 hn H1 H2 hS⟩
    · rw [DD_iff_fs hn m p k hm hp hk (Or.inr (Or.inr ⟨H2, H3⟩))] at hD
      rcases hD with hF | hS
      · exact ⟨hm, Or.inl (UE_of_UX hk hm (UA2 hk hm hp H2 H3 hF))⟩
      · exact ⟨hm, SpU2 hn H3 H2 hS⟩
  · rintro ⟨hm, hU | hS⟩
    · obtain ⟨H2, ⟨l, hl, H1, hF⟩ | ⟨p, hp, H3, hF⟩⟩ := UA3 hk hm (UX_of_UE hU)
      · exact ⟨⟨hm, H2⟩, Or.inl ⟨l, ⟨hl, H1⟩, (DD_iff_fs hn k l m hk hl hm (Or.inl ⟨H1, H2⟩)).2 (Or.inl hF)⟩⟩
      · exact ⟨⟨hm, H2⟩, Or.inr ⟨p, ⟨hp, H3⟩, (DD_iff_fs hn m p k hm hp hk (Or.inr (Or.inr ⟨H2, H3⟩))).2 (Or.inl hF)⟩⟩
    · obtain ⟨H2, ⟨l, hl, H1, hS'⟩ | ⟨p, hp, H3, hS'⟩⟩ := SpQ_bwd hn hS
      · exact ⟨⟨hm, H2⟩, Or.inl ⟨l, ⟨hl, H1⟩, (DD_iff_fs hn k l m hk hl hm (Or.inl ⟨H1, H2⟩)).2 (Or.inr hS')⟩⟩
      · exact ⟨⟨hm, H2⟩, Or.inr ⟨p, ⟨hp, H3⟩, (DD_iff_fs hn m p k hm hp hk (Or.inr (Or.inr ⟨H2, H3⟩))).2 (Or.inr hS')⟩⟩

def card_orU {n : ℕ} {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {i3 : DecidablePred (fun m => P m ∨ Q m)} (h : ∀ m, P m → ¬ Q m) :
    (@Finset.filter _ (fun m => P m ∨ Q m) i3 (Finset.range n)).card =
      ((Finset.range n).filter P).card + ((Finset.range n).filter Q).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun m h1 h2 => h m (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2))]
  congr 1
  ext m
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

def card_orU' {n a b : ℕ} {P Q : ℕ → Prop} [i1 : DecidablePred P] [i2 : DecidablePred Q]
    {i3 : DecidablePred (fun m => P m ∨ Q m)} (h : ∀ m, P m → ¬ Q m)
    (ha : (@Finset.filter _ P i1 (Finset.range n)).card = a) (hb : (@Finset.filter _ Q i2 (Finset.range n)).card = b) :
    (@Finset.filter _ (fun m => P m ∨ Q m) i3 (Finset.range n)).card = a + b := by
  rw [← ha, ← hb, ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 (fun m h1 h2 => h m (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2))]
  congr 1
  ext m
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

def card_ptU {n a : ℕ} {P : ℕ → Prop} {iP : DecidablePred P} {C : Prop} [Decidable C]
    (h : ∀ m, m < n → (P m ↔ m = a ∧ C)) : ((Finset.range n).filter P).card = if C ∧ a < n then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hp⟩; exact ((h m hm).1 hp).1
    · intro hma; rw [hma]; exact ⟨hc.2, (h a hc.2).2 ⟨rfl, hc.1⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hp
    rw [Finset.mem_range] at hm
    obtain ⟨rfl, hC⟩ := (h m hm).1 hp
    exact hc ⟨hC, hm⟩

def ue (n k : ℕ) : ℕ :=
  (if (2 * n < 8 * k ∧ 8 * k < 6 * n ∧ 2 * k ≠ n ∧ 8 * k ≠ 3 * n ∧ 8 * k ≠ 5 * n ∧ (n % 2 = 0 ∨ 8 * k < 3 * n ∨ 5 * n < 8 * k)) ∧ n - k < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 2 * n ∧ 8 * k ≠ 3 * n ∧ 16 * k ≠ 5 * n) ∧ k + 3 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k ≠ 5 * n ∧ 8 * k ≠ 6 * n ∧ 16 * k ≠ 11 * n) ∧ k - 3 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 2 * n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 3 * n) ∧ k + 2 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 6 * n ∧ 8 * k ≠ 5 * n) ∧ k - 2 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n ∧ 16 * k ≠ 7 * n) ∧ k + n / 8 < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n ∧ 16 * k ≠ 9 * n) ∧ k - n / 8 < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n) ∧ 5 * (n / 8) < n then 1 else 0) +
  ((if (n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n) ∧ 3 * (n / 8) < n then 1 else 0)))))))))

def ue_card {n k : ℕ} (hk : k < n) : ((Finset.range n).filter (fun m => UE n k m)).card = ue n k :=
  (card_orU' (fun m a b => by unfold UF0 UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF0 n k) (C := 2 * n < 8 * k ∧ 8 * k < 6 * n ∧ 2 * k ≠ n ∧ 8 * k ≠ 3 * n ∧ 8 * k ≠ 5 * n ∧ (n % 2 = 0 ∨ 8 * k < 3 * n ∨ 5 * n < 8 * k)) (a := n - k) (fun m _ => by unfold UF0; omega))
    (card_orU' (fun m a b => by unfold UF1 UF2 UF3 UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF1 n k) (C := n % 8 = 0 ∧ n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 2 * n ∧ 8 * k ≠ 3 * n ∧ 16 * k ≠ 5 * n) (a := k + 3 * (n / 8)) (fun m _ => by unfold UF1; omega))
    (card_orU' (fun m a b => by unfold UF2 UF3 UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF2 n k) (C := n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 7 * n ∧ 8 * k ≠ 5 * n ∧ 8 * k ≠ 6 * n ∧ 16 * k ≠ 11 * n) (a := k - 3 * (n / 8)) (fun m _ => by unfold UF2; omega))
    (card_orU' (fun m a b => by unfold UF3 UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF3 n k) (C := n % 8 = 0 ∧ 2 * n < 8 * k ∧ 8 * k < 4 * n ∧ 8 * k ≠ 3 * n) (a := k + 2 * (n / 8)) (fun m _ => by unfold UF3; omega))
    (card_orU' (fun m a b => by unfold UF4 UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF4 n k) (C := n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 6 * n ∧ 8 * k ≠ 5 * n) (a := k - 2 * (n / 8)) (fun m _ => by unfold UF4; omega))
    (card_orU' (fun m a b => by unfold UF5 UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF5 n k) (C := n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n ∧ 16 * k ≠ 7 * n) (a := k + n / 8) (fun m _ => by unfold UF5; omega))
    (card_orU' (fun m a b => by unfold UF6 UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF6 n k) (C := n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n ∧ 16 * k ≠ 9 * n) (a := k - n / 8) (fun m _ => by unfold UF6; omega))
    (card_orU' (fun m a b => by unfold UF7 UF8 at *; first | lia | omega) (card_ptU (P := UF7 n k) (C := n % 8 = 0 ∧ 3 * n < 8 * k ∧ 8 * k < 4 * n) (a := 5 * (n / 8)) (fun m _ => by unfold UF7; omega))
    (card_ptU (P := UF8 n k) (C := n % 8 = 0 ∧ 4 * n < 8 * k ∧ 8 * k < 5 * n) (a := 3 * (n / 8)) (fun m _ => by unfold UF8; omega))))))))))

open Classical in
def card_RQ {n k : ℕ} (hn : 0 < n) (q : ℕ × ℕ × ℕ) (hq : q.2.1 < 96) :
    ((Finset.range n).filter (RQ n k q)).card =
      if 96 * k = q.1 * n ∧ q.2.1 * n % 96 = 0 ∧ q.2.2 * n % 96 = 0 then 1 else 0 := by
  obtain ⟨x, y, z⟩ := q
  dsimp only at hq ⊢
  have hlt : y * n / 96 < n := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    exact Nat.mul_lt_mul_of_pos_right hq hn |>.trans_eq (by ring)
  rw [card_ptU (a := y * n / 96) (C := 96 * k = x * n ∧ y * n % 96 = 0 ∧ z * n % 96 = 0)]
  · simp only [hlt, and_true]
  · intro m _
    unfold RQ
    dsimp only
    constructor
    · rintro ⟨a, b, l, c⟩; refine ⟨by omega, a, by omega, by omega⟩
    · rintro ⟨rfl, a, b, c⟩; exact ⟨a, by omega, z * n / 96, by omega⟩

open Classical in
def card_exL {n k : ℕ} (hn : 0 < n) (L : List (ℕ × ℕ × ℕ))
    (hP : L.Pairwise (fun q q' => (q.1, q.2.1) ≠ (q'.1, q'.2.1))) :
    ((Finset.range n).filter (fun m => ∃ q ∈ L, RQ n k q m)).card =
      (L.map (fun q => ((Finset.range n).filter (RQ n k q)).card)).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.pairwise_cons] at hP
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    rw [card_or n _ _ ?_, ih hP.2]
    rintro m ⟨a1, a2, _⟩ ⟨q', hq', b1, b2, _⟩
    apply hP.1 q' hq'
    have e1 : q.1 = q'.1 := Nat.eq_of_mul_eq_mul_right hn (a1.symm.trans b1)
    have e2 : q.2.1 = q'.2.1 := Nat.eq_of_mul_eq_mul_right hn (a2.symm.trans b2)
    rw [e1, e2]

def usp (n k : ℕ) : ℕ :=
  if 96 * k % n = 0 then
    (LUQ.map (fun q => if 96 * k = q.1 * n ∧ q.2.1 * n % 96 = 0 ∧ q.2.2 * n % 96 = 0 then 1 else 0)).sum
  else 0

def uf (n k : ℕ) : ℕ := ue n k + usp n k

open Classical in
def usp_card {n k : ℕ} (hn : 0 < n) : ((Finset.range n).filter (fun m => SpQ n k m)).card = usp n k := by
  have hb : ∀ q ∈ LUQ, q.2.1 < 96 := by decide
  have e := card_exL (k := k) hn LUQ (by decide)
  rw [List.map_congr_left (fun q hq => card_RQ (k := k) hn q (hb q hq))] at e
  unfold SpQ
  refine (Eq.trans (by congr 1; ext m; simp only [Finset.mem_filter]) e).trans ?_
  rw [usp]
  split_ifs with h
  · rfl
  · apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨q, _, rfl⟩ := hx
    rw [if_neg]
    rintro ⟨e, _, _⟩
    apply h
    rw [e]; exact Nat.mul_mod_left _ _

open Classical in
def U2_card {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) : (U2 n k).card = uf n k := by
  rw [U2_eq hn hk]
  exact card_orU' (fun m hU hS => SpQ_nUE hn hS hU) (ue_card hk) (usp_card hn)

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def wt (n k : ℕ) : ℕ := if 8 * k = 5 * n then 0 else if 2 * k = n then 2 else 4
def ub (n k : ℕ) : ℕ := if 8 * k ≠ 3 * n ∧ 8 * k ≠ 4 * n ∧ 8 * k ≠ 5 * n then 1 else 0

def edge_sum {n : ℕ} (hn : 0 < n) :
    edgeCount n = ∑ k ∈ Finset.range n, (wt n k * ((PP n k).card + 1) + wt n k * ub n k) := by
  classical
  have hP : ∀ (j : Fin 4) (k : Fin n), ((fun r : Fin 4 × Fin n => PP n r.2.val) (j, k) : Set ℝ) = PT j k := by
    intro j k; rw [PT_rot hn j k]; exact PP_PT hn k
  rw [edgeCount_eq (hpart_thm hn) (hover_thm hn) (fun r : Fin 4 × Fin n => PP n r.2.val) hP, Finset.card_filter, ← Finset.sum_add_distrib,
    Fintype.sum_prod_type_right, ← Fin.sum_univ_eq_sum_range (fun k => wt n k * ((PP n k).card + 1) + wt n k * ub n k)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Fin.sum_univ_four, kept, Unb_iff hn, wt, ub]
  have : ((0 : Fin 4) : ℕ) = 0 := rfl
  have : ((1 : Fin 4) : ℕ) = 1 := rfl
  have : ((2 : Fin 4) : ℕ) = 2 := rfl
  have : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [*]
  generalize (PP n ↑k).card = c
  by_cases a : 8 * (k : ℕ) = 5 * n <;> by_cases b : 2 * (k : ℕ) = n <;>
    by_cases u : (8 * (k : ℕ) ≠ 3 * n ∧ 8 * (k : ℕ) ≠ 4 * n ∧ 8 * (k : ℕ) ≠ 5 * n) <;> simp [a, b, u] <;> lia

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

/-! kernel-friendly copies (Bool conditions) -/
def bn (b : Bool) : ℕ := cond b 1 0
def mnF (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def cIF (n A B : ℕ) : ℕ := mnF n ((B + 7) / 8) - (A / 8 + 1)

def c1a (n k : ℕ) : ℕ := cIF n (5 * n) (8 * k + 6 * n) + mnF n ((8 * k + 7 - 2 * n) / 8)
def c1m (n k : ℕ) : ℕ :=
  cond (Nat.beq (8 * k) (4 * n)) (cIF n (3 * n) (5 * n)) (cond (Nat.beq (8 * k) (5 * n)) (cIF n (4 * n) (5 * n))
     (cIF n (8 * k - 2 * n) (5 * n) - bn (Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && Nat.beq (n % 8) 0)
       - bn (Nat.blt (5 * n) (8 * k) && Nat.blt (8 * k) (6 * n) && Nat.beq (n % 2) 0)))
def c1t (n k : ℕ) : ℕ := cond (Nat.beq (8 * k) (7 * n)) 0 (cIF n (5 * n) (8 * k - 2 * n))
def c1r (n k : ℕ) : ℕ := cond (Nat.beq (8 * k) (3 * n)) 0 (cond (Nat.blt (8 * k) (7 * n)) (c1m n k) (c1t n k))
def c1F (n k : ℕ) : ℕ := cond (Nat.blt (8 * k) (3 * n)) (c1a n k) (c1r n k)

def c2l (n k : ℕ) : ℕ :=
  cond (Nat.beq (8 * k) (3 * n)) (cIF n (4 * n) (5 * n))
     (cIF n (4 * n) (8 * k + 4 * n) - bn (Nat.blt n (8 * k) && Nat.blt (8 * k) (3 * n) && Nat.beq (n % 8) 0))
def c2h (n k : ℕ) : ℕ :=
  cond (Nat.beq (8 * k) (5 * n)) (cIF n (3 * n) (4 * n))
    (cIF n (8 * k - 4 * n) (4 * n) - bn (Nat.blt (5 * n) (8 * k) && Nat.blt (8 * k) (7 * n) && Nat.beq (n % 8) 0))
def c2F (n k : ℕ) : ℕ :=
  cond (Nat.beq k 0 || Nat.beq (8 * k) (4 * n)) 0 (cond (Nat.blt (8 * k) (4 * n)) (c2l n k) (c2h n k))

def ngF (n k : ℕ) : ℕ := cond (Nat.beq k 0) 0 (n - k)

def xeA (n k : ℕ) : ℕ :=
  cond (Nat.beq (2 * k) n) (cIF n (3 * n) (5 * n)) 0 +
  bn ((Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && !Nat.beq (2 * k) n && Nat.beq (n % 2) 0) && Nat.blt (n / 2) n && Nat.blt (n / 2) n) +
  cond (Nat.beq k 0) (cIF n (5 * n) (6 * n)) 0

def xeB (n k : ℕ) : ℕ :=
  bn ((Nat.beq (n % 8) 0 && Nat.beq ((8 * k + 11 * n) % 16) 0 && Nat.blt 0 k && Nat.blt (8 * k) (3 * n) && !Nat.beq (8 * k) n) && Nat.blt ((8 * k + 11 * n) / 16) n && Nat.blt ((8 * k + 5 * n) / 16) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.beq ((8 * k + 3 * n) % 16) 0 && Nat.blt (5 * n) (8 * k) && !Nat.beq (8 * k) (7 * n)) && Nat.blt ((8 * k + 3 * n) / 16) n && Nat.blt ((8 * k - 3 * n) / 16) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.beq ((8 * k + 3 * n) % 16) 0 && Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && !Nat.beq (2 * k) n) && Nat.blt ((8 * k + 3 * n) / 16) n && Nat.blt ((8 * k + 5 * n) / 16) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && !Nat.beq (2 * k) n) && Nat.blt ((8 * k - n) / 8) n && Nat.blt ((8 * k + n) / 8) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (2 * n) (8 * k) && Nat.blt (8 * k) (3 * n)) && Nat.blt ((8 * k + 3 * n) / 8) n && Nat.blt ((8 * k + n) / 8) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (5 * n) (8 * k) && Nat.blt (8 * k) (6 * n)) && Nat.blt ((8 * k - n) / 8) n && Nat.blt ((8 * k - 3 * n) / 8) n)

def xeF (n k : ℕ) : ℕ := xeA n k + cond (Nat.beq (n % 8) 0) (xeB n k) 0

def xspF (n k : ℕ) : ℕ := cond (Nat.beq (96 * k % n) 0) (xsp n k) 0

def wtF (n k : ℕ) : ℕ := cond (Nat.beq (8 * k) (5 * n)) 0 (cond (Nat.beq (2 * k) n) 2 4)
def ubF (n k : ℕ) : ℕ := bn (!Nat.beq (8 * k) (3 * n) && !Nat.beq (8 * k) (4 * n) && !Nat.beq (8 * k) (5 * n))

def cond_eq_ite (p : Prop) [Decidable p] (a b : ℕ) : cond (decide p) a b = if p then a else b := by
  by_cases h : p <;> simp [h]

def bn_eq (p : Prop) [Decidable p] : bn (decide p) = b2n p := by
  unfold bn b2n; by_cases h : p <;> simp [h]

def ble_d (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
def mnF_eq (a b : ℕ) : mnF a b = min a b := by
  unfold mnF; rw [ble_d, cond_eq_ite, Nat.min_def]

def cIF_eq (n A B : ℕ) : cIF n A B = cI n A B := by unfold cIF cI; rw [mnF_eq]

def blt_d (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]
def beq_d (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

def c1F_eq (n k : ℕ) : c1F n k = c1f n k := by
  simp only [c1F, c1a, c1r, c1m, c1t, c1f, blt_d, beq_d, ← Bool.decide_and, cond_eq_ite, bn_eq, mnF_eq, cIF_eq, and_assoc]

def c2F_eq (n k : ℕ) : c2F n k = c2f n k := by
  simp only [c2F, c2l, c2h, c2f, blt_d, beq_d, ← Bool.decide_and, ← Bool.decide_or, cond_eq_ite, bn_eq, cIF_eq, and_assoc]

def ngF_eq (n k : ℕ) : ngF n k = ng n k := by
  simp only [ngF, ng, beq_d, cond_eq_ite]

def xeF_eq (n k : ℕ) : xeF n k = xe n k := by
  by_cases h8 : n % 8 = 0 <;>
  simp only [xeF, xeA, xeB, xe, h8, blt_d, beq_d, ← Bool.decide_and, ← decide_not, cond_eq_ite, bn_eq, cIF_eq, and_assoc, b2n, ne_eq, true_and, false_and, if_true, if_false, Nat.add_zero, Nat.add_assoc]

def xspF_eq {n : ℕ} (hn : 0 < n) (k : ℕ) : xspF n k = xsp n k := by
  unfold xspF
  rw [beq_d, cond_eq_ite]
  split_ifs with h
  · rfl
  · unfold xsp
    symm
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro t _ ht
    simp only [xcond, Bool.and_eq_true, beq_iff_eq] at ht
    exact h (by rw [ht.1.1]; exact Nat.mul_mod_left _ _)

def wtF_eq (n k : ℕ) : wtF n k = wt n k := by
  simp only [wtF, wt, beq_d, cond_eq_ite]
def ubF_eq (n k : ℕ) : ubF n k = ub n k := by
  simp only [ubF, ub, beq_d, ← Bool.decide_and, ← decide_not, bn_eq, b2n, ne_eq, and_assoc]

end OMA.Aux338423
namespace OMA.Aux338423
open OMA.S_oeis_a338423

def ueA (n k : ℕ) : ℕ :=
  bn ((Nat.blt (2 * n) (8 * k) && Nat.blt (8 * k) (6 * n) && !Nat.beq (2 * k) n && !Nat.beq (8 * k) (3 * n) && !Nat.beq (8 * k) (5 * n) && (Nat.beq (n % 2) 0 || Nat.blt (8 * k) (3 * n) || Nat.blt (5 * n) (8 * k))) && Nat.blt (n - k) n)

def ueB (n k : ℕ) : ℕ :=
  bn ((Nat.beq (n % 8) 0 && Nat.blt n (8 * k) && Nat.blt (8 * k) (4 * n) && !Nat.beq (8 * k) (2 * n) && !Nat.beq (8 * k) (3 * n) && !Nat.beq (16 * k) (5 * n)) && Nat.blt (k + 3 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (7 * n) && !Nat.beq (8 * k) (5 * n) && !Nat.beq (8 * k) (6 * n) && !Nat.beq (16 * k) (11 * n)) && Nat.blt (k - 3 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (2 * n) (8 * k) && Nat.blt (8 * k) (4 * n) && !Nat.beq (8 * k) (3 * n)) && Nat.blt (k + 2 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (6 * n) && !Nat.beq (8 * k) (5 * n)) && Nat.blt (k - 2 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (4 * n) && !Nat.beq (16 * k) (7 * n)) && Nat.blt (k + n / 8) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (5 * n) && !Nat.beq (16 * k) (9 * n)) && Nat.blt (k - n / 8) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (3 * n) (8 * k) && Nat.blt (8 * k) (4 * n)) && Nat.blt (5 * (n / 8)) n) +
  bn ((Nat.beq (n % 8) 0 && Nat.blt (4 * n) (8 * k) && Nat.blt (8 * k) (5 * n)) && Nat.blt (3 * (n / 8)) n)

def ueF (n k : ℕ) : ℕ := ueA n k + cond (Nat.beq (n % 8) 0) (ueB n k) 0

def uspF (n k : ℕ) : ℕ := cond (Nat.beq (96 * k % n) 0) (usp n k) 0

def ueF_eq (n k : ℕ) : ueF n k = ue n k := by
  by_cases h8 : n % 8 = 0 <;>
  simp only [ueF, ueA, ueB, ue, h8, blt_d, beq_d, ← Bool.decide_and, ← Bool.decide_or, ← decide_not, bn_eq, b2n, ne_eq, and_assoc, or_assoc, cond_eq_ite, true_and, false_and, if_true, if_false, Nat.add_zero, Nat.add_assoc]

def uspF_eq (n k : ℕ) : uspF n k = usp n k := by
  unfold uspF usp
  rw [beq_d, cond_eq_ite]
  split_ifs <;> rfl

def termF (n k : ℕ) : ℕ :=
  wtF n k * (c1F n k + c2F n k + c1F n (ngF n k) - xeF n k - xspF n k - ueF n k - uspF n k + 1) + wtF n k * ubF n k

def sumB (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sumB f k (acc + f k)

def sumB_eq (f : ℕ → ℕ) (n acc : ℕ) : sumB f n acc = acc + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing acc with
  | zero => simp [sumB]
  | succ n ih => rw [sumB, ih, Finset.sum_range_succ]; lia

def edge_T {n : ℕ} (hn : 0 < n) : edgeCount n = sumB (termF n) n 0 := by
  rw [edge_sum hn, sumB_eq, Nat.zero_add]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk : k < n := Finset.mem_range.1 hk
  have e := PP_card hn k hk
  rw [c1_card hn hk, c2_card hn hk, c3_card hn hk, X13_card hn hk, U2_card hn hk] at e
  unfold termF xf uf at *
  rw [c1F_eq, c1F_eq, c2F_eq, ngF_eq, xeF_eq, xspF_eq hn, ueF_eq, uspF_eq, wtF_eq, ubF_eq]
  congr 2
  lia

end OMA.Aux338423

namespace OMA.Aux338423
open OMA.S_oeis_a338423

def chkN (n : ℕ) : Bool := decide ((conjecturedEdgeFormula n).2 * ((sumB (termF n) n 0 : ℕ) : ℤ) = (conjecturedEdgeFormula n).1)

lemma stepB (f : ℕ → Bool) (m : ℕ) (h1 : allB 5 (fun i => f (5 * m + i)) = true) (h2 : allB (5 * m) f = true) :
    allB (5 * m + 5) f = true := by
  simp only [allB, Bool.and_eq_true, Nat.add_zero] at h1 ⊢
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h2⟩

def blk0 : allB 5 (fun i => chkN (5 * 0 + i + 3)) = true := by decide +kernel
def blk1 : allB 5 (fun i => chkN (5 * 1 + i + 3)) = true := by decide +kernel
def blk2 : allB 5 (fun i => chkN (5 * 2 + i + 3)) = true := by decide +kernel
def blk3 : allB 5 (fun i => chkN (5 * 3 + i + 3)) = true := by decide +kernel
def blk4 : allB 5 (fun i => chkN (5 * 4 + i + 3)) = true := by decide +kernel
def blk5 : allB 5 (fun i => chkN (5 * 5 + i + 3)) = true := by decide +kernel
def blk6 : allB 5 (fun i => chkN (5 * 6 + i + 3)) = true := by decide +kernel
def blk7 : allB 5 (fun i => chkN (5 * 7 + i + 3)) = true := by decide +kernel
def blk8 : allB 5 (fun i => chkN (5 * 8 + i + 3)) = true := by decide +kernel
def blk9 : allB 5 (fun i => chkN (5 * 9 + i + 3)) = true := by decide +kernel
def blk10 : allB 5 (fun i => chkN (5 * 10 + i + 3)) = true := by decide +kernel
def blk11 : allB 5 (fun i => chkN (5 * 11 + i + 3)) = true := by decide +kernel
def blk12 : allB 5 (fun i => chkN (5 * 12 + i + 3)) = true := by decide +kernel
def blk13 : allB 5 (fun i => chkN (5 * 13 + i + 3)) = true := by decide +kernel
def blk14 : allB 5 (fun i => chkN (5 * 14 + i + 3)) = true := by decide +kernel
def blk15 : allB 5 (fun i => chkN (5 * 15 + i + 3)) = true := by decide +kernel
def blk16 : allB 5 (fun i => chkN (5 * 16 + i + 3)) = true := by decide +kernel
def blk17 : allB 5 (fun i => chkN (5 * 17 + i + 3)) = true := by decide +kernel
def blk18 : allB 5 (fun i => chkN (5 * 18 + i + 3)) = true := by decide +kernel
def blk19 : allB 5 (fun i => chkN (5 * 19 + i + 3)) = true := by decide +kernel
def blk20 : allB 5 (fun i => chkN (5 * 20 + i + 3)) = true := by decide +kernel
def blk21 : allB 5 (fun i => chkN (5 * 21 + i + 3)) = true := by decide +kernel
def blk22 : allB 5 (fun i => chkN (5 * 22 + i + 3)) = true := by decide +kernel
def blk23 : allB 5 (fun i => chkN (5 * 23 + i + 3)) = true := by decide +kernel
def blk24 : allB 5 (fun i => chkN (5 * 24 + i + 3)) = true := by decide +kernel
def blk25 : allB 5 (fun i => chkN (5 * 25 + i + 3)) = true := by decide +kernel
def blk26 : allB 5 (fun i => chkN (5 * 26 + i + 3)) = true := by decide +kernel
def blk27 : allB 5 (fun i => chkN (5 * 27 + i + 3)) = true := by decide +kernel
def blk28 : allB 5 (fun i => chkN (5 * 28 + i + 3)) = true := by decide +kernel
def blk29 : allB 5 (fun i => chkN (5 * 29 + i + 3)) = true := by decide +kernel
def blk30 : allB 5 (fun i => chkN (5 * 30 + i + 3)) = true := by decide +kernel
def blk31 : allB 5 (fun i => chkN (5 * 31 + i + 3)) = true := by decide +kernel
def blk32 : allB 5 (fun i => chkN (5 * 32 + i + 3)) = true := by decide +kernel
def blk33 : allB 5 (fun i => chkN (5 * 33 + i + 3)) = true := by decide +kernel
def blk34 : allB 5 (fun i => chkN (5 * 34 + i + 3)) = true := by decide +kernel
def blk35 : allB 5 (fun i => chkN (5 * 35 + i + 3)) = true := by decide +kernel
def blk36 : allB 5 (fun i => chkN (5 * 36 + i + 3)) = true := by decide +kernel
def blk37 : allB 5 (fun i => chkN (5 * 37 + i + 3)) = true := by decide +kernel
def blk38 : allB 5 (fun i => chkN (5 * 38 + i + 3)) = true := by decide +kernel
def blk39 : allB 5 (fun i => chkN (5 * 39 + i + 3)) = true := by decide +kernel
def blk40 : allB 5 (fun i => chkN (5 * 40 + i + 3)) = true := by decide +kernel
def blk41 : allB 5 (fun i => chkN (5 * 41 + i + 3)) = true := by decide +kernel
def blk42 : allB 5 (fun i => chkN (5 * 42 + i + 3)) = true := by decide +kernel
def blk43 : allB 5 (fun i => chkN (5 * 43 + i + 3)) = true := by decide +kernel
def blk44 : allB 5 (fun i => chkN (5 * 44 + i + 3)) = true := by decide +kernel
def blk45 : allB 5 (fun i => chkN (5 * 45 + i + 3)) = true := by decide +kernel
def blk46 : allB 5 (fun i => chkN (5 * 46 + i + 3)) = true := by decide +kernel
def blk47 : allB 5 (fun i => chkN (5 * 47 + i + 3)) = true := by decide +kernel
def blk48 : allB 5 (fun i => chkN (5 * 48 + i + 3)) = true := by decide +kernel
def blk49 : allB 5 (fun i => chkN (5 * 49 + i + 3)) = true := by decide +kernel
def blk50 : allB 5 (fun i => chkN (5 * 50 + i + 3)) = true := by decide +kernel
def blk51 : allB 5 (fun i => chkN (5 * 51 + i + 3)) = true := by decide +kernel
def blk52 : allB 5 (fun i => chkN (5 * 52 + i + 3)) = true := by decide +kernel
def blk53 : allB 5 (fun i => chkN (5 * 53 + i + 3)) = true := by decide +kernel
def blk54 : allB 5 (fun i => chkN (5 * 54 + i + 3)) = true := by decide +kernel
def blk55 : allB 5 (fun i => chkN (5 * 55 + i + 3)) = true := by decide +kernel
def blk56 : allB 5 (fun i => chkN (5 * 56 + i + 3)) = true := by decide +kernel
def blk57 : allB 5 (fun i => chkN (5 * 57 + i + 3)) = true := by decide +kernel
def blk58 : allB 5 (fun i => chkN (5 * 58 + i + 3)) = true := by decide +kernel
def blk59 : allB 5 (fun i => chkN (5 * 59 + i + 3)) = true := by decide +kernel
def blk60 : allB 5 (fun i => chkN (5 * 60 + i + 3)) = true := by decide +kernel
def blk61 : allB 5 (fun i => chkN (5 * 61 + i + 3)) = true := by decide +kernel
def blk62 : allB 5 (fun i => chkN (5 * 62 + i + 3)) = true := by decide +kernel
def blk63 : allB 5 (fun i => chkN (5 * 63 + i + 3)) = true := by decide +kernel
def blk64 : allB 5 (fun i => chkN (5 * 64 + i + 3)) = true := by decide +kernel
def blk65 : allB 5 (fun i => chkN (5 * 65 + i + 3)) = true := by decide +kernel
def blk66 : allB 5 (fun i => chkN (5 * 66 + i + 3)) = true := by decide +kernel
def blk67 : allB 5 (fun i => chkN (5 * 67 + i + 3)) = true := by decide +kernel
def blk68 : allB 5 (fun i => chkN (5 * 68 + i + 3)) = true := by decide +kernel
def blk69 : allB 5 (fun i => chkN (5 * 69 + i + 3)) = true := by decide +kernel
def blk70 : allB 5 (fun i => chkN (5 * 70 + i + 3)) = true := by decide +kernel
def blk71 : allB 5 (fun i => chkN (5 * 71 + i + 3)) = true := by decide +kernel
def blk72 : allB 5 (fun i => chkN (5 * 72 + i + 3)) = true := by decide +kernel
def blk73 : allB 5 (fun i => chkN (5 * 73 + i + 3)) = true := by decide +kernel
def blk74 : allB 5 (fun i => chkN (5 * 74 + i + 3)) = true := by decide +kernel
def blk75 : allB 5 (fun i => chkN (5 * 75 + i + 3)) = true := by decide +kernel
def blk76 : allB 5 (fun i => chkN (5 * 76 + i + 3)) = true := by decide +kernel
def blk77 : allB 5 (fun i => chkN (5 * 77 + i + 3)) = true := by decide +kernel
def blk78 : allB 5 (fun i => chkN (5 * 78 + i + 3)) = true := by decide +kernel
def blk79 : allB 5 (fun i => chkN (5 * 79 + i + 3)) = true := by decide +kernel
def blk80 : allB 5 (fun i => chkN (5 * 80 + i + 3)) = true := by decide +kernel
def blk81 : allB 5 (fun i => chkN (5 * 81 + i + 3)) = true := by decide +kernel
def blk82 : allB 5 (fun i => chkN (5 * 82 + i + 3)) = true := by decide +kernel
def blk83 : allB 5 (fun i => chkN (5 * 83 + i + 3)) = true := by decide +kernel
def blk84 : allB 5 (fun i => chkN (5 * 84 + i + 3)) = true := by decide +kernel
def blk85 : allB 5 (fun i => chkN (5 * 85 + i + 3)) = true := by decide +kernel
def blk86 : allB 5 (fun i => chkN (5 * 86 + i + 3)) = true := by decide +kernel
def blk87 : allB 5 (fun i => chkN (5 * 87 + i + 3)) = true := by decide +kernel
def blk88 : allB 5 (fun i => chkN (5 * 88 + i + 3)) = true := by decide +kernel
def blk89 : allB 5 (fun i => chkN (5 * 89 + i + 3)) = true := by decide +kernel
def blk90 : allB 5 (fun i => chkN (5 * 90 + i + 3)) = true := by decide +kernel
def blk91 : allB 5 (fun i => chkN (5 * 91 + i + 3)) = true := by decide +kernel
def blk92 : allB 5 (fun i => chkN (5 * 92 + i + 3)) = true := by decide +kernel
def blk93 : allB 5 (fun i => chkN (5 * 93 + i + 3)) = true := by decide +kernel
def blk94 : allB 5 (fun i => chkN (5 * 94 + i + 3)) = true := by decide +kernel
def blk95 : allB 5 (fun i => chkN (5 * 95 + i + 3)) = true := by decide +kernel
def blk96 : allB 5 (fun i => chkN (5 * 96 + i + 3)) = true := by decide +kernel
def blk97 : allB 5 (fun i => chkN (5 * 97 + i + 3)) = true := by decide +kernel
def blk98 : allB 5 (fun i => chkN (5 * 98 + i + 3)) = true := by decide +kernel
def blk99 : allB 5 (fun i => chkN (5 * 99 + i + 3)) = true := by decide +kernel
def blk100 : allB 5 (fun i => chkN (5 * 100 + i + 3)) = true := by decide +kernel
def blk101 : allB 5 (fun i => chkN (5 * 101 + i + 3)) = true := by decide +kernel
def blk102 : allB 5 (fun i => chkN (5 * 102 + i + 3)) = true := by decide +kernel
def blk103 : allB 5 (fun i => chkN (5 * 103 + i + 3)) = true := by decide +kernel
def blk104 : allB 5 (fun i => chkN (5 * 104 + i + 3)) = true := by decide +kernel
def blk105 : allB 5 (fun i => chkN (5 * 105 + i + 3)) = true := by decide +kernel
def blk106 : allB 5 (fun i => chkN (5 * 106 + i + 3)) = true := by decide +kernel
def blk107 : allB 5 (fun i => chkN (5 * 107 + i + 3)) = true := by decide +kernel
def blk108 : allB 5 (fun i => chkN (5 * 108 + i + 3)) = true := by decide +kernel
def blk109 : allB 5 (fun i => chkN (5 * 109 + i + 3)) = true := by decide +kernel
def blk110 : allB 5 (fun i => chkN (5 * 110 + i + 3)) = true := by decide +kernel
def blk111 : allB 5 (fun i => chkN (5 * 111 + i + 3)) = true := by decide +kernel
def blk112 : allB 5 (fun i => chkN (5 * 112 + i + 3)) = true := by decide +kernel
def blk113 : allB 5 (fun i => chkN (5 * 113 + i + 3)) = true := by decide +kernel
def blk114 : allB 5 (fun i => chkN (5 * 114 + i + 3)) = true := by decide +kernel
def blk115 : allB 5 (fun i => chkN (5 * 115 + i + 3)) = true := by decide +kernel
def blk116 : allB 5 (fun i => chkN (5 * 116 + i + 3)) = true := by decide +kernel
def blk117 : allB 5 (fun i => chkN (5 * 117 + i + 3)) = true := by decide +kernel
def blk118 : allB 5 (fun i => chkN (5 * 118 + i + 3)) = true := by decide +kernel
def blk119 : allB 5 (fun i => chkN (5 * 119 + i + 3)) = true := by decide +kernel
def blk120 : allB 5 (fun i => chkN (5 * 120 + i + 3)) = true := by decide +kernel
def blk121 : allB 5 (fun i => chkN (5 * 121 + i + 3)) = true := by decide +kernel
def blk122 : allB 5 (fun i => chkN (5 * 122 + i + 3)) = true := by decide +kernel
def blk123 : allB 5 (fun i => chkN (5 * 123 + i + 3)) = true := by decide +kernel
def blk124 : allB 5 (fun i => chkN (5 * 124 + i + 3)) = true := by decide +kernel
def blk125 : allB 5 (fun i => chkN (5 * 125 + i + 3)) = true := by decide +kernel
def blk126 : allB 5 (fun i => chkN (5 * 126 + i + 3)) = true := by decide +kernel
def blk127 : allB 5 (fun i => chkN (5 * 127 + i + 3)) = true := by decide +kernel

def allChk : allB 640 (fun i => chkN (i + 3)) = true :=
  (stepB (fun i => chkN (i + 3)) 127 blk127 (stepB (fun i => chkN (i + 3)) 126 blk126 (stepB (fun i => chkN (i + 3)) 125 blk125 (stepB (fun i => chkN (i + 3)) 124 blk124 (stepB (fun i => chkN (i + 3)) 123 blk123 (stepB (fun i => chkN (i + 3)) 122 blk122 (stepB (fun i => chkN (i + 3)) 121 blk121 (stepB (fun i => chkN (i + 3)) 120 blk120 (stepB (fun i => chkN (i + 3)) 119 blk119 (stepB (fun i => chkN (i + 3)) 118 blk118 (stepB (fun i => chkN (i + 3)) 117 blk117 (stepB (fun i => chkN (i + 3)) 116 blk116 (stepB (fun i => chkN (i + 3)) 115 blk115 (stepB (fun i => chkN (i + 3)) 114 blk114 (stepB (fun i => chkN (i + 3)) 113 blk113 (stepB (fun i => chkN (i + 3)) 112 blk112 (stepB (fun i => chkN (i + 3)) 111 blk111 (stepB (fun i => chkN (i + 3)) 110 blk110 (stepB (fun i => chkN (i + 3)) 109 blk109 (stepB (fun i => chkN (i + 3)) 108 blk108 (stepB (fun i => chkN (i + 3)) 107 blk107 (stepB (fun i => chkN (i + 3)) 106 blk106 (stepB (fun i => chkN (i + 3)) 105 blk105 (stepB (fun i => chkN (i + 3)) 104 blk104 (stepB (fun i => chkN (i + 3)) 103 blk103 (stepB (fun i => chkN (i + 3)) 102 blk102 (stepB (fun i => chkN (i + 3)) 101 blk101 (stepB (fun i => chkN (i + 3)) 100 blk100 (stepB (fun i => chkN (i + 3)) 99 blk99 (stepB (fun i => chkN (i + 3)) 98 blk98 (stepB (fun i => chkN (i + 3)) 97 blk97 (stepB (fun i => chkN (i + 3)) 96 blk96 (stepB (fun i => chkN (i + 3)) 95 blk95 (stepB (fun i => chkN (i + 3)) 94 blk94 (stepB (fun i => chkN (i + 3)) 93 blk93 (stepB (fun i => chkN (i + 3)) 92 blk92 (stepB (fun i => chkN (i + 3)) 91 blk91 (stepB (fun i => chkN (i + 3)) 90 blk90 (stepB (fun i => chkN (i + 3)) 89 blk89 (stepB (fun i => chkN (i + 3)) 88 blk88 (stepB (fun i => chkN (i + 3)) 87 blk87 (stepB (fun i => chkN (i + 3)) 86 blk86 (stepB (fun i => chkN (i + 3)) 85 blk85 (stepB (fun i => chkN (i + 3)) 84 blk84 (stepB (fun i => chkN (i + 3)) 83 blk83 (stepB (fun i => chkN (i + 3)) 82 blk82 (stepB (fun i => chkN (i + 3)) 81 blk81 (stepB (fun i => chkN (i + 3)) 80 blk80 (stepB (fun i => chkN (i + 3)) 79 blk79 (stepB (fun i => chkN (i + 3)) 78 blk78 (stepB (fun i => chkN (i + 3)) 77 blk77 (stepB (fun i => chkN (i + 3)) 76 blk76 (stepB (fun i => chkN (i + 3)) 75 blk75 (stepB (fun i => chkN (i + 3)) 74 blk74 (stepB (fun i => chkN (i + 3)) 73 blk73 (stepB (fun i => chkN (i + 3)) 72 blk72 (stepB (fun i => chkN (i + 3)) 71 blk71 (stepB (fun i => chkN (i + 3)) 70 blk70 (stepB (fun i => chkN (i + 3)) 69 blk69 (stepB (fun i => chkN (i + 3)) 68 blk68 (stepB (fun i => chkN (i + 3)) 67 blk67 (stepB (fun i => chkN (i + 3)) 66 blk66 (stepB (fun i => chkN (i + 3)) 65 blk65 (stepB (fun i => chkN (i + 3)) 64 blk64 (stepB (fun i => chkN (i + 3)) 63 blk63 (stepB (fun i => chkN (i + 3)) 62 blk62 (stepB (fun i => chkN (i + 3)) 61 blk61 (stepB (fun i => chkN (i + 3)) 60 blk60 (stepB (fun i => chkN (i + 3)) 59 blk59 (stepB (fun i => chkN (i + 3)) 58 blk58 (stepB (fun i => chkN (i + 3)) 57 blk57 (stepB (fun i => chkN (i + 3)) 56 blk56 (stepB (fun i => chkN (i + 3)) 55 blk55 (stepB (fun i => chkN (i + 3)) 54 blk54 (stepB (fun i => chkN (i + 3)) 53 blk53 (stepB (fun i => chkN (i + 3)) 52 blk52 (stepB (fun i => chkN (i + 3)) 51 blk51 (stepB (fun i => chkN (i + 3)) 50 blk50 (stepB (fun i => chkN (i + 3)) 49 blk49 (stepB (fun i => chkN (i + 3)) 48 blk48 (stepB (fun i => chkN (i + 3)) 47 blk47 (stepB (fun i => chkN (i + 3)) 46 blk46 (stepB (fun i => chkN (i + 3)) 45 blk45 (stepB (fun i => chkN (i + 3)) 44 blk44 (stepB (fun i => chkN (i + 3)) 43 blk43 (stepB (fun i => chkN (i + 3)) 42 blk42 (stepB (fun i => chkN (i + 3)) 41 blk41 (stepB (fun i => chkN (i + 3)) 40 blk40 (stepB (fun i => chkN (i + 3)) 39 blk39 (stepB (fun i => chkN (i + 3)) 38 blk38 (stepB (fun i => chkN (i + 3)) 37 blk37 (stepB (fun i => chkN (i + 3)) 36 blk36 (stepB (fun i => chkN (i + 3)) 35 blk35 (stepB (fun i => chkN (i + 3)) 34 blk34 (stepB (fun i => chkN (i + 3)) 33 blk33 (stepB (fun i => chkN (i + 3)) 32 blk32 (stepB (fun i => chkN (i + 3)) 31 blk31 (stepB (fun i => chkN (i + 3)) 30 blk30 (stepB (fun i => chkN (i + 3)) 29 blk29 (stepB (fun i => chkN (i + 3)) 28 blk28 (stepB (fun i => chkN (i + 3)) 27 blk27 (stepB (fun i => chkN (i + 3)) 26 blk26 (stepB (fun i => chkN (i + 3)) 25 blk25 (stepB (fun i => chkN (i + 3)) 24 blk24 (stepB (fun i => chkN (i + 3)) 23 blk23 (stepB (fun i => chkN (i + 3)) 22 blk22 (stepB (fun i => chkN (i + 3)) 21 blk21 (stepB (fun i => chkN (i + 3)) 20 blk20 (stepB (fun i => chkN (i + 3)) 19 blk19 (stepB (fun i => chkN (i + 3)) 18 blk18 (stepB (fun i => chkN (i + 3)) 17 blk17 (stepB (fun i => chkN (i + 3)) 16 blk16 (stepB (fun i => chkN (i + 3)) 15 blk15 (stepB (fun i => chkN (i + 3)) 14 blk14 (stepB (fun i => chkN (i + 3)) 13 blk13 (stepB (fun i => chkN (i + 3)) 12 blk12 (stepB (fun i => chkN (i + 3)) 11 blk11 (stepB (fun i => chkN (i + 3)) 10 blk10 (stepB (fun i => chkN (i + 3)) 9 blk9 (stepB (fun i => chkN (i + 3)) 8 blk8 (stepB (fun i => chkN (i + 3)) 7 blk7 (stepB (fun i => chkN (i + 3)) 6 blk6 (stepB (fun i => chkN (i + 3)) 5 blk5 (stepB (fun i => chkN (i + 3)) 4 blk4 (stepB (fun i => chkN (i + 3)) 3 blk3 (stepB (fun i => chkN (i + 3)) 2 blk2 (stepB (fun i => chkN (i + 3)) 1 blk1 (stepB (fun i => chkN (i + 3)) 0 blk0 (rfl : allB (5 * 0) (fun i => chkN (i + 3)) = true)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end OMA.Aux338423

open OMA.S_oeis_a338423 OMA.Aux338423 in
theorem OMA.rootSolution_oeis_a338423 : type_of% @OMA.S_oeis_a338423.main := by
  intro n h3 h642
  have hc := allB_spec allChk (n - 3) (by lia)
  rw [show n - 3 + 3 = n by lia] at hc
  unfold chkN at hc
  have key := of_decide_eq_true hc
  rw [← edge_T (by lia)] at key
  generalize conjecturedEdgeFormula n = q at key ⊢
  obtain ⟨a, b⟩ := q
  exact key


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a338423.R1.H1.lean (author @kent234535)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.stepSolution_oeis_a338423_R1_H1).


/-!
# Proof of `OMA.R_oeis_a338423_R1.H1`

For `n ≥ 1`, a ray `(j, k)` (`j : Fin 4`, `k : Fin n`) hits another starting point iff
`2 * k = n`, `8 * k = 3 * n`, or `8 * k = 5 * n`. In those cases `trace j k` is a closed segment
between two starting points; otherwise it is a closed half-line. Two distinct traces either
coincide (opposite directions along the same bounded segment) or meet only inside `vertices n`
(a finite set). Removing `vertices n` splits each trace into finitely many open intervals
(all bounded) and, for each unbounded ray, one unbounded open half-line.
-/

namespace OMA.P_oeis_a338423_R1_H1

open OMA.S_oeis_a338423

private def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma norm_source (j : Fin 4) : ‖source j‖ = 1 := by
  fin_cases j <;> simp [source]

private lemma source_ne_zero (j : Fin 4) : source j ≠ 0 := by
  fin_cases j <;> simp [source]

private lemma source_inj : Function.Injective source := by
  intro a b h
  fin_cases a <;> fin_cases b
  all_goals (try rfl)
  all_goals norm_num [source, Complex.ext_iff] at h

private lemma norm_exp_I_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_direction {n : ℕ} (j : Fin 4) (k : Fin n) : ‖direction j k‖ = 1 := by
  simp only [direction, norm_mul, norm_source, norm_exp_I_ofReal, one_mul]

private lemma direction_ne_zero {n : ℕ} (j : Fin 4) (k : Fin n) : direction j k ≠ 0 := by
  intro h
  have := norm_direction j k
  rw [h, norm_zero] at this
  norm_num at this

private lemma dir_re_sq_add_im_sq {n : ℕ} (j : Fin 4) (k : Fin n) :
    (direction j k).re ^ 2 + (direction j k).im ^ 2 = 1 := by
  have h := congrArg (fun x : ℝ => x ^ 2) (norm_direction j k)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  linarith [sq (direction j k).re, sq (direction j k).im]

private lemma direction_inj {n : ℕ} (hn : 0 < n) (j : Fin 4) :
    Function.Injective (@direction n j) := by
  intro k₁ k₂ h
  simp only [direction] at h
  have hexp := mul_left_cancel₀ (source_ne_zero j) h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, add_zero, zero_add, Complex.add_im, Complex.intCast_im,
    Complex.mul_re, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
  have him' : 2 * Real.pi * (k₁.val : ℝ) / (n : ℝ) =
      2 * Real.pi * (k₂.val : ℝ) / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using him
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : (k₁.val : ℝ) / (n : ℝ) = (k₂.val : ℝ) / (n : ℝ) + (m : ℝ) := by
    have := congrArg (fun x : ℝ => x / (2 * Real.pi)) him'
    field_simp [h2pi.ne'] at this ⊢
    linarith
  have hk1 : (0 : ℝ) ≤ (k₁.val : ℝ) / (n : ℝ) ∧ (k₁.val : ℝ) / (n : ℝ) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast k₁.isLt
  have hk2 : (0 : ℝ) ≤ (k₂.val : ℝ) / (n : ℝ) ∧ (k₂.val : ℝ) / (n : ℝ) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast k₂.isLt
  have hm0 : m = 0 := by
    have hlt1 : (-1 : ℝ) < (m : ℝ) := by linarith
    have hlt2 : (m : ℝ) < 1 := by linarith
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast hlt1
    have hm2 : m < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  subst hm0
  simp only [Int.cast_zero, add_zero] at hdiv
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkeq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
    field_simp [hn0] at hdiv
    exact hdiv
  exact Fin.ext (by exact_mod_cast hkeq)

private lemma source_div_cases {i j : Fin 4} (hij : i ≠ j) :
    source i / source j = -1 ∨ source i / source j = Complex.I ∨
      source i / source j = -Complex.I := by
  fin_cases i <;> fin_cases j
  all_goals (try exact absurd rfl hij)
  all_goals norm_num [source, Complex.ext_iff, div_eq_mul_inv]

private lemma exists_source_ratio (j : Fin 4) {w : ℂ}
    (hw : w = -1 ∨ w = Complex.I ∨ w = -Complex.I) :
    ∃ i : Fin 4, i ≠ j ∧ source i / source j = w := by
  fin_cases j <;> rcases hw with rfl | rfl | rfl
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩

private lemma exp_I_three_pi_div_four :
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      (Complex.I - 1) / (Real.sqrt 2 : ℂ) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  have h3 : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
  rw [h3, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> (simp [div_eq_mul_inv]; try ring)

private lemma exp_I_five_pi_div_four :
    Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) =
      (-Complex.I - 1) / (Real.sqrt 2 : ℂ) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  have h5 : (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi := by ring
  rw [h5, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> (simp [div_eq_mul_inv]; try ring)

private lemma exp_eq_alpha_iff {n : ℕ} (hn : 0 < n) (k : Fin n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 * Real.pi) :
    Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ)) ↔
      2 * Real.pi * (k.val : ℝ) / (n : ℝ) = α := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, zero_add, Complex.add_im, Complex.intCast_im,
      Complex.mul_re, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have him' : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = α + (m : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using him
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlo : (0 : ℝ) ≤ 2 * Real.pi * (k.val : ℝ) / (n : ℝ) := by positivity
    have hhi : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
      rw [mul_div_assoc]
      have hkn : (k.val : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one (by exact_mod_cast hn)]
        exact_mod_cast k.isLt
      nlinarith
    have hm0 : m = 0 := by
      have h1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have h2 : (m : ℝ) < 1 := by nlinarith
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast h1
      have hm2 : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    subst hm0
    simpa using him'
  · intro h
    rw [h]

private def hitsTarget {n : ℕ} (_j : Fin 4) (k : Fin n) : Prop :=
  2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n

private instance {n : ℕ} (j : Fin 4) (k : Fin n) : Decidable (hitsTarget j k) :=
  inferInstanceAs (Decidable (2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n))

private lemma hit_iff {n : ℕ} (hn : 0 < n) (j i : Fin 4) (hij : i ≠ j)
    (k : Fin n) (u : ℝ) (hu : 0 < u) :
    source j + (u : ℂ) * direction j k = source i ↔
      ((source i / source j = -1 ∧ u = 2 ∧ 2 * k.val = n) ∨
       (source i / source j = Complex.I ∧ u = Real.sqrt 2 ∧ 8 * k.val = 3 * n) ∨
       (source i / source j = -Complex.I ∧ u = Real.sqrt 2 ∧ 8 * k.val = 5 * n)) := by
  have hsj := source_ne_zero j
  have heq : source j + (u : ℂ) * direction j k = source i ↔
      (u : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        source i / source j - 1 := by
    simp only [direction]
    constructor
    · intro h
      have h1 : (u : ℂ) * (source j * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
          source i - source j := by linear_combination h
      have h2 := congrArg (fun z : ℂ => z / source j) h1
      simp only [sub_div, div_self hsj] at h2
      rw [mul_div_assoc, mul_comm (source j), mul_div_cancel_right₀ _ hsj] at h2
      exact h2
    · intro h
      have h1 := congrArg (fun z : ℂ => z * source j) h
      field_simp [hsj] at h1
      linear_combination h1
  rw [heq]
  have hnorm_e : ‖Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ = 1 :=
    norm_exp_I_ofReal _
  have hnorm_u : ‖(u : ℂ)‖ = u := by simp [Complex.norm_real, abs_of_pos hu]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · intro h
    rcases source_div_cases hij with hw | hw | hw
    · left
      rw [hw] at h
      have hu2 : u = 2 := by
        have hnrm := congrArg norm h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one] at hnrm
        have h2 : ‖(-1 - 1 : ℂ)‖ = 2 := by norm_num
        linarith
      subst hu2
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (Real.pi : ℂ)) := by
        rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
        have h2 : (2 : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) = -2 := by
          calc (2 : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))
              = -1 - 1 := h
            _ = -2 := by norm_num
        linear_combination h2 / 2
      have hθ := (exp_eq_alpha_iff hn k hpi_pos.le (by linarith)).mp hexp
      have hkn : 2 * k.val = n := by
        have h' : 2 * (k.val : ℝ) = (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
    · right; left
      rw [hw] at h
      have hu2 : u = Real.sqrt 2 := by
        have hnrm := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnrm
        simp only [Complex.sub_re, Complex.I_re, Complex.one_re, zero_sub,
          Complex.sub_im, Complex.I_im, Complex.one_im, sub_zero] at hnrm
        have hu_sq : u ^ 2 = 2 := by linarith
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      subst hu2
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) := by
        rw [exp_I_three_pi_div_four]
        field_simp [hsq2]
        linear_combination h
      have hθ := (exp_eq_alpha_iff hn k (by positivity) (by linarith)).mp hexp
      have hkn : 8 * k.val = 3 * n := by
        have h' : 8 * (k.val : ℝ) = 3 * (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
    · right; right
      rw [hw] at h
      have hu2 : u = Real.sqrt 2 := by
        have hnrm := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnrm
        simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.one_re, neg_zero, zero_sub,
          Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.one_im, sub_zero] at hnrm
        have hu_sq : u ^ 2 = 2 := by linarith
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      subst hu2
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) := by
        rw [exp_I_five_pi_div_four]
        field_simp [hsq2]
        linear_combination h
      have hθ := (exp_eq_alpha_iff hn k (by positivity) (by linarith)).mp hexp
      have hkn : 8 * k.val = 5 * n := by
        have h' : 8 * (k.val : ℝ) = 5 * (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
  · rintro (⟨hw, rfl, hkn⟩ | ⟨hw, rfl, hkn⟩ | ⟨hw, rfl, hkn⟩)
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = Real.pi := by
        have h' : 2 * (k.val : ℝ) = (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      norm_num
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 3 * Real.pi / 4 := by
        have h' : 8 * (k.val : ℝ) = 3 * (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, exp_I_three_pi_div_four]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hsq2]
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 5 * Real.pi / 4 := by
        have h' : 8 * (k.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, exp_I_five_pi_div_four]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hsq2]

private noncomputable def rayMap {n : ℕ} (j : Fin 4) (k : Fin n) (t : ℝ) : ℂ :=
  source j + (t : ℂ) * direction j k

private lemma rayMap_isometry {n : ℕ} (j : Fin 4) (k : Fin n) :
    Isometry (rayMap j k) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist]
  congr 1
  simp only [rayMap, dist_eq_norm]
  have hsub : source j + (t₁ : ℂ) * direction j k - (source j + (t₂ : ℂ) * direction j k) =
      ((t₁ - t₂ : ℝ) : ℂ) * direction j k := by
    push_cast
    ring
  rw [hsub, norm_mul, norm_direction, mul_one, Complex.norm_real]

private lemma rayMap_inj {n : ℕ} (j : Fin 4) (k : Fin n) : Function.Injective (rayMap j k) :=
  (rayMap_isometry j k).injective

private lemma rayMap_closedEmbedding {n : ℕ} (j : Fin 4) (k : Fin n) :
    Topology.IsClosedEmbedding (rayMap j k) :=
  (rayMap_isometry j k).isClosedEmbedding

private noncomputable def rayEnd {n : ℕ} (k : Fin n) : ℝ :=
  if 2 * k.val = n then 2 else Real.sqrt 2

private lemma rayEnd_pos {n : ℕ} (k : Fin n) : 0 < rayEnd k := by
  unfold rayEnd
  split_ifs <;> positivity

private lemma trace_eq_of_hits {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : hitsTarget j k) :
    trace j k = rayMap j k '' Set.Icc 0 (rayEnd k) := by
  ext z
  simp only [trace, rayMap, Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ht0, rfl, havoid⟩
    refine ⟨t, ⟨ht0, ?_⟩, rfl⟩
    by_contra hgt
    push Not at hgt
    rcases hh with h2 | h3 | h5
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inl rfl)
      have hhit := (hit_iff hn j i hij k 2 (by norm_num)).mpr (Or.inl ⟨hiw, rfl, h2⟩)
      have hrend : rayEnd k = 2 := by simp [rayEnd, h2]
      rw [hrend] at hgt
      exact havoid i 2 hij (by norm_num) hgt hhit
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inl rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inl ⟨hiw, rfl, h3⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      rw [hrend] at hgt
      exact havoid i (Real.sqrt 2) hij (by positivity) hgt hhit
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inr rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inr ⟨hiw, rfl, h5⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      rw [hrend] at hgt
      exact havoid i (Real.sqrt 2) hij (by positivity) hgt hhit
  · rintro ⟨t, ⟨ht0, htle⟩, rfl⟩
    refine ⟨t, ht0, rfl, ?_⟩
    intro i u hij hu0 hut hbad
    have hcases := (hit_iff hn j i hij k u hu0).mp hbad
    rcases hcases with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · have hrend : rayEnd k = 2 := by simp [rayEnd, h2]
      linarith
    · have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      linarith
    · have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      linarith

private lemma trace_eq_of_not_hits {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : ¬ hitsTarget j k) :
    trace j k = rayMap j k '' Set.Ici 0 := by
  ext z
  simp only [trace, rayMap, Set.mem_setOf_eq, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨t, ht0, rfl, _⟩
    exact ⟨t, ht0, rfl⟩
  · rintro ⟨t, ht0, rfl⟩
    refine ⟨t, ht0, rfl, ?_⟩
    intro i u hij hu0 _ hbad
    have hcases := (hit_iff hn j i hij k u hu0).mp hbad
    rcases hcases with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩
    · exact hh (Or.inl h2)
    · exact hh (Or.inr (Or.inl h3))
    · exact hh (Or.inr (Or.inr h5))

private lemma isClosed_trace {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    IsClosed (trace j k) := by
  by_cases hh : hitsTarget j k
  · rw [trace_eq_of_hits hn j k hh]
    exact (rayMap_closedEmbedding j k).isClosed_iff_image_isClosed.mp isClosed_Icc
  · rw [trace_eq_of_not_hits hn j k hh]
    exact (rayMap_closedEmbedding j k).isClosed_iff_image_isClosed.mp isClosed_Ici

private lemma vertices_finite (n : ℕ) : (vertices n).Finite := by
  unfold vertices
  refine (Set.finite_range source).union ?_
  let pairSet : Fin 4 × Fin 4 × Fin n × Fin n → Set ℂ := fun p =>
    {z | z ∈ trace p.1 p.2.2.1 ∧ z ∈ trace p.2.1 p.2.2.2 ∧
      cross (direction p.1 p.2.2.1) (direction p.2.1 p.2.2.2) ≠ 0}
  have hsub :
      {z | ∃ (i j : Fin 4) (k l : Fin n), z ∈ trace i k ∧ z ∈ trace j l ∧
        let u := direction i k; let v := direction j l; u.re * v.im - u.im * v.re ≠ 0} =
      ⋃ p, pairSet p := by
    ext z
    simp only [Set.mem_iUnion, pairSet, cross, Prod.exists]
    rfl
  rw [hsub]
  refine Set.finite_iUnion fun ⟨i, j, k, l⟩ => ?_
  refine Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ => ?_
  rcases hz₁ with ⟨⟨t₁, _, rfl, _⟩, ⟨s₁, _, hzs₁, _⟩, hcross⟩
  rcases hz₂ with ⟨⟨t₂, _, hzt₂, _⟩, ⟨s₂, _, hzs₂, _⟩, _⟩
  let u := direction i k
  let v := direction j l
  have hc : u.re * v.im - u.im * v.re ≠ 0 := hcross
  have huv : ((t₁ - t₂ : ℝ) : ℂ) * u = ((s₁ - s₂ : ℝ) : ℂ) * v := by
    have h12 : source i + (t₁ : ℂ) * u = source j + (s₁ : ℂ) * v := hzs₁
    have h22 : source i + (t₂ : ℂ) * u = source j + (s₂ : ℂ) * v := hzt₂.symm.trans hzs₂
    have hdiff : ((t₁ - t₂ : ℝ) : ℂ) * u - ((s₁ - s₂ : ℝ) : ℂ) * v =
        (source i + (t₁ : ℂ) * u - (source j + (s₁ : ℂ) * v)) -
        (source i + (t₂ : ℂ) * u - (source j + (s₂ : ℂ) * v)) := by
      push_cast; ring
    rw [h12, h22, sub_self, sub_self, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have hre := congrArg Complex.re huv
  have him := congrArg Complex.im huv
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero] at hre him
  have ht12 : t₁ - t₂ = 0 := by
    have heq0 : (t₁ - t₂) * (u.re * v.im - u.im * v.re) = 0 := by
      calc (t₁ - t₂) * (u.re * v.im - u.im * v.re)
          = ((t₁ - t₂) * u.re) * v.im - ((t₁ - t₂) * u.im) * v.re := by ring
        _ = ((s₁ - s₂) * v.re) * v.im - ((s₁ - s₂) * v.im) * v.re := by rw [hre, him]
        _ = 0 := by ring
    exact (mul_eq_zero.mp heq0).resolve_right hc
  have hteq : t₁ = t₂ := sub_eq_zero.mp ht12
  exact (congrArg (fun t : ℝ => source i + (t : ℂ) * direction i k) hteq).trans hzt₂.symm

private lemma cross_zero_dir_cases {n : ℕ} (j j' : Fin 4) (k k' : Fin n)
    (hc : cross (direction j k) (direction j' k') = 0) :
    direction j' k' = direction j k ∨ direction j' k' = -direction j k := by
  let u := direction j k
  let v := direction j' k'
  have hu := dir_re_sq_add_im_sq j k
  have hv := dir_re_sq_add_im_sq j' k'
  have hcr : u.re * v.im - u.im * v.re = 0 := hc
  have hdot : (u.re * v.re + u.im * v.im) ^ 2 = 1 := by
    calc (u.re * v.re + u.im * v.im) ^ 2
        = (u.re * v.re + u.im * v.im) ^ 2 + (u.re * v.im - u.im * v.re) ^ 2 := by rw [hcr]; ring
      _ = (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by ring
      _ = 1 := by rw [hu, hv]; ring
  have hpm : u.re * v.re + u.im * v.im = 1 ∨ u.re * v.re + u.im * v.im = -1 := by
    have : (u.re * v.re + u.im * v.im - 1) * (u.re * v.re + u.im * v.im + 1) = 0 := by
      linear_combination hdot
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hpm with hd | hd
  · left
    apply Complex.ext <;>
    · have hsum : (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2 = 0 := by
        calc (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2
            = (v.re ^ 2 + v.im ^ 2) + (u.re ^ 2 + u.im ^ 2) - 2 * (u.re * v.re + u.im * v.im) := by ring
          _ = 0 := by rw [hv, hu, hd]; ring
      nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
  · right
    apply Complex.ext <;>
    · have hsum : (v.re + u.re) ^ 2 + (v.im + u.im) ^ 2 = 0 := by
        calc (v.re + u.re) ^ 2 + (v.im + u.im) ^ 2
            = (v.re ^ 2 + v.im ^ 2) + (u.re ^ 2 + u.im ^ 2) + 2 * (u.re * v.re + u.im * v.im) := by ring
          _ = 0 := by rw [hv, hu, hd]; ring
      simp only [Complex.neg_re, Complex.neg_im]
      nlinarith [sq_nonneg (v.re + u.re), sq_nonneg (v.im + u.im)]

private lemma trace_eq_of_opposite_hit {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k k' : Fin n)
    (T : ℝ) (hT : 0 < T) (hdir : direction j' k' = -direction j k)
    (hend : source j + (T : ℂ) * direction j k = source j') :
    trace j k = trace j' k' := by
  have hjne : j ≠ j' := by
    rintro rfl
    have h0 : (T : ℂ) * direction j k = 0 := by linear_combination hend
    rcases mul_eq_zero.mp h0 with h | h
    · have : T = 0 := by exact_mod_cast h
      linarith
    · exact direction_ne_zero j k h
  have hhit1 := (hit_iff hn j j' hjne.symm k T hT).mp hend
  have hh1 : hitsTarget j k := by
    rcases hhit1 with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩ <;> [exact Or.inl h2; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h5)]
  have hrend1 : rayEnd k = T := by
    rcases hhit1 with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · simp [rayEnd, h2]
    · have : 2 * k.val ≠ n := by omega
      simp [rayEnd, this]
    · have : 2 * k.val ≠ n := by omega
      simp [rayEnd, this]
  have hend2 : source j' + (T : ℂ) * direction j' k' = source j := by
    rw [hdir]
    linear_combination -hend
  have hhit2 := (hit_iff hn j' j hjne k' T hT).mp hend2
  have hh2 : hitsTarget j' k' := by
    rcases hhit2 with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩ <;> [exact Or.inl h2; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h5)]
  have hrend2 : rayEnd k' = T := by
    rcases hhit2 with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · simp [rayEnd, h2]
    · have : 2 * k'.val ≠ n := by omega
      simp [rayEnd, this]
    · have : 2 * k'.val ≠ n := by omega
      simp [rayEnd, this]
  rw [trace_eq_of_hits hn j k hh1, trace_eq_of_hits hn j' k' hh2, hrend1, hrend2]
  ext z
  simp only [rayMap, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
    refine ⟨T - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hdir]
    simp only [Complex.ofReal_sub]
    linear_combination -hend
  · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
    refine ⟨T - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hdir]
    simp only [Complex.ofReal_sub]
    linear_combination hend

private lemma trace_eq_of_inter_nonvertex {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k k' : Fin n)
    {z : ℂ} (hz1 : z ∈ trace j k) (hzv : z ∉ vertices n) (hz2 : z ∈ trace j' k') :
    trace j k = trace j' k' := by
  have hc : cross (direction j k) (direction j' k') = 0 := by
    by_contra hne
    exact hzv (Set.mem_union_right _ ⟨j, j', k, k', hz1, hz2, hne⟩)
  have hz_not_src : z ∉ Set.range source := fun h => hzv (Set.mem_union_left _ h)
  rcases hz1 with ⟨t, ht0, rfl, hav1⟩
  rcases hz2 with ⟨t', ht'0, hzt', hav2⟩
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with rfl | h
    · exact False.elim (hz_not_src ⟨j, by simp⟩)
    · exact h
  have ht'_pos : 0 < t' := by
    rcases eq_or_lt_of_le ht'0 with rfl | h
    · simp at hzt'
      exact False.elim (hz_not_src ⟨j', hzt'.symm⟩)
    · exact h
  rcases cross_zero_dir_cases j j' k k' hc with hdir | hdir
  · rw [hdir] at hzt'
    rcases lt_trichotomy t t' with hlt | rfl | hgt
    · have hjne : j' ≠ j := by
        intro hjj'
        have heq0 : ((t' - t : ℝ) : ℂ) * direction j k = 0 := by
          subst hjj'
          simp only [Complex.ofReal_sub]
          linear_combination -hzt'
        rcases mul_eq_zero.mp heq0 with h | h
        · have : t' - t = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav2 j (t' - t) hjne.symm (by linarith) (by linarith) ?_
      rw [hdir]
      simp only [Complex.ofReal_sub]
      linear_combination -hzt'
    · have hs : source j = source j' := by linear_combination hzt'
      obtain rfl := source_inj hs
      obtain rfl := direction_inj hn j hdir.symm
      rfl
    · have hjne : j ≠ j' := by
        intro hjj'
        have heq0 : ((t - t' : ℝ) : ℂ) * direction j k = 0 := by
          subst hjj'
          simp only [Complex.ofReal_sub]
          linear_combination hzt'
        rcases mul_eq_zero.mp heq0 with h | h
        · have : t - t' = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav1 j' (t - t') hjne.symm (by linarith) (by linarith) ?_
      simp only [Complex.ofReal_sub]
      linear_combination hzt'
  · have hend : source j + ((t + t' : ℝ) : ℂ) * direction j k = source j' := by
      rw [hdir] at hzt'
      push_cast
      linear_combination hzt'
    exact trace_eq_of_opposite_hit hn j j' k k' (t + t') (by linarith) hdir hend

private lemma mem_rayEdges_clopen_piece {s A : Set ℂ} (hAs : A ⊆ s)
    (hAopen : IsOpen ((Subtype.val ⁻¹' A) : Set s))
    (hAclosed : IsClosed ((Subtype.val ⁻¹' A) : Set s))
    {U : Set ℂ} (hUA : U ⊆ A) (hUconn : IsPreconnected U)
    (hUopen : IsOpen ((Subtype.val ⁻¹' U) : Set A))
    (hUclosed : IsClosed ((Subtype.val ⁻¹' U) : Set A))
    {x : ℂ} (hxU : x ∈ U) :
    connectedComponentIn s x = U := by
  have hxA : x ∈ A := hUA hxU
  have hxs : x ∈ s := hAs hxA
  have hUs : U ⊆ s := hUA.trans hAs
  apply le_antisymm
  · rw [isOpen_induced_iff] at hUopen hAopen
    rcases hUopen with ⟨V, hVopen, hVeq⟩
    rcases hAopen with ⟨W, hWopen, hWeq⟩
    have hVW : ∀ y ∈ s, y ∈ U ↔ y ∈ V ∩ W := by
      intro y hy
      constructor
      · intro hyU
        have hyA : y ∈ A := hUA hyU
        have h1 : (⟨y, hyA⟩ : A) ∈ (Subtype.val ⁻¹' U : Set A) := hyU
        rw [← hVeq] at h1
        have h2 : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' A : Set s) := hyA
        rw [← hWeq] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨hyV, hyW⟩
        have h2 : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' W : Set s) := hyW
        rw [hWeq] at h2
        have h1 : (⟨y, h2⟩ : A) ∈ (Subtype.val ⁻¹' V : Set A) := hyV
        rw [hVeq] at h1
        exact h1
    rw [isClosed_induced_iff] at hUclosed hAclosed
    rcases hUclosed with ⟨Vc, hVc_closed, hVceq⟩
    rcases hAclosed with ⟨Wc, hWc_closed, hWceq⟩
    have hVWc : ∀ y ∈ s, y ∈ U ↔ y ∈ Vc ∩ Wc := by
      intro y hy
      constructor
      · intro hyU
        have hyA : y ∈ A := hUA hyU
        have h1 : (⟨y, hyA⟩ : A) ∈ (Subtype.val ⁻¹' U : Set A) := hyU
        rw [← hVceq] at h1
        have h2 : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' A : Set s) := hyA
        rw [← hWceq] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨hyV, hyW⟩
        have h2 : (⟨y, hy⟩ : s) ∈ (Subtype.val ⁻¹' Wc : Set s) := hyW
        rw [hWceq] at h2
        have h1 : (⟨y, h2⟩ : A) ∈ (Subtype.val ⁻¹' Vc : Set A) := hyV
        rw [hVceq] at h1
        exact h1
    let O1 : Set ℂ := V ∩ W
    let O2 : Set ℂ := (Vc ∩ Wc)ᶜ
    have hO1 : IsOpen O1 := hVopen.inter hWopen
    have hO2 : IsOpen O2 := (hVc_closed.inter hWc_closed).isOpen_compl
    have hcc_sub : connectedComponentIn s x ⊆ s := connectedComponentIn_subset s x
    have hcov : connectedComponentIn s x ⊆ O1 ∪ O2 := by
      intro y hy
      by_cases hyU : y ∈ U
      · left; exact (hVW y (hcc_sub hy)).mp hyU
      · right; exact fun hc => hyU ((hVWc y (hcc_sub hy)).mpr hc)
    have hxO1 : x ∈ O1 := (hVW x hxs).mp hxU
    have hx_cc : x ∈ connectedComponentIn s x := mem_connectedComponentIn hxs
    have hsub_O1 : connectedComponentIn s x ⊆ O1 := by
      by_contra hnot
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨y, hy_cc, hyO1⟩
      have hyO2 : y ∈ O2 := by
        rcases hcov hy_cc with h | h
        · exact False.elim (hyO1 h)
        · exact h
      have hinter := isPreconnected_connectedComponentIn O1 O2 hO1 hO2 hcov
        ⟨x, hx_cc, hxO1⟩ ⟨y, hy_cc, hyO2⟩
      rcases hinter with ⟨z, hz_cc, hz1, hz2⟩
      have hzU : z ∈ U := (hVW z (hcc_sub hz_cc)).mpr hz1
      exact hz2 ((hVWc z (hcc_sub hz_cc)).mp hzU)
    intro y hy
    exact (hVW y (hcc_sub hy)).mpr (hsub_O1 hy)
  · exact hUconn.subset_connectedComponentIn hxU hUs

private lemma trace_clopen_in_s {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    let s := drawing n \ vertices n
    let A := trace j k \ vertices n
    IsOpen ((Subtype.val ⁻¹' A) : Set s) ∧ IsClosed ((Subtype.val ⁻¹' A) : Set s) := by
  intro s A
  constructor
  · let B : Set ℂ := ⋃ (p : {p : Fin 4 × Fin n // trace p.1 p.2 ≠ trace j k}), trace p.1.1 p.1.2
    have hB_closed : IsClosed B := isClosed_iUnion_of_finite fun p => isClosed_trace hn p.1.1 p.1.2
    have hEq : (Subtype.val ⁻¹' A : Set s) = Subtype.val ⁻¹' Bᶜ := by
      ext ⟨z, hz⟩
      rcases hz with ⟨⟨j', k', hzj'⟩, hzv⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, B, Set.mem_iUnion, not_exists,
        A, Set.mem_sdiff]
      constructor
      · intro ⟨hzj, _⟩ ⟨p, hne⟩ hzp
        exact hne (trace_eq_of_inter_nonvertex hn p.1 j p.2 k hzp hzv hzj)
      · intro hnot
        refine ⟨?_, hzv⟩
        by_contra hnot_jk
        have hne : trace j' k' ≠ trace j k := fun h => hnot_jk (h ▸ hzj')
        exact hnot ⟨(j', k'), hne⟩ hzj'
    rw [hEq]
    exact hB_closed.isOpen_compl.preimage continuous_subtype_val
  · have hEq : (Subtype.val ⁻¹' A : Set s) = Subtype.val ⁻¹' trace j k := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, A, Set.mem_sdiff, s]
      exact ⟨fun h => h.1, fun h => ⟨h, hz.2⟩⟩
    rw [hEq]
    exact (isClosed_trace hn j k).preimage continuous_subtype_val

private lemma interval_open_closed_in_diff {I F U : Set ℝ} (_hU_sub : U ⊆ I \ F)
    (hU_open : IsOpen U) {C : Set ℝ} (hC_closed : IsClosed C)
    (hUC : (I \ F) ∩ U = (I \ F) ∩ C) :
    IsOpen ((Subtype.val ⁻¹' U) : Set ↥(I \ F)) ∧ IsClosed ((Subtype.val ⁻¹' U) : Set ↥(I \ F)) := by
  constructor
  · exact hU_open.preimage continuous_subtype_val
  · have hEq : (Subtype.val ⁻¹' U : Set ↥(I \ F)) = Subtype.val ⁻¹' C := by
      ext ⟨t, ht⟩
      have hmem := congrArg (t ∈ ·) hUC
      simp only [Set.mem_inter_iff, ht, true_and] at hmem
      exact iff_of_eq hmem
    rw [hEq]
    exact hC_closed.preimage continuous_subtype_val

private lemma image_open_closed_on_ray {n : ℕ} (j : Fin 4) (k : Fin n)
    {I F U : Set ℝ} (hIU : U ⊆ I \ F)
    (hUo : IsOpen ((Subtype.val ⁻¹' U) : Set ↥(I \ F)))
    (hUc : IsClosed ((Subtype.val ⁻¹' U) : Set ↥(I \ F))) :
    let A := rayMap j k '' (I \ F)
    let V := rayMap j k '' U
    IsOpen ((Subtype.val ⁻¹' V) : Set A) ∧ IsClosed ((Subtype.val ⁻¹' V) : Set A) := by
  intro A V
  let emb := rayMap_closedEmbedding j k
  let hhome : Homeomorph ↥(I \ F) A :=
    emb.toIsEmbedding.homeomorphImage (I \ F)
  have hpre : hhome.symm ⁻¹' (Subtype.val ⁻¹' U : Set ↥(I \ F)) = (Subtype.val ⁻¹' V : Set A) := by
    ext ⟨z, t, ht, rfl⟩
    simp only [Set.mem_preimage, V]
    have hinj := rayMap_inj j k
    have hval : (hhome.symm ⟨rayMap j k t, ⟨t, ht, rfl⟩⟩).1 = t := by
      have heq : hhome.symm ⟨rayMap j k t, ⟨t, ht, rfl⟩⟩ = ⟨t, ht⟩ := by
        rw [hhome.symm_apply_eq]
        exact Subtype.ext rfl
      exact congrArg Subtype.val heq
    rw [hval]
    constructor
    · intro htU
      exact ⟨t, htU, rfl⟩
    · rintro ⟨t', ht'U, heq⟩
      obtain rfl := hinj heq
      exact ht'U
  rw [← hpre]
  exact ⟨hUo.preimage hhome.symm.continuous, hUc.preimage hhome.symm.continuous⟩

private lemma finite_diff_component_Icc {T : ℝ} (hT : 0 < T) {F : Set ℝ} (hF : F.Finite)
    (h0F : (0 : ℝ) ∈ F) (hTF : T ∈ F) {t : ℝ} (ht : t ∈ Set.Icc 0 T \ F) :
    ∃ a ∈ F, ∃ b ∈ F, a < b ∧ t ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ Set.Icc 0 T \ F ∧
      IsOpen ((Subtype.val ⁻¹' Set.Ioo a b) : Set ↥(Set.Icc 0 T \ F)) ∧
      IsClosed ((Subtype.val ⁻¹' Set.Ioo a b) : Set ↥(Set.Icc 0 T \ F)) := by
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (fun h => ht.2 (h ▸ h0F))
  have htT : t < T := lt_of_le_of_ne ht.1.2 (fun h => ht.2 (h ▸ hTF))
  let L : Set ℝ := {x ∈ F | x < t}
  let R : Set ℝ := {x ∈ F | t < x}
  have hLfin : L.Finite := hF.subset fun _ h => h.1
  have hRfin : R.Finite := hF.subset fun _ h => h.1
  have hLne : L.Nonempty := ⟨0, h0F, ht0⟩
  have hRne : R.Nonempty := ⟨T, hTF, htT⟩
  let a : ℝ := hLfin.toFinset.max' (hLfin.toFinset_nonempty.mpr hLne)
  let b : ℝ := hRfin.toFinset.min' (hRfin.toFinset_nonempty.mpr hRne)
  have haL : a ∈ L := hLfin.mem_toFinset.mp (Finset.max'_mem _ _)
  have hbR : b ∈ R := hRfin.mem_toFinset.mp (Finset.min'_mem _ _)
  have haF : a ∈ F := haL.1
  have hbF : b ∈ F := hbR.1
  have ha0 : 0 ≤ a := by
    by_cases h : a = 0
    · linarith
    · exact le_trans (le_of_eq rfl) (Finset.le_max' _ 0 (hLfin.mem_toFinset.mpr ⟨h0F, ht0⟩))
  have hbT : b ≤ T := Finset.min'_le _ T (hRfin.mem_toFinset.mpr ⟨hTF, htT⟩)
  have hab : a < b := lt_trans haL.2 hbR.2
  have hsub : Set.Ioo a b ⊆ Set.Icc 0 T \ F := by
    intro r ⟨hra, hrb⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    intro hrF
    rcases lt_trichotomy r t with hlt | rfl | hgt
    · have := Finset.le_max' _ r (hLfin.mem_toFinset.mpr ⟨hrF, hlt⟩)
      linarith
    · exact ht.2 hrF
    · have := Finset.min'_le _ r (hRfin.mem_toFinset.mpr ⟨hrF, hgt⟩)
      linarith
  have hUC : (Set.Icc 0 T \ F) ∩ Set.Ioo a b = (Set.Icc 0 T \ F) ∩ Set.Icc a b := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro ⟨hr, ha, hb⟩; exact ⟨hr, ha.le, hb.le⟩
    · rintro ⟨⟨hrI, hrF⟩, ha, hb⟩
      refine ⟨⟨hrI, hrF⟩, ?_, ?_⟩
      · exact lt_of_le_of_ne ha (fun h => hrF (h ▸ haF))
      · exact lt_of_le_of_ne hb (fun h => hrF (h.symm ▸ hbF))
  have hoc := interval_open_closed_in_diff hsub isOpen_Ioo isClosed_Icc hUC
  exact ⟨a, haF, b, hbF, hab, ⟨haL.2, hbR.2⟩, hsub, hoc.1, hoc.2⟩

private lemma finite_diff_component_Ici {F : Set ℝ} (hF : F.Finite) (h0F : (0 : ℝ) ∈ F)
    {t : ℝ} (ht : t ∈ Set.Ici 0 \ F) :
    (∃ a ∈ F, ∃ b ∈ F, a < b ∧ t ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ Set.Ici 0 \ F ∧
      IsOpen ((Subtype.val ⁻¹' Set.Ioo a b) : Set ↥(Set.Ici 0 \ F)) ∧
      IsClosed ((Subtype.val ⁻¹' Set.Ioo a b) : Set ↥(Set.Ici 0 \ F))) ∨
    (t ∈ Set.Ioi (hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩)) ∧
      Set.Ioi (hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩)) ⊆ Set.Ici 0 \ F ∧
      IsOpen ((Subtype.val ⁻¹' Set.Ioi (hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩))) :
        Set ↥(Set.Ici 0 \ F)) ∧
      IsClosed ((Subtype.val ⁻¹' Set.Ioi (hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩))) :
        Set ↥(Set.Ici 0 \ F))) := by
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun h => ht.2 (h ▸ h0F))
  let L : Set ℝ := {x ∈ F | x < t}
  let R : Set ℝ := {x ∈ F | t < x}
  have hLfin : L.Finite := hF.subset fun _ h => h.1
  have hRfin : R.Finite := hF.subset fun _ h => h.1
  have hLne : L.Nonempty := ⟨0, h0F, ht0⟩
  by_cases hRne : R.Nonempty
  · left
    let a : ℝ := hLfin.toFinset.max' (hLfin.toFinset_nonempty.mpr hLne)
    let b : ℝ := hRfin.toFinset.min' (hRfin.toFinset_nonempty.mpr hRne)
    have haL : a ∈ L := hLfin.mem_toFinset.mp (Finset.max'_mem _ _)
    have hbR : b ∈ R := hRfin.mem_toFinset.mp (Finset.min'_mem _ _)
    have haF : a ∈ F := haL.1
    have hbF : b ∈ F := hbR.1
    have ha0 : 0 ≤ a := Finset.le_max' _ 0 (hLfin.mem_toFinset.mpr ⟨h0F, ht0⟩)
    have hab : a < b := lt_trans haL.2 hbR.2
    have hsub : Set.Ioo a b ⊆ Set.Ici 0 \ F := by
      intro r ⟨hra, hrb⟩
      refine ⟨ha0.trans hra.le, ?_⟩
      intro hrF
      rcases lt_trichotomy r t with hlt | rfl | hgt
      · have hle := Finset.le_max' _ r (hLfin.mem_toFinset.mpr ⟨hrF, hlt⟩)
        exact absurd hle (not_le_of_gt hra)
      · exact ht.2 hrF
      · have hle := Finset.min'_le _ r (hRfin.mem_toFinset.mpr ⟨hrF, hgt⟩)
        exact absurd hle (not_le_of_gt hrb)
    have hUC : (Set.Ici 0 \ F) ∩ Set.Ioo a b = (Set.Ici 0 \ F) ∩ Set.Icc a b := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · rintro ⟨hr, ha, hb⟩; exact ⟨hr, ha.le, hb.le⟩
      · rintro ⟨⟨hrI, hrF⟩, ha, hb⟩
        refine ⟨⟨hrI, hrF⟩, ?_, ?_⟩
        · exact lt_of_le_of_ne ha (fun h => hrF (h ▸ haF))
        · exact lt_of_le_of_ne hb (fun h => hrF (h.symm ▸ hbF))
    have hoc := interval_open_closed_in_diff hsub isOpen_Ioo isClosed_Icc hUC
    exact ⟨a, haF, b, hbF, hab, ⟨haL.2, hbR.2⟩, hsub, hoc.1, hoc.2⟩
  · right
    let M : ℝ := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, h0F⟩)
    have hMF : M ∈ F := hF.mem_toFinset.mp (Finset.max'_mem _ _)
    have hM0 : 0 ≤ M := Finset.le_max' _ 0 (hF.mem_toFinset.mpr h0F)
    have hMt : M < t := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact ht.2 hMF
      · exact hRne ⟨M, hMF, hlt⟩
    have hsub : Set.Ioi M ⊆ Set.Ici 0 \ F := by
      intro r hr
      refine ⟨hM0.trans hr.le, ?_⟩
      intro hrF
      have hle := Finset.le_max' _ r (hF.mem_toFinset.mpr hrF)
      exact absurd hle (not_le_of_gt hr)
    have hUC : (Set.Ici 0 \ F) ∩ Set.Ioi M = (Set.Ici 0 \ F) ∩ Set.Ici M := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · rintro ⟨hr, h⟩; exact ⟨hr, h.le⟩
      · rintro ⟨⟨hrI, hrF⟩, h⟩
        exact ⟨⟨hrI, hrF⟩, lt_of_le_of_ne h (fun he => hrF (he ▸ hMF))⟩
    have hoc := interval_open_closed_in_diff hsub isOpen_Ioi isClosed_Ici hUC
    exact ⟨hMt, hsub, hoc.1, hoc.2⟩

private lemma isBounded_rayMap_Ioo {n : ℕ} (j : Fin 4) (k : Fin n) (a b : ℝ) :
    Bornology.IsBounded (rayMap j k '' Set.Ioo a b) := by
  exact (rayMap_isometry j k).lipschitz.isBounded_image (Metric.isBounded_Ioo a b)

private lemma not_isBounded_rayMap_Ioi {n : ℕ} (j : Fin 4) (k : Fin n) (M : ℝ) :
    ¬ Bornology.IsBounded (rayMap j k '' Set.Ioi M) := by
  intro hb
  rw [Metric.isBounded_iff] at hb
  rcases hb with ⟨C, hC⟩
  let x1 := rayMap j k (M + 1)
  let x2 := rayMap j k (M + 1 + (max C 0 + 1))
  have hx1 : x1 ∈ rayMap j k '' Set.Ioi M := ⟨M + 1, lt_add_one M, rfl⟩
  have hx2 : x2 ∈ rayMap j k '' Set.Ioi M :=
    ⟨M + 1 + (max C 0 + 1), show M < M + 1 + (max C 0 + 1) by linarith [le_max_right C 0], rfl⟩
  have hd := hC hx1 hx2
  rw [(rayMap_isometry j k).dist_eq] at hd
  have habs : dist (M + 1) (M + 1 + (max C 0 + 1)) = max C 0 + 1 := by
    rw [Real.dist_eq, abs_of_neg (by linarith [le_max_right C 0])]
    ring
  linarith [le_max_left C 0]

private noncomputable def rayVtx {n : ℕ} (j : Fin 4) (k : Fin n) : Set ℝ :=
  if hitsTarget j k then
    Set.Icc 0 (rayEnd k) ∩ (rayMap j k ⁻¹' vertices n)
  else
    Set.Ici 0 ∩ (rayMap j k ⁻¹' vertices n)

private lemma rayVtx_finite {n : ℕ} (j : Fin 4) (k : Fin n) : (rayVtx j k).Finite := by
  have hpre : (rayMap j k ⁻¹' vertices n).Finite :=
    (vertices_finite n).preimage (rayMap_inj j k).injOn
  unfold rayVtx
  split_ifs
  · exact hpre.subset Set.inter_subset_right
  · exact hpre.subset Set.inter_subset_right

private lemma zero_mem_rayVtx {n : ℕ} (j : Fin 4) (k : Fin n) : (0 : ℝ) ∈ rayVtx j k := by
  have h0v : rayMap j k 0 ∈ vertices n := by
    apply Set.mem_union_left
    exact ⟨j, by simp [rayMap]⟩
  unfold rayVtx
  split_ifs
  · exact ⟨⟨le_rfl, (rayEnd_pos k).le⟩, h0v⟩
  · exact ⟨show (0 : ℝ) ≤ 0 from le_rfl, h0v⟩

private lemma rayEnd_mem_rayVtx {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : hitsTarget j k) : rayEnd k ∈ rayVtx j k := by
  have hv : rayMap j k (rayEnd k) ∈ vertices n := by
    apply Set.mem_union_left
    rcases hh with h2 | h3 | h5
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inl rfl)
      have hhit := (hit_iff hn j i hij k 2 (by norm_num)).mpr (Or.inl ⟨hiw, rfl, h2⟩)
      have hrend : rayEnd k = 2 := by simp [rayEnd, h2]
      exact ⟨i, by simpa [rayMap, hrend] using hhit.symm⟩
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inl rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inl ⟨hiw, rfl, h3⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      exact ⟨i, by simpa [rayMap, hrend] using hhit.symm⟩
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inr rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inr ⟨hiw, rfl, h5⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      exact ⟨i, by simpa [rayMap, hrend] using hhit.symm⟩
  simp [rayVtx, hh, (rayEnd_pos k).le, hv]

private lemma trace_diff_eq_image {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    trace j k \ vertices n =
      rayMap j k '' ((if hitsTarget j k then Set.Icc 0 (rayEnd k) else Set.Ici 0) \ rayVtx j k) := by
  by_cases hh : hitsTarget j k
  · simp only [hh, ↓reduceIte, rayVtx, trace_eq_of_hits hn j k hh]
    ext z
    simp only [Set.mem_diff, Set.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hzv⟩
      exact ⟨t, ⟨ht, fun h => hzv h.2⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hnt⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, fun hv => hnt ⟨ht, hv⟩⟩
  · simp only [hh, ↓reduceIte, rayVtx, trace_eq_of_not_hits hn j k hh]
    ext z
    simp only [Set.mem_diff, Set.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hzv⟩
      exact ⟨t, ⟨ht, fun h => hzv h.2⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hnt⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, fun hv => hnt ⟨ht, hv⟩⟩

private noncomputable def unboundedTail {n : ℕ} (j : Fin 4) (k : Fin n) : Set ℂ :=
  let hF := rayVtx_finite j k
  let M := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx j k⟩)
  rayMap j k '' Set.Ioi M

private lemma unboundedTail_mem {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : ¬ hitsTarget j k) :
    unboundedTail j k ∈ rayEdges n ∧ ¬ Bornology.IsBounded (unboundedTail j k) := by
  let hF := rayVtx_finite j k
  let M := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx j k⟩)
  have hMF : M ∈ rayVtx j k := hF.mem_toFinset.mp (Finset.max'_mem _ _)
  have hM0 : 0 ≤ M := Finset.le_max' _ 0 (hF.mem_toFinset.mpr (zero_mem_rayVtx j k))
  have hsub : Set.Ioi M ⊆ Set.Ici 0 \ rayVtx j k := by
    intro r hr
    have hMr : M < r := hr
    refine ⟨hM0.trans hMr.le, fun hrF => ?_⟩
    have hle : r ≤ M := Finset.le_max' _ r (hF.mem_toFinset.mpr hrF)
    exact not_lt_of_ge hle hMr
  have hUC : (Set.Ici 0 \ rayVtx j k) ∩ Set.Ioi M = (Set.Ici 0 \ rayVtx j k) ∩ Set.Ici M := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro ⟨hr, h⟩; exact ⟨hr, h.le⟩
    · rintro ⟨⟨hrI, hrF⟩, h⟩
      exact ⟨⟨hrI, hrF⟩, lt_of_le_of_ne h (fun he => hrF (he ▸ hMF))⟩
  have hoc := interval_open_closed_in_diff hsub isOpen_Ioi isClosed_Ici hUC
  have hocA := image_open_closed_on_ray j k hsub hoc.1 hoc.2
  have hAeq : rayMap j k '' (Set.Ici 0 \ rayVtx j k) = trace j k \ vertices n := by
    rw [trace_diff_eq_image hn j k]
    simp [hh]
  rw [hAeq] at hocA
  have hUA : unboundedTail j k ⊆ trace j k \ vertices n := by
    rw [← hAeq]
    exact Set.image_mono hsub
  have hUconn : IsPreconnected (unboundedTail j k) :=
    isPreconnected_Ioi.image _ (rayMap_isometry j k).continuous.continuousOn
  have hclA := trace_clopen_in_s hn j k
  have hAs : trace j k \ vertices n ⊆ drawing n \ vertices n := by
    intro z ⟨hz, hzv⟩
    exact ⟨⟨j, k, hz⟩, hzv⟩
  let x := rayMap j k (M + 1)
  have hxU : x ∈ unboundedTail j k := ⟨M + 1, lt_add_one M, rfl⟩
  have hxs : x ∈ drawing n \ vertices n := hAs (hUA hxU)
  have hcc := mem_rayEdges_clopen_piece hAs hclA.1 hclA.2 hUA hUconn hocA.1 hocA.2 hxU
  refine ⟨⟨x, hxs, hcc⟩, not_isBounded_rayMap_Ioi j k M⟩

private lemma rayEdges_component_cases {n : ℕ} (hn : 0 < n) {e : Set ℂ} (he : e ∈ rayEdges n) :
    (∃ (j : Fin 4) (k : Fin n) (a b : ℝ), a ∈ rayVtx j k ∧ b ∈ rayVtx j k ∧ a < b ∧
      e = rayMap j k '' Set.Ioo a b) ∨
    (∃ (j : Fin 4) (k : Fin n), ¬ hitsTarget j k ∧ e = unboundedTail j k) := by
  rcases he with ⟨z, ⟨⟨j, k, hzj⟩, hzv⟩, rfl⟩
  have hzA : z ∈ trace j k \ vertices n := ⟨hzj, hzv⟩
  rw [trace_diff_eq_image hn j k] at hzA
  have hclA := trace_clopen_in_s hn j k
  have hAs : trace j k \ vertices n ⊆ drawing n \ vertices n := by
    intro w ⟨hw, hwv⟩
    exact ⟨⟨j, k, hw⟩, hwv⟩
  by_cases hh : hitsTarget j k
  · rw [if_pos hh] at hzA
    rcases hzA with ⟨t, ht, rfl⟩
    obtain ⟨a, haF, b, hbF, hab, htab, hsub, hoc1, hoc2⟩ :=
      finite_diff_component_Icc (rayEnd_pos k) (rayVtx_finite j k)
        (zero_mem_rayVtx j k) (rayEnd_mem_rayVtx hn j k hh) ht
    have hocA := image_open_closed_on_ray j k hsub hoc1 hoc2
    have hAeq : rayMap j k '' (Set.Icc 0 (rayEnd k) \ rayVtx j k) = trace j k \ vertices n := by
      rw [trace_diff_eq_image hn j k, if_pos hh]
    rw [hAeq] at hocA
    have hUA : rayMap j k '' Set.Ioo a b ⊆ trace j k \ vertices n := by
      rw [← hAeq]
      exact Set.image_mono hsub
    have hUconn : IsPreconnected (rayMap j k '' Set.Ioo a b) :=
      isPreconnected_Ioo.image _ (rayMap_isometry j k).continuous.continuousOn
    have hcc := mem_rayEdges_clopen_piece hAs hclA.1 hclA.2 hUA hUconn hocA.1 hocA.2
      ⟨t, htab, rfl⟩
    left
    exact ⟨j, k, a, b, haF, hbF, hab, hcc⟩
  · rw [if_neg hh] at hzA
    rcases hzA with ⟨t, ht, rfl⟩
    have hAeq : rayMap j k '' (Set.Ici 0 \ rayVtx j k) = trace j k \ vertices n := by
      rw [trace_diff_eq_image hn j k, if_neg hh]
    rcases finite_diff_component_Ici (rayVtx_finite j k) (zero_mem_rayVtx j k) ht with
      ⟨a, haF, b, hbF, hab, htab, hsub, hoc1, hoc2⟩ | ⟨htM, hsub, hoc1, hoc2⟩
    · have hocA := image_open_closed_on_ray j k hsub hoc1 hoc2
      rw [hAeq] at hocA
      have hUA : rayMap j k '' Set.Ioo a b ⊆ trace j k \ vertices n := by
        rw [← hAeq]
        exact Set.image_mono hsub
      have hUconn : IsPreconnected (rayMap j k '' Set.Ioo a b) :=
        isPreconnected_Ioo.image _ (rayMap_isometry j k).continuous.continuousOn
      have hcc := mem_rayEdges_clopen_piece hAs hclA.1 hclA.2 hUA hUconn hocA.1 hocA.2
        ⟨t, htab, rfl⟩
      left
      exact ⟨j, k, a, b, haF, hbF, hab, hcc⟩
    · have hocA := image_open_closed_on_ray j k hsub hoc1 hoc2
      rw [hAeq] at hocA
      have hUA : unboundedTail j k ⊆ trace j k \ vertices n := by
        rw [← hAeq]
        exact Set.image_mono hsub
      have hUconn : IsPreconnected (unboundedTail j k) :=
        isPreconnected_Ioi.image _ (rayMap_isometry j k).continuous.continuousOn
      have hcc := mem_rayEdges_clopen_piece hAs hclA.1 hclA.2 hUA hUconn hocA.1 hocA.2
        ⟨t, htM, rfl⟩
      right
      exact ⟨j, k, hh, hcc⟩

private lemma trace_not_hits_inj {n : ℕ} (hn : 0 < n) {j j' : Fin 4} {k k' : Fin n}
    (hh : ¬ hitsTarget j k) (ht : trace j k = trace j' k') : (j, k) = (j', k') := by
  have hF := rayVtx_finite j k
  let M := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx j k⟩)
  let z := rayMap j k (M + 1)
  have hz_mem : z ∈ trace j k \ vertices n := by
    rw [trace_diff_eq_image hn j k, if_neg hh]
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_Ici]
    have hM0 : 0 ≤ M := Finset.le_max' _ 0 (hF.mem_toFinset.mpr (zero_mem_rayVtx j k))
    refine ⟨M + 1, ⟨by linarith, fun hmem => ?_⟩, rfl⟩
    have hle : M + 1 ≤ M := Finset.le_max' _ (M + 1) (hF.mem_toFinset.mpr hmem)
    linarith
  have hz1 : z ∈ trace j k := hz_mem.1
  have hz2 : z ∈ trace j' k' := ht ▸ hz1
  rcases hz1 with ⟨t, ht0, hzt, hav1⟩
  rcases hz2 with ⟨t', ht'0, hzt', hav2⟩
  have hc : cross (direction j k) (direction j' k') = 0 := by
    by_contra hne
    exact hz_mem.2 (Set.mem_union_right _ ⟨j, j', k, k', ⟨t, ht0, hzt, hav1⟩, ⟨t', ht'0, hzt', hav2⟩, hne⟩)
  rcases cross_zero_dir_cases j j' k k' hc with hdir | hdir
  · have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | h
      · exact False.elim (hz_mem.2 (Set.mem_union_left _ ⟨j, by simpa using hzt.symm⟩))
      · exact h
    have ht'_pos : 0 < t' := by
      rcases eq_or_lt_of_le ht'0 with rfl | h
      · exact False.elim (hz_mem.2 (Set.mem_union_left _ ⟨j', by simpa using hzt'.symm⟩))
      · exact h
    have hzz' : source j + (t : ℂ) * direction j k = source j' + (t' : ℂ) * direction j' k' :=
      hzt.symm.trans hzt'
    rw [hdir] at hzz'
    rcases lt_trichotomy t t' with hlt | rfl | hgt
    · have hjne : j' ≠ j := by
        intro hjj'
        have hzz'' : source j + (t : ℂ) * direction j k = source j + (t' : ℂ) * direction j k := by
          simpa [hjj'] using hzz'
        have : ((t' - t : ℝ) : ℂ) * direction j k = 0 := by
          push_cast
          linear_combination -hzz''
        rcases mul_eq_zero.mp this with h | h
        · have : t' - t = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav2 j (t' - t) hjne.symm (by linarith) (by linarith) ?_
      rw [hdir]; push_cast; linear_combination -hzz'
    · have hs : source j = source j' := by linear_combination hzz'
      obtain rfl := source_inj hs
      obtain rfl := direction_inj hn j hdir.symm
      rfl
    · have hjne : j ≠ j' := by
        rintro rfl
        have : ((t - t' : ℝ) : ℂ) * direction j k = 0 := by
          push_cast
          linear_combination hzz'
        rcases mul_eq_zero.mp this with h | h
        · have : t - t' = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav1 j' (t - t') hjne.symm (by linarith) (by linarith) ?_
      push_cast; linear_combination hzz'
  · exfalso
    have hzz' : source j + (t : ℂ) * direction j k = source j' + (t' : ℂ) * direction j' k' :=
      hzt.symm.trans hzt'
    have hjne : j ≠ j' := by
      rintro rfl
      have h0 : ((t + t' : ℝ) : ℂ) * direction j k = 0 := by
        rw [hdir] at hzz'
        push_cast
        linear_combination hzz'
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht0 with rfl | h
        · exact False.elim (hz_mem.2 (Set.mem_union_left _ ⟨j, by simpa using hzt.symm⟩))
        · exact h
      rcases mul_eq_zero.mp h0 with h | h
      · have : t + t' = 0 := by exact_mod_cast h
        linarith
      · exact direction_ne_zero j k h
    have hend : source j + ((t + t' : ℝ) : ℂ) * direction j k = source j' := by
      rw [hdir] at hzz'
      push_cast
      linear_combination hzz'
    have hhit := (hit_iff hn j j' hjne.symm k (t + t') (by
      rcases eq_or_lt_of_le ht0 with rfl | h
      · exact False.elim (hz_mem.2 (Set.mem_union_left _ ⟨j, by simpa using hzt.symm⟩))
      · linarith)).mp hend
    rcases hhit with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩
    · exact hh (Or.inl h2)
    · exact hh (Or.inr (Or.inl h3))
    · exact hh (Or.inr (Or.inr h5))

theorem main_proof : OMA.R_oeis_a338423_R1.H1 := by
  intro n hn3 hn642
  have hn : 0 < n := by omega
  constructor
  · have hbound : rayEdges n ⊆
        (⋃ p : Fin 4 × Fin n,
          (fun q : ℝ × ℝ => rayMap p.1 p.2 '' Set.Ioo q.1 q.2) '' (rayVtx p.1 p.2 ×ˢ rayVtx p.1 p.2)) ∪
        Set.range (fun p : Fin 4 × Fin n => unboundedTail p.1 p.2) := by
      intro e he
      rcases rayEdges_component_cases hn he with ⟨j, k, a, b, ha, hb, _, rfl⟩ | ⟨j, k, _, rfl⟩
      · left
        refine Set.mem_iUnion.mpr ⟨(j, k), ⟨(a, b), ⟨ha, hb⟩, rfl⟩⟩
      · right
        exact ⟨(j, k), rfl⟩
    refine Set.Finite.subset (Set.Finite.union ?_ (Set.finite_range _)) hbound
    refine Set.finite_iUnion fun p => ?_
    exact ((rayVtx_finite p.1 p.2).prod (rayVtx_finite p.1 p.2)).image _
  · let good : Finset (Fin 4 × Fin n) :=
      Finset.univ.filter fun p => ¬ (2 * p.2.val = n ∨ 8 * p.2.val = 3 * n ∨ 8 * p.2.val = 5 * n)
    let U : Set (Set ℂ) := {e ∈ rayEdges n | ¬ Bornology.IsBounded e}
    have hU_eq : U = (fun p : Fin 4 × Fin n => unboundedTail p.1 p.2) '' (good : Set (Fin 4 × Fin n)) := by
      ext e
      simp only [U, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, good, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he, hnb⟩
        rcases rayEdges_component_cases hn he with ⟨j, k, a, b, _, _, _, rfl⟩ | ⟨j, k, hh, rfl⟩
        · exact False.elim (hnb (isBounded_rayMap_Ioo j k a b))
        · exact ⟨(j, k), hh, rfl⟩
      · rintro ⟨⟨j, k⟩, hh, rfl⟩
        exact unboundedTail_mem hn j k hh
    have hinj : Set.InjOn (fun p : Fin 4 × Fin n => unboundedTail p.1 p.2) (good : Set (Fin 4 × Fin n)) := by
      intro p hp q hq heq
      simp only [Finset.mem_coe, good, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hF := rayVtx_finite p.1 p.2
      let M := hF.toFinset.max' (hF.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx p.1 p.2⟩)
      have hM0 : 0 ≤ M := Finset.le_max' _ 0 (hF.mem_toFinset.mpr (zero_mem_rayVtx p.1 p.2))
      let z := rayMap p.1 p.2 (M + 1)
      have hzU : z ∈ unboundedTail p.1 p.2 := ⟨M + 1, lt_add_one M, rfl⟩
      have hz_diff_p : z ∈ trace p.1 p.2 \ vertices n := by
        rw [trace_diff_eq_image hn p.1 p.2, if_neg (show ¬ hitsTarget p.1 p.2 from hp)]
        refine ⟨M + 1, ⟨add_nonneg hM0 zero_le_one, fun hm => ?_⟩, rfl⟩
        exact absurd (Finset.le_max' _ (M + 1) (hF.mem_toFinset.mpr hm)) (not_le_of_gt (lt_add_one M))
      have hz_in_q : z ∈ unboundedTail q.1 q.2 := by simpa [heq] using hzU
      rcases hz_in_q with ⟨t', ht', hzt'⟩
      have hFq := rayVtx_finite q.1 q.2
      have hz_diff_q : z ∈ trace q.1 q.2 := by
        have hM'0 : 0 ≤ hFq.toFinset.max' (hFq.toFinset_nonempty.mpr ⟨0, zero_mem_rayVtx q.1 q.2⟩) :=
          Finset.le_max' _ 0 (hFq.mem_toFinset.mpr (zero_mem_rayVtx q.1 q.2))
        have htrace_q : trace q.1 q.2 = rayMap q.1 q.2 '' Set.Ici 0 :=
          trace_eq_of_not_hits hn q.1 q.2 hq
        rw [htrace_q]
        exact ⟨t', hM'0.trans (le_of_lt ht'), hzt'⟩
      have htr := trace_eq_of_inter_nonvertex hn p.1 q.1 p.2 q.2 hz_diff_p.1 hz_diff_p.2 hz_diff_q
      exact trace_not_hits_inj hn hp htr
    change (U.ncard : ℤ) = _
    rw [hU_eq, hinj.ncard_image, Set.ncard_coe_finset]
    have hcount : (good.card : ℤ) =
        4 * (n : ℤ) - (if n % 2 = 0 then 4 else 0) - (if n % 8 = 0 then 8 else 0) := by
      let row : Finset (Fin n) :=
        Finset.univ.filter fun k => ¬ (2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n)
      have hgood_prod : good = Finset.univ ×ˢ row := by
        ext ⟨j, k⟩
        simp [good, row]
      rw [hgood_prod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      let bad : Finset (Fin n) :=
        Finset.univ.filter fun k => 2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n
      have hrow_card : row.card + bad.card = n := by
        have hdisj : Disjoint row bad := Finset.disjoint_filter.mpr fun k _ h1 h2 => h1 h2
        have hun : row ∪ bad = Finset.univ := by
          ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            row, bad]
          exact (Classical.em _).symm
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
      let b2 : Finset (Fin n) := Finset.univ.filter fun k => 2 * k.val = n
      let b3 : Finset (Fin n) := Finset.univ.filter fun k => 8 * k.val = 3 * n
      let b5 : Finset (Fin n) := Finset.univ.filter fun k => 8 * k.val = 5 * n
      have hbad_eq : bad = b2 ∪ (b3 ∪ b5) := by
        ext k; simp [bad, b2, b3, b5]
      have hd23 : Disjoint b2 (b3 ∪ b5) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [b2, b3, b5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        rcases hk2 with h | h <;> omega
      have hd35 : Disjoint b3 b5 := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [b3, b5, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        omega
      have hb2 : b2.card = if n % 2 = 0 then 1 else 0 := by
        split_ifs with h
        · have hk : ∃ k : Fin n, b2 = {k} := by
            refine ⟨⟨n / 2, by omega⟩, ?_⟩
            ext x; simp only [b2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rcases hk with ⟨k, hk⟩
          rw [hk, Finset.card_singleton]
        · have hk : b2 = ∅ := by
            ext x; simp only [b2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hk, Finset.card_empty]
      have hb3 : b3.card = if n % 8 = 0 then 1 else 0 := by
        split_ifs with h
        · have hk : ∃ k : Fin n, b3 = {k} := by
            refine ⟨⟨3 * n / 8, by omega⟩, ?_⟩
            ext x; simp only [b3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rcases hk with ⟨k, hk⟩
          rw [hk, Finset.card_singleton]
        · have hk : b3 = ∅ := by
            ext x; simp only [b3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hk, Finset.card_empty]
      have hb5 : b5.card = if n % 8 = 0 then 1 else 0 := by
        split_ifs with h
        · have hk : ∃ k : Fin n, b5 = {k} := by
            refine ⟨⟨5 * n / 8, by omega⟩, ?_⟩
            ext x; simp only [b5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          rcases hk with ⟨k, hk⟩
          rw [hk, Finset.card_singleton]
        · have hk : b5 = ∅ := by
            ext x; simp only [b5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [hk, Finset.card_empty]
      have hbad_card : bad.card = (if n % 2 = 0 then 1 else 0) + (if n % 8 = 0 then 2 else 0) := by
        rw [hbad_eq, Finset.card_union_of_disjoint hd23, Finset.card_union_of_disjoint hd35,
          hb2, hb3, hb5]
        split_ifs <;> omega
      have hbad_le : bad.card ≤ n := by omega
      have hrow_z : (row.card : ℤ) = (n : ℤ) - (if n % 2 = 0 then 1 else 0) - (if n % 8 = 0 then 2 else 0) := by
        split_ifs at hbad_card ⊢ <;> omega
      push_cast
      rw [hrow_z]
      split_ifs <;> ring
    exact hcount

end OMA.P_oeis_a338423_R1_H1

theorem OMA.stepSolution_oeis_a338423_R1_H1 : OMA.R_oeis_a338423_R1.H1 :=
  OMA.P_oeis_a338423_R1_H1.main_proof

-- Step proof (proverF2r for @YevhenDiachenko0): the copied root proof gives the total edge count
-- (ray edges plus outer sides), the copied step H1 gives the number of unbounded ray edges, and
-- the reduction's `edge_sum` splits the total, so the ray-edge count is the difference.
open OMA.S_oeis_a338423 in
theorem OMA.solution : OMA.R_oeis_a338423_R1.H2 := by
  intro n lo hi
  obtain ⟨hf, hs⟩ := OMA.stepSolution_oeis_a338423_R1_H1 n lo hi
  have hm := OMA.rootSolution_oeis_a338423 n lo hi
  dsimp only at hm ⊢
  unfold conjecturedEdgeFormula at hm
  rw [OMA.R_oeis_a338423_R1.edge_sum hf, Nat.cast_add, hs] at hm
  split_ifs at hm ⊢ <;> dsimp only at hm <;> try omega
  all_goals
    have hr : n%48=0 ∨ n%48=8 ∨ n%48=16 ∨ n%48=24 ∨ n%48=32 ∨ n%48=40 := by omega
    rcases hr with h | h | h | h | h | h <;> simp [h] at hm ⊢ <;> linarith
