import OMAReductions.R_mo_10885_R1
import Mathlib

-- Step mo-10885.R1.H1: projection of the merged root proof proofs/mo-10885.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_mo_10885.
/-! Proof of mo-10885 (exponential integral of the metric cone). Integral side (wBH): layer cake,
cone scaling and the Gamma integral give m! vol(P) / r^m (exp_side); the m-th forward difference of
a degree-m polynomial is m! times its top coefficient (fd_poly); the vertices of the truncated cone
have denominators at most m! (vertex_denom), so D * Pc is a lattice polytope. Lattice side (wBJ):
Ehrhart theorem for full-dimensional lattice polytopes (ehrhart), via a regular subdivision of the
homogenized cone into simplicial cells (cover, uniq), half-open cells along a generic direction
(partition), lattice points of a half-open cell = parallelepiped points times stars and bars
(decomp, cell_count, fiber_card, poly_h), and the top coefficient as the limit of counts / t^d
(count_limit, poly_limit). -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Pointwise

noncomputable section
namespace OMA.P_mo_10885
open OMA.S_mo_10885

variable {n : ℕ}

/-- homogenized space: coordinate `none` is the height -/
abbrev E (κ : Type*) := Option κ → ℝ

section tri
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (w : ι → E κ)

/-- `S` indexes a basis of `E κ` -/
def IsB (S : Finset ι) : Prop := LinearIndepOn ℝ w (S : Set ι) ∧ S.card = Fintype.card κ + 1

lemma sum_set_coe {M : Type*} [AddCommMonoid M] (S : Finset ι) (f : ι → M) :
    ∑ i : (S : Set ι), f i = ∑ i ∈ S, f i :=
  Finset.sum_coe_sort S f

lemma isB_card' {S : Finset ι} (h : IsB w S) :
    Fintype.card (S : Set ι) = Module.finrank ℝ (E κ) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, ← h.2]
  simp

def bas {S : Finset ι} (h : IsB w S) : Module.Basis (S : Set ι) ℝ (E κ) :=
  basisOfLinearIndependentOfCardEqFinrank' (fun i : (S : Set ι) => w i) h.1 (isB_card' w h)

open Classical in
/-- coordinates of `p` in the basis `S` (zero off `S`) -/
def co (S : Finset ι) (p : E κ) (i : ι) : ℝ :=
  if h : IsB w S ∧ i ∈ S then (bas w h.1).repr p ⟨i, h.2⟩ else 0

lemma co_out {S : Finset ι} {p : E κ} {i : ι} (hi : i ∉ S) : co w S p i = 0 := by
  simp [co, hi]

lemma co_sum {S : Finset ι} (h : IsB w S) (p : E κ) :
    ∑ i ∈ S, co w S p i • w i = p := by
  have hb : ∀ i : (S : Set ι), (bas w h) i = w i := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' (K := ℝ)
      (fun i : (S : Set ι) => w i) h.1 (isB_card' w h)) i
  conv_rhs => rw [← (bas w h).sum_repr p]
  rw [← sum_set_coe]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ι) ∈ S := i.2
  rw [hb]
  simp only [co, dif_pos (And.intro h hi)]
  try rfl

lemma co_eq {S : Finset ι} (h : IsB w S) {p : E κ} {c : ι → ℝ}
    (hc : ∑ i ∈ S, c i • w i = p) : ∀ i ∈ S, co w S p i = c i := by
  have h0 : ∑ i ∈ S, (co w S p i - c i) • w i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, co_sum w h, hc, sub_self]
  intro i hi
  have := linearIndepOn_finset_iff.mp h.1 _ h0 i hi
  linarith

lemma co_lin {S : Finset ι} (h : IsB w S) (T : Finset ι) (a : ι → ℝ) (i : ι) :
    co w S (∑ k ∈ T, a k • w k) i = ∑ k ∈ T, a k * co w S (w k) i := by
  by_cases hi : i ∈ S
  · refine co_eq w h (c := fun i => ∑ k ∈ T, a k * co w S (w k) i) ?_ i hi
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, co_sum w h]
  · simp [co_out w hi]

lemma co_add_smul {S : Finset ι} (h : IsB w S) (p q : E κ) (a : ℝ) (i : ι) :
    co w S (p + a • q) i = co w S p i + a * co w S q i := by
  by_cases hi : i ∈ S
  · refine co_eq w h (c := fun i => co w S p i + a * co w S q i) ?_ i hi
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, co_sum w h]
  · simp [co_out w hi]

lemma co_self {S : Finset ι} (h : IsB w S) {j : ι} (hj : j ∈ S) (i : ι) :
    co w S (w j) i = if i = j then 1 else 0 := by
  by_cases hi : i ∈ S
  · refine co_eq w h (c := fun i => if i = j then 1 else 0) ?_ i hi
    simp [hj]
  · have : i ≠ j := fun e => hi (e ▸ hj)
    simp [co_out w hi, this]

lemma co_sum_height (hw1 : ∀ i, w i none = 1) {S : Finset ι} (h : IsB w S) (p : E κ) :
    ∑ i ∈ S, co w S p i = p none := by
  have := congrFun (co_sum w h p) none
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw1, mul_one] at this
  exact this

/-- the cone over the points -/
def InK (p : E κ) : Prop := ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • w i = p

/-- `p` lies in the simplicial cone of `S` -/
def InC (S : Finset ι) (p : E κ) : Prop := ∀ i ∈ S, 0 ≤ co w S p i

/-- Carathéodory for cones, with extension to a basis -/
lemma carath (hspan : Submodule.span ℝ (Set.range w) = ⊤) {p : E κ} (hp : InK w p) :
    ∃ S, IsB w S ∧ InC w S p := by
  classical
  obtain ⟨T, hT, hmin⟩ : ∃ T : Finset ι,
      (∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i ∈ T, c i • w i = p) ∧
      ∀ T' : Finset ι, (∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i ∈ T', c i • w i = p) →
        T.card ≤ T'.card := by
    have hne : (Finset.univ.filter fun T : Finset ι =>
        ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i ∈ T, c i • w i = p).Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    obtain ⟨T, hT, hTmin⟩ := Finset.exists_min_image _ Finset.card hne
    exact ⟨T, (Finset.mem_filter.mp hT).2, fun T' hT' => hTmin T' (by simpa using hT')⟩
  obtain ⟨c, hc0, hcT⟩ := hT
  have hli : LinearIndepOn ℝ w (T : Set ι) := by
    by_contra hnot
    obtain ⟨g0, hg00, i1, hi1, hg1⟩ := not_linearIndepOn_finset_iff.mp hnot
    obtain ⟨g, hg0, hpos⟩ : ∃ g : ι → ℝ, ∑ i ∈ T, g i • w i = 0 ∧ ∃ i ∈ T, 0 < g i := by
      rcases lt_or_gt_of_ne hg1 with h | h
      · refine ⟨fun i => - g0 i, ?_, i1, hi1, by linarith⟩
        simp [neg_smul, Finset.sum_neg_distrib, hg00]
      · exact ⟨g0, hg00, i1, hi1, h⟩
    set P := T.filter fun i => 0 < g i with hP
    have hPne : P.Nonempty := by
      obtain ⟨i, hi, h⟩ := hpos; exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
    obtain ⟨i0, hi0P, hi0min⟩ := Finset.exists_min_image P (fun i => c i / g i) hPne
    obtain ⟨hi0T, hgi0⟩ := Finset.mem_filter.mp hi0P
    set θ := c i0 / g i0 with hθdef
    have hθ : 0 ≤ θ := div_nonneg (hc0 i0) hgi0.le
    have hc' : ∀ i ∈ T, 0 ≤ c i - θ * g i := by
      intro i hi
      by_cases hgi : 0 < g i
      · have := hi0min i (Finset.mem_filter.mpr ⟨hi, hgi⟩)
        rw [le_div_iff₀ hgi] at this
        linarith
      · push Not at hgi
        nlinarith [hc0 i]
    set c' : ι → ℝ := fun i => if i ∈ T then c i - θ * g i else 0 with hc'def
    have hc'0 : ∀ i, 0 ≤ c' i := by
      intro i; simp only [hc'def]; split_ifs with h
      · exact hc' i h
      · exact le_rfl
    have hc'i0 : c' i0 = 0 := by
      simp only [hc'def, if_pos hi0T, hθdef]
      field_simp
      ring
    have hsumT : ∑ i ∈ T, c' i • w i = p := by
      rw [← hcT]
      have : ∑ i ∈ T, c' i • w i = ∑ i ∈ T, (c i - θ * g i) • w i :=
        Finset.sum_congr rfl fun i hi => by simp [hc'def, hi]
      rw [this]
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hg0, smul_zero,
        sub_zero]
    have hsumE : ∑ i ∈ T.erase i0, c' i • w i = p := by
      rw [← hsumT, ← Finset.add_sum_erase T _ hi0T, hc'i0, zero_smul, zero_add]
    have := hmin (T.erase i0) ⟨c', hc'0, hsumE⟩
    rw [Finset.card_erase_of_mem hi0T] at this
    have : 0 < T.card := Finset.card_pos.mpr ⟨i0, hi0T⟩
    omega
  obtain ⟨b, -, hTb, hspanb, hlib⟩ := exists_linearIndepOn_extension hli (Set.subset_univ _)
  set S : Finset ι := Finset.univ.filter fun i => i ∈ b with hSdef
  have hSb : (S : Set ι) = b := by ext i; simp [hSdef]
  have hliS : LinearIndepOn ℝ w (S : Set ι) := by rw [hSb]; exact hlib
  have hspanS : Submodule.span ℝ (w '' (S : Set ι)) = ⊤ := by
    rw [hSb, eq_top_iff, ← hspan]
    refine Submodule.span_le.mpr ?_
    rw [← Set.image_univ]
    exact hspanb
  have hcard : S.card = Fintype.card κ + 1 := by
    have h1 := finrank_span_eq_card (R := ℝ) hliS
    have h2 : Set.range (fun i : (S : Set ι) => w i) = w '' (S : Set ι) := by
      ext x; simp
    rw [h2, hspanS, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h1
    rw [h1]; simp
  have hB : IsB w S := ⟨hliS, hcard⟩
  refine ⟨S, hB, fun i hi => ?_⟩
  have hTS : T ⊆ S := by
    intro i hi; simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hTb (Finset.mem_coe.mpr hi)
  set c'' : ι → ℝ := fun i => if i ∈ T then c i else 0 with hc''
  have hrep : ∑ i ∈ S, c'' i • w i = p := by
    rw [← hcT, ← Finset.sum_subset hTS]
    · exact Finset.sum_congr rfl fun i hi => by simp [hc'', hi]
    · intro i _ hi; simp [hc'', hi]
  rw [co_eq w hB hrep i hi]
  simp only [hc'']; split_ifs
  · exact hc0 i
  · exact le_rfl

variable (ω : ι → ℝ)

/-- the affine interpolation of the heights on `S`, evaluated at `p` -/
def phi (S : Finset ι) (p : E κ) : ℝ := ∑ i ∈ S, co w S p i * ω i

/-- a cell of the regular subdivision -/
def Cell (S : Finset ι) : Prop := IsB w S ∧ ∀ j ∉ S, phi w ω S (w j) < ω j

/-- generic heights -/
def GenW : Prop := ∀ S, IsB w S → ∀ j ∉ S, phi w ω S (w j) ≠ ω j

/-- generic point -/
def Gen (p : E κ) : Prop := ∀ S, IsB w S → ∀ i ∈ S, co w S p i ≠ 0

lemma phi_lin {S : Finset ι} (h : IsB w S) (T : Finset ι) (a : ι → ℝ) :
    phi w ω S (∑ k ∈ T, a k • w k) = ∑ k ∈ T, a k * phi w ω S (w k) := by
  unfold phi
  simp_rw [co_lin w h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

lemma phi_self {S : Finset ι} (h : IsB w S) {j : ι} (hj : j ∈ S) : phi w ω S (w j) = ω j := by
  unfold phi
  simp [co_self w h hj, hj]

lemma phi_le {S : Finset ι} (hS : Cell w ω S) (j : ι) : phi w ω S (w j) ≤ ω j := by
  by_cases hj : j ∈ S
  · rw [phi_self w ω hS.1 hj]
  · exact (hS.2 j hj).le

/-- every generic point of the cone lies in some cell -/
lemma cover (hw1 : ∀ i, w i none = 1) (hspan : Submodule.span ℝ (Set.range w) = ⊤)
    (hω : GenW w ω) {p : E κ} (hp : InK w p) (hg : Gen w p) :
    ∃ S, Cell w ω S ∧ InC w S p := by
  classical
  set B := Finset.univ.filter fun S : Finset ι => IsB w S ∧ InC w S p with hBdef
  have hBne : B.Nonempty := by
    obtain ⟨S, h1, h2⟩ := carath w hspan hp
    exact ⟨S, by simp [hBdef, h1, h2]⟩
  obtain ⟨S, hSB, hSmin⟩ := Finset.exists_min_image B (fun S => phi w ω S p) hBne
  obtain ⟨hSB1, hSB2⟩ := (Finset.mem_filter.mp hSB).2
  refine ⟨S, ⟨hSB1, fun j hj => ?_⟩, hSB2⟩
  by_contra hcon
  have hlt : ω j < phi w ω S (w j) := lt_of_le_of_ne (not_lt.mp hcon) (hω S hSB1 j hj).symm
  set α := co w S (w j) with hαdef
  set lam := co w S p with hlamdef
  have hlam : ∀ i ∈ S, 0 < lam i := fun i hi =>
    lt_of_le_of_ne (hSB2 i hi) (hg S hSB1 i hi).symm
  have hα1 : ∑ i ∈ S, α i = 1 := by
    rw [hαdef, co_sum_height w hw1 hSB1, hw1]
  have hpos : ∃ i ∈ S, 0 < α i := by
    by_contra hneg; push Not at hneg
    have : ∑ i ∈ S, α i ≤ 0 := Finset.sum_nonpos hneg
    linarith
  set P := S.filter fun i => 0 < α i with hPdef
  obtain ⟨i0, hi0P, hi0min⟩ := Finset.exists_min_image P (fun i => lam i / α i)
    (by obtain ⟨i, hi, h⟩ := hpos; exact ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩)
  obtain ⟨hi0S, hαi0⟩ := Finset.mem_filter.mp hi0P
  set θ := lam i0 / α i0 with hθdef
  have hθ : 0 < θ := div_pos (hlam i0 hi0S) hαi0
  have hθα : θ * α i0 = lam i0 := by rw [hθdef]; field_simp
  set S' := insert j (S.erase i0) with hS'def
  have hjS' : j ∉ S.erase i0 := fun h => hj (Finset.mem_of_mem_erase h)
  set c' : ι → ℝ := fun i => if i = j then θ else lam i - θ * α i with hc'def
  have hc'S : ∀ i ∈ S, c' i = lam i - θ * α i := by
    intro i hi
    have : i ≠ j := fun e => hj (e ▸ hi)
    simp [hc'def, this]
  have hc'nn : ∀ i ∈ S', 0 ≤ c' i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [hc'def, hθ.le]
    · have hiS := Finset.mem_of_mem_erase hi
      rw [hc'S i hiS]
      by_cases hai : 0 < α i
      · have := hi0min i (Finset.mem_filter.mpr ⟨hiS, hai⟩)
        rw [le_div_iff₀ hai] at this
        linarith
      · push Not at hai
        nlinarith [hlam i hiS]
  have hsumS : ∑ i ∈ S, (lam i - θ * α i) • w i = p - θ • w j := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hlamdef, hαdef,
      co_sum w hSB1]
  have hzero : lam i0 - θ * α i0 = 0 := by rw [hθα]; ring
  have hrep : ∑ i ∈ S', c' i • w i = p := by
    rw [hS'def, Finset.sum_insert hjS']
    have h1 : ∑ i ∈ S.erase i0, c' i • w i = ∑ i ∈ S.erase i0, (lam i - θ * α i) • w i :=
      Finset.sum_congr rfl fun i hi => by rw [hc'S i (Finset.mem_of_mem_erase hi)]
    have h2 : ∑ i ∈ S.erase i0, (lam i - θ * α i) • w i = p - θ • w j := by
      rw [← hsumS, ← Finset.add_sum_erase S _ hi0S, hzero, zero_smul, zero_add]
    rw [h1, h2]
    simp [hc'def]
  have hcard' : S'.card = S.card := by
    rw [hS'def, Finset.card_insert_of_notMem hjS', Finset.card_erase_of_mem hi0S]
    have : 0 < S.card := Finset.card_pos.mpr ⟨i0, hi0S⟩
    omega
  have hli' : LinearIndepOn ℝ w (S' : Set ι) := by
    rw [linearIndepOn_finset_iff]
    intro f hf
    rw [hS'def, Finset.sum_insert hjS'] at hf
    set g : ι → ℝ := fun i => f j * α i + (if i = i0 then 0 else f i) with hgdef
    have hg0 : ∑ i ∈ S, g i • w i = 0 := by
      have e1 : ∑ i ∈ S, g i • w i = f j • ∑ i ∈ S, α i • w i +
          ∑ i ∈ S, (if i = i0 then 0 else f i) • w i := by
        simp only [hgdef, add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
      have e2 : ∑ i ∈ S, (if i = i0 then (0:ℝ) else f i) • w i = ∑ i ∈ S.erase i0, f i • w i := by
        rw [← Finset.add_sum_erase S _ hi0S, if_pos rfl, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
      rw [e1, e2, hαdef, co_sum w hSB1]
      exact hf
    have hgi := linearIndepOn_finset_iff.mp hSB1.1 g hg0
    have hfj : f j = 0 := by
      have h0 : f j * α i0 = 0 := by simpa [hgdef] using hgi i0 hi0S
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h hαi0.ne'
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hfj
    · have := hgi i (Finset.mem_of_mem_erase hi)
      simp only [hgdef, hfj, zero_mul, zero_add, if_neg (Finset.ne_of_mem_erase hi)] at this
      exact this
  have hB' : IsB w S' := ⟨hli', by rw [hcard', hSB1.2]⟩
  have hco' : ∀ i ∈ S', co w S' p i = c' i := co_eq w hB' hrep
  have hInC' : InC w S' p := fun i hi => by rw [hco' i hi]; exact hc'nn i hi
  have hphi' : phi w ω S' p = θ * ω j + phi w ω S p - θ * phi w ω S (w j) := by
    unfold phi
    rw [Finset.sum_congr rfl fun i hi => by rw [hco' i hi], hS'def, Finset.sum_insert hjS']
    have h1 : ∑ i ∈ S.erase i0, c' i * ω i = ∑ i ∈ S.erase i0, (lam i - θ * α i) * ω i :=
      Finset.sum_congr rfl fun i hi => by rw [hc'S i (Finset.mem_of_mem_erase hi)]
    have h2 : ∑ i ∈ S, (lam i - θ * α i) * ω i = ∑ i ∈ S.erase i0, (lam i - θ * α i) * ω i := by
      rw [← Finset.add_sum_erase S _ hi0S, hzero, zero_mul, zero_add]
    rw [h1, ← h2]
    simp only [hc'def, if_pos rfl, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      hlamdef, hαdef]
    ring
  have hmem : S' ∈ B := by simp [hBdef, hB', hInC']
  have := hSmin S' hmem
  rw [hphi'] at this
  have := mul_pos hθ (sub_pos.mpr hlt)
  nlinarith

/-- a generic point lies in at most one cell -/
lemma uniq {S S' : Finset ι} (hS : Cell w ω S) (hS' : Cell w ω S') {p : E κ} (hg : Gen w p)
    (h1 : InC w S p) (h2 : InC w S' p) : S = S' := by
  have key : ∀ {A B : Finset ι}, Cell w ω A → Cell w ω B → InC w B p →
      phi w ω A p = ∑ i ∈ B, co w B p i * phi w ω A (w i) := by
    intro A B hA hB _
    conv_lhs => rw [← co_sum w hB.1 p]
    rw [phi_lin w ω hA.1]
  have hle : ∀ {A B : Finset ι}, Cell w ω A → Cell w ω B → InC w B p →
      phi w ω A p ≤ phi w ω B p := by
    intro A B hA hB hBp
    rw [key hA hB hBp]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (phi_le w ω hA i) (hBp i hi)
  have heq : phi w ω S p = phi w ω S' p := le_antisymm (hle hS hS' h2) (hle hS' hS h1)
  have hz : ∑ i ∈ S', co w S' p i * (ω i - phi w ω S (w i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← key hS hS' h2]
    unfold phi at heq ⊢
    linarith
  have hnn : ∀ i ∈ S', 0 ≤ co w S' p i * (ω i - phi w ω S (w i)) := fun i hi =>
    mul_nonneg (h2 i hi) (sub_nonneg.mpr (phi_le w ω hS i))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
  have hsub : S' ⊆ S := by
    intro i hi
    by_contra hiS
    have hpos : 0 < co w S' p i := lt_of_le_of_ne (h2 i hi) (hg S' hS'.1 i hi).symm
    have hpos2 : 0 < ω i - phi w ω S (w i) := sub_pos.mpr (hS.2 i hiS)
    have := hall i hi
    have := mul_pos hpos hpos2
    linarith
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hS.1.2, hS'.1.2])).symm


/-- half-open version of the cone of `S`, with facets removed according to the point `q` -/
def HO (q : E κ) (S : Finset ι) (p : E κ) : Prop :=
  ∀ i ∈ S, 0 ≤ co w S p i ∧ (co w S p i = 0 → 0 < co w S q i)

lemma ev_coord {a b : ℝ} (hb : b ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (0 ≤ a + ε * b ↔ (0 ≤ a ∧ (a = 0 → 0 < b))) := by
  have hT : Tendsto (fun ε : ℝ => a + ε * b) (𝓝[>] 0) (𝓝 a) := by
    have := ((by fun_prop : Continuous fun ε : ℝ => a + ε * b).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  rcases lt_trichotomy a 0 with ha | ha | ha
  · filter_upwards [hT.eventually (gt_mem_nhds ha)] with ε hε
    constructor
    · intro h; linarith
    · rintro ⟨h, _⟩; linarith
  · subst ha
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [zero_add, mul_nonneg_iff_of_pos_left hε]
    constructor
    · intro h; exact ⟨le_rfl, fun _ => lt_of_le_of_ne h (Ne.symm hb)⟩
    · rintro ⟨-, h⟩; exact (h rfl).le
  · filter_upwards [hT.eventually (lt_mem_nhds ha)] with ε hε
    constructor
    · intro _; exact ⟨ha.le, fun h => absurd h ha.ne'⟩
    · intro _; exact hε.le

lemma ev_ne {a b : ℝ} (hb : b ≠ 0) : ∀ᶠ ε in 𝓝[>] (0:ℝ), a + ε * b ≠ 0 := by
  by_cases ha : a = 0
  · subst ha
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [zero_add]; exact mul_ne_zero hε.ne' hb
  · have hT : Tendsto (fun ε : ℝ => a + ε * b) (𝓝[>] 0) (𝓝 a) := by
      have := ((by fun_prop : Continuous fun ε : ℝ => a + ε * b).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact hT.eventually_ne ha

lemma HO_inK {q : E κ} {S : Finset ι} (hS : IsB w S) {p : E κ} (h : HO w q S p) : InK w p := by
  refine ⟨co w S p, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ S
    · exact (h i hi).1
    · rw [co_out w hi]
  · rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by rw [co_out w hi, zero_smul])]
    exact co_sum w hS p

/-- every cone point lies in exactly one half-open cell -/
theorem partition (hw1 : ∀ i, w i none = 1) (hspan : Submodule.span ℝ (Set.range w) = ⊤)
    (hω : GenW w ω) {q : E κ} (hq : InK w q) (hgq : Gen w q) {p : E κ} (hp : InK w p) :
    ∃! S, Cell w ω S ∧ HO w q S p := by
  classical
  set C := Finset.univ.filter fun S => Cell w ω S with hC
  set Bs := Finset.univ.filter fun S => IsB w S with hBs
  have h1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ S ∈ C, (InC w S (p + ε • q) ↔ HO w q S p) := by
    refine (Filter.eventually_all_finset C).mpr fun S hS => ?_
    have hSB : IsB w S := (Finset.mem_filter.mp hS).2.1
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i ∈ S, (0 ≤ co w S p i + ε * co w S q i ↔
        (0 ≤ co w S p i ∧ (co w S p i = 0 → 0 < co w S q i))) :=
      (Filter.eventually_all_finset S).mpr fun i hi => ev_coord (hgq S hSB i hi)
    filter_upwards [this] with ε hε
    unfold InC HO
    simp only [co_add_smul w hSB]
    exact forall₂_congr hε
  have h2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), Gen w (p + ε • q) := by
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ S ∈ Bs, ∀ i ∈ S, co w S p i + ε * co w S q i ≠ 0 :=
      (Filter.eventually_all_finset Bs).mpr fun S hS =>
        (Filter.eventually_all_finset S).mpr fun i hi =>
          ev_ne (hgq S (Finset.mem_filter.mp hS).2 i hi)
    filter_upwards [this] with ε hε
    intro S hS i hi
    rw [co_add_smul w hS]
    exact hε S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩) i hi
  have h3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), InK w (p + ε • q) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨c, hc0, hc⟩ := hp
    obtain ⟨d, hd0, hd⟩ := hq
    refine ⟨fun i => c i + ε * d i, fun i => add_nonneg (hc0 i) (mul_nonneg hε.le (hd0 i)), ?_⟩
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hc, hd]
  obtain ⟨ε, hε1, hε2, hε3⟩ := (h1.and (h2.and h3)).exists
  obtain ⟨S, hS, hSin⟩ := cover w ω hw1 hspan hω hε3 hε2
  have hSC : S ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
  refine ⟨S, ⟨hS, (hε1 S hSC).mp hSin⟩, fun S' hS'' => ?_⟩
  have hS'C : S' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS''.1⟩
  exact uniq w ω hS''.1 hS hε2 ((hε1 S' hS'C).mpr hS''.2) hSin

end tri

section gen

/-- finitely many nonzero linear forms do not vanish at some positive point -/
lemma gen_exists {ι : Type*} [Fintype ι] (F : Finset (ι → ℝ)) (hF : ∀ c ∈ F, c ≠ 0) :
    ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ ∀ c ∈ F, ∑ i, a i * c i ≠ 0 := by
  classical
  let L : (ι → ℝ) → ((ι → ℝ) →ₗ[ℝ] ℝ) := fun c => ∑ i, c i • LinearMap.proj i
  have hL : ∀ c a, L c a = ∑ i, a i * c i := by
    intro c a; simp [L, Finset.sum_apply, mul_comm]
  set N := ⋃ c ∈ (F : Set (ι → ℝ)), (LinearMap.ker (L c) : Set (ι → ℝ)) with hN
  have hnull : MeasureTheory.volume N = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff F.countable_toSet).mpr fun c hc => ?_
    apply MeasureTheory.Measure.addHaar_submodule
    intro htop
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; push Not at h; exact hF c hc (funext h)
    have : (Pi.single i (1:ℝ) : ι → ℝ) ∈ LinearMap.ker (L c) := by rw [htop]; trivial
    rw [LinearMap.mem_ker, hL] at this
    simp [Pi.single_apply] at this
    exact hi this
  set A := Set.pi Set.univ fun _ : ι => Set.Ioo (0:ℝ) 1 with hA
  have hApos : MeasureTheory.volume A ≠ 0 := by
    rw [hA, Real.volume_pi_Ioo]; simp
  have : MeasureTheory.volume (A \ N) ≠ 0 := by
    rwa [MeasureTheory.measure_sdiff_null hnull]
  obtain ⟨a, haA, haN⟩ := MeasureTheory.nonempty_of_measure_ne_zero this
  refine ⟨a, fun i => (haA i (Set.mem_univ i)).1, fun c hc h0 => haN ?_⟩
  rw [hN, Set.mem_iUnion₂]
  exact ⟨c, Finset.mem_coe.mpr hc, by rw [SetLike.mem_coe, LinearMap.mem_ker, hL]; exact h0⟩

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (w : ι → E κ)

lemma exists_genW : ∃ ω : ι → ℝ, GenW w ω := by
  classical
  set P := (Finset.univ : Finset (Finset ι × ι)).filter fun x => IsB w x.1 ∧ x.2 ∉ x.1 with hP
  set F := P.image fun x => fun i => (if i = x.2 then (1:ℝ) else 0) - co w x.1 (w x.2) i with hF
  obtain ⟨ω, -, hω⟩ := gen_exists F (by
    intro c hc
    obtain ⟨⟨S, j⟩, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨_, hj⟩ := (Finset.mem_filter.mp hx).2
    intro h0
    have := congrFun h0 j
    simp [co_out w hj] at this)
  refine ⟨ω, fun S hS j hj heq => hω _ (Finset.mem_image.mpr ⟨(S, j), by simp [hP, hS, hj], rfl⟩) ?_⟩
  have key : ∑ i, ω i * ((if i = j then (1:ℝ) else 0) - co w S (w j) i) =
      ω j - phi w ω S (w j) := by
    rw [Finset.sum_congr rfl (fun i _ => mul_sub _ _ _), Finset.sum_sub_distrib]
    congr 1
    · simp
    · unfold phi
      rw [← Finset.sum_subset (Finset.subset_univ S)
        (fun i _ hi => by rw [co_out w hi, mul_zero])]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only at key ⊢
  rw [key, heq, sub_self]

lemma exists_genq [Nonempty ι] (hw1 : ∀ i, w i none = 1) :
    ∃ q : E κ, InK w q ∧ Gen w q ∧ 0 < q none := by
  classical
  set P := (Finset.univ : Finset (Finset ι × ι)).filter fun x => IsB w x.1 ∧ x.2 ∈ x.1 with hP
  set F := P.image fun x => fun k => co w x.1 (w k) x.2 with hF
  obtain ⟨a, ha, hgen⟩ := gen_exists F (by
    intro c hc
    obtain ⟨⟨S, i⟩, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hS, hi⟩ := (Finset.mem_filter.mp hx).2
    intro h0
    have := congrFun h0 i
    simp [co_self w hS hi] at this)
  refine ⟨∑ k, a k • w k, ⟨a, fun i => (ha i).le, rfl⟩, fun S hS i hi => ?_, ?_⟩
  · rw [co_lin w hS]
    exact hgen _ (Finset.mem_image.mpr ⟨(S, i), by simp [hP, hS, hi], rfl⟩)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw1, mul_one]
    exact Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty

end gen

section count
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- integer vectors as real vectors -/
def castE (y : Option κ → ℤ) : E κ := fun o => (y o : ℝ)

lemma castE_add (a b : Option κ → ℤ) : castE (a + b) = castE a + castE b := by
  ext o; simp [castE]

lemma castE_sum {α : Type*} (T : Finset α) (c : α → ℤ) (f : α → Option κ → ℤ) :
    castE (∑ i ∈ T, c i • f i) = ∑ i ∈ T, (c i : ℝ) • castE (f i) := by
  ext o; simp [castE, Finset.sum_apply]

/-- integer part for the half-open unit interval; `r = true` means the lower end is open -/
def flr (r : Bool) (x : ℝ) : ℤ := if r then ⌈x⌉ - 1 else ⌊x⌋

/-- the half-open unit interval: `(0,1]` if `r`, else `[0,1)` -/
def Ir (r : Bool) (x : ℝ) : Prop := if r then 0 < x ∧ x ≤ 1 else 0 ≤ x ∧ x < 1

lemma flr_spec (r : Bool) (x : ℝ) : Ir r (x - flr r x) := by
  cases r
  · simp only [Ir, flr, Bool.false_eq_true, if_false]
    exact ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  · simp only [Ir, flr, if_true]
    push_cast
    exact ⟨by linarith [Int.ceil_lt_add_one x], by linarith [Int.le_ceil x]⟩

lemma flr_add (r : Bool) {μ : ℝ} (h : Ir r μ) (n : ℤ) : flr r (μ + n) = n := by
  cases r
  · simp only [Ir, Bool.false_eq_true, if_false] at h
    simp only [flr, Bool.false_eq_true, if_false]
    rw [Int.floor_eq_iff]
    constructor <;> linarith [h.1, h.2]
  · simp only [Ir, if_true] at h
    simp only [flr, if_true]
    have : ⌈μ + n⌉ = n + 1 := by
      rw [Int.ceil_eq_iff]; push_cast
      constructor <;> linarith [h.1, h.2]
    rw [this]; ring

lemma flr_nonneg (r : Bool) (x : ℝ) : 0 ≤ flr r x ↔ (if r then 0 < x else 0 ≤ x) := by
  cases r
  · simp [flr, Int.floor_nonneg]
  · simp only [flr, if_true]
    constructor
    · intro h
      exact Int.one_le_ceil_iff.mp (by linarith)
    · intro h
      have := Int.one_le_ceil_iff.mpr h
      linarith

lemma Ir_bounds {r : Bool} {x : ℝ} (h : Ir r x) : 0 ≤ x ∧ x ≤ 1 := by
  cases r
  · simp only [Ir, Bool.false_eq_true, if_false] at h; exact ⟨h.1, h.2.le⟩
  · simp only [Ir, if_true] at h; exact ⟨h.1.le, h.2⟩

variable (w : ι → E κ) (wz : ι → Option κ → ℤ)

lemma co_add_comb {S : Finset ι} (hS : IsB w S) (x : E κ) (c : S → ℝ) {j : ι} (hj : j ∈ S) :
    co w S (x + ∑ i : S, c i • w i) j = co w S x j + c ⟨j, hj⟩ := by
  set c' : ι → ℝ := fun i => if h : i ∈ S then c ⟨i, h⟩ else 0 with hc'
  have hsum : ∑ i : S, c i • w i = ∑ i ∈ S, c' i • w i := by
    rw [← Finset.sum_coe_sort S (fun i => c' i • w i)]
    exact Finset.sum_congr rfl fun i _ => by simp [hc', i.2]
  refine (co_eq w hS (c := fun i => co w S x i + c' i) ?_ j hj).trans (by simp [hc', hj])
  rw [hsum]
  simp only [add_smul, Finset.sum_add_distrib, co_sum w hS]

/-- the half-open parallelepiped of the cell `S` -/
def Bx (q : E κ) (S : Finset ι) (y : Option κ → ℤ) : Prop :=
  ∀ i ∈ S, Ir (decide (co w S q i < 0)) (co w S (castE y) i)

/-- integer parts of the coordinates -/
def fl (q : E κ) (S : Finset ι) (y : Option κ → ℤ) (i : S) : ℤ :=
  flr (decide (co w S q i < 0)) (co w S (castE y) i)

variable (hwz : ∀ i, w i = castE (wz i))
include hwz

lemma co_shift {S : Finset ι} (hS : IsB w S) (y : Option κ → ℤ) (c : S → ℤ) {j : ι}
    (hj : j ∈ S) :
    co w S (castE (y + ∑ i : S, c i • wz i)) j = co w S (castE y) j + c ⟨j, hj⟩ := by
  have : castE (y + ∑ i : S, c i • wz i) = castE y + ∑ i : S, ((c i : ℝ)) • w i := by
    rw [castE_add, castE_sum]; simp_rw [hwz]
  rw [this, co_add_comb w hS _ (fun i => (c i : ℝ)) hj]

lemma co_shift_sub {S : Finset ι} (hS : IsB w S) (y : Option κ → ℤ) (c : S → ℤ) {j : ι}
    (hj : j ∈ S) :
    co w S (castE (y - ∑ i : S, c i • wz i)) j = co w S (castE y) j - c ⟨j, hj⟩ := by
  have e : y - ∑ i : S, c i • wz i = y + ∑ i : S, (fun i => - c i) i • wz i := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [neg_smul]
  rw [e, co_shift w wz hwz hS _ _ hj]
  push_cast; ring

/-- lattice = parallelepiped points × integer coordinates -/
def decomp {q : E κ} {S : Finset ι} (hS : IsB w S) :
    (Option κ → ℤ) ≃ {π : Option κ → ℤ // Bx w q S π} × (S → ℤ) where
  toFun y := (⟨y - ∑ i : S, fl w q S y i • wz i, fun j hj => by
      rw [co_shift_sub w wz hwz hS _ _ hj]
      exact flr_spec _ _⟩, fl w q S y)
  invFun pc := pc.1.1 + ∑ i : S, pc.2 i • wz i
  left_inv y := sub_add_cancel _ _
  right_inv pc := by
    obtain ⟨⟨π, hπ⟩, c⟩ := pc
    have hfl : fl w q S (π + ∑ i : S, c i • wz i) = c := by
      funext j
      simp only [fl]
      rw [co_shift w wz hwz hS π c j.2]
      exact flr_add _ (hπ j j.2) (c j)
    refine Prod.ext (Subtype.ext ?_) hfl
    show π + ∑ i : S, c i • wz i - ∑ i : S, fl w q S (π + ∑ i : S, c i • wz i) i • wz i = π
    rw [hfl, add_sub_cancel_right]

lemma HO_iff_fl {q : E κ} (hgq : Gen w q) {S : Finset ι} (hS : IsB w S) (y : Option κ → ℤ) :
    HO w q S (castE y) ↔ ∀ j : S, 0 ≤ fl w q S y j := by
  constructor
  · intro h j
    obtain ⟨h1, h2⟩ := h j j.2
    unfold fl
    rw [flr_nonneg]
    by_cases hq : co w S q j < 0
    · simp only [hq, decide_true, if_true]
      exact lt_of_le_of_ne h1 (fun h0 => absurd (h2 h0.symm) (not_lt.mpr hq.le))
    · simp only [hq, decide_false, Bool.false_eq_true, if_false]
      exact h1
  · intro h j hj
    have := h ⟨j, hj⟩
    unfold fl at this
    rw [flr_nonneg] at this
    have hne := hgq S hS j hj
    by_cases hq : co w S q j < 0
    · simp only [hq, decide_true, if_true] at this
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
    · simp only [hq, decide_false, Bool.false_eq_true, if_false] at this
      exact ⟨this, fun _ => lt_of_le_of_ne (not_lt.mp hq) hne.symm⟩

omit hwz in
lemma bx_finite {q : E κ} {S : Finset ι} (hS : IsB w S) :
    Set.Finite {π : Option κ → ℤ | Bx w q S π} := by
  set M : Option κ → ℤ := fun o => ⌈∑ i ∈ S, |w i o|⌉ with hM
  refine (Set.finite_Icc (-M) M).subset fun π hπ => ?_
  have hb : ∀ o, |(π o : ℝ)| ≤ ∑ i ∈ S, |w i o| := by
    intro o
    have h1 : (π o : ℝ) = ∑ i ∈ S, co w S (castE π) i * w i o := by
      have := congrFun (co_sum w hS (castE π)) o
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨h0, h1⟩ := Ir_bounds (hπ i hi)
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  constructor
  · intro o
    have h2 := (abs_le.mp ((hb o).trans (Int.le_ceil _))).1
    have : -(M o : ℝ) ≤ π o := by simpa [hM] using h2
    exact_mod_cast this
  · intro o
    have h2 := (abs_le.mp ((hb o).trans (Int.le_ceil _))).2
    have : (π o : ℝ) ≤ M o := by simpa [hM] using h2
    exact_mod_cast this

/-- the height of a parallelepiped point is between `0` and `d` -/
lemma bx_height (hwz1 : ∀ i, wz i none = 1) {q : E κ} (hq0 : 0 < q none) {S : Finset ι}
    (hS : IsB w S) {π : Option κ → ℤ} (hπ : Bx w q S π) :
    0 ≤ π none ∧ π none ≤ Fintype.card κ := by
  have hw1 : ∀ i, w i none = 1 := fun i => by rw [hwz i]; simp [castE, hwz1]
  have hsum : ∑ i ∈ S, co w S (castE π) i = π none := by
    rw [co_sum_height w hw1 hS]; rfl
  have hqs := co_sum_height w hw1 hS q
  obtain ⟨i0, hi0, hqi0⟩ : ∃ i ∈ S, 0 < co w S q i := by
    by_contra hneg; push Not at hneg
    have := Finset.sum_nonpos hneg
    linarith
  constructor
  · have : (0:ℝ) ≤ π none := by
      rw [← hsum]; exact Finset.sum_nonneg fun i hi => (Ir_bounds (hπ i hi)).1
    exact_mod_cast this
  · have hlt : ∑ i ∈ S, co w S (castE π) i < ∑ i ∈ S, (1:ℝ) := by
      refine Finset.sum_lt_sum (fun i hi => (Ir_bounds (hπ i hi)).2) ⟨i0, hi0, ?_⟩
      have := hπ i0 hi0
      have hd : decide (co w S q i0 < 0) = false := by simp [not_lt.mpr hqi0.le]
      rw [hd] at this
      simp only [Ir, Bool.false_eq_true, if_false] at this
      exact this.2
    rw [hsum, Finset.sum_const, hS.2, nsmul_eq_mul, mul_one] at hlt
    have : (π none : ℝ) < (Fintype.card κ : ℤ) + 1 := by push_cast at hlt ⊢; linarith
    have : π none < (Fintype.card κ : ℤ) + 1 := by exact_mod_cast this
    omega

/-- lattice points of one half-open cell at height `t` -/
lemma cell_count (hwz1 : ∀ i, wz i none = 1) {q : E κ} (hgq : Gen w q) {S : Finset ι}
    (hS : IsB w S) (t : ℤ) :
    Nat.card {y : Option κ → ℤ // y none = t ∧ HO w q S (castE y)} =
      Nat.card (Σ π : {π // Bx w q S π},
        {c : S → ℤ // π.1 none + ∑ i, c i = t ∧ ∀ i, 0 ≤ c i}) := by
  refine Nat.card_congr ((Equiv.subtypeEquiv (decomp w wz hwz (q := q) hS) ?_).trans
    (Equiv.subtypeProdEquivSigmaSubtype
      (fun (π : {π // Bx w q S π}) (c : S → ℤ) => π.1 none + ∑ i, c i = t ∧ ∀ i, 0 ≤ c i)))
  intro y
  rw [HO_iff_fl w wz hwz hgq hS]
  have hy : (decomp w wz hwz (q := q) hS y).1.1 none + ∑ i, (decomp w wz hwz (q := q) hS y).2 i =
      y none := by
    show (y - ∑ i : S, fl w q S y i • wz i) none + ∑ i, fl w q S y i = y none
    simp [Finset.sum_apply, hwz1]
  rw [hy]
  rfl

omit hwz in
lemma fiber_card (d : ℕ) (S : Finset ι) (hS : S.card = d + 1) (h t : ℤ) :
    Nat.card {c : S → ℤ // h + ∑ i, c i = t ∧ ∀ i, 0 ≤ c i} =
      if h ≤ t then ((t - h).toNat + d).choose d else 0 := by
  classical
  split_ifs with hht
  · set n := (t - h).toNat with hn
    have hn' : (n : ℤ) = t - h := Int.toNat_of_nonneg (by linarith)
    let e : {c : S → ℤ // h + ∑ i, c i = t ∧ ∀ i, 0 ≤ c i} ≃ {c : S → ℕ // ∑ i, c i = n} :=
      { toFun := fun c => ⟨fun i => (c.1 i).toNat, by
          have h1 : ((∑ i, (c.1 i).toNat : ℕ) : ℤ) = (n : ℤ) := by
            push_cast
            simp only [Int.toNat_of_nonneg (c.2.2 _)]
            rw [hn']; linarith [c.2.1]
          exact_mod_cast h1⟩
        invFun := fun c => ⟨fun i => (c.1 i : ℤ), by
          refine ⟨?_, fun i => Int.natCast_nonneg _⟩
          have : ((∑ i, c.1 i : ℕ) : ℤ) = n := by rw [c.2]
          push_cast at this
          linarith⟩
        left_inv := fun c => by
          ext i; simp [Int.toNat_of_nonneg (c.2.2 i)]
        right_inv := fun c => by
          ext i; simp }
    rw [Nat.card_congr (e.trans (Sym.equivNatSumOfFintype S n).symm), Nat.card_eq_fintype_card,
      Sym.card_sym_eq_choose, Fintype.card_coe, hS]
    rw [show d + 1 + n - 1 = n + d by omega, Nat.choose_symm_add]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun c => hht ?_⟩
    have := c.2.1
    have : 0 ≤ ∑ i, c.1 i := Finset.sum_nonneg fun i _ => c.2.2 i
    linarith

omit hwz in
/-- the binomial counting function is a polynomial in `t` for all `t ≥ 0` -/
lemma poly_h (d : ℕ) (h : ℤ) (_h0 : 0 ≤ h) (hd : h ≤ d) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ t : ℕ,
      P.eval (t : ℝ) = ((if h ≤ t then ((t - h).toNat + d).choose d else 0 : ℕ) : ℝ) := by
  refine ⟨Polynomial.C ((d.factorial : ℝ)⁻¹) *
    (ascPochhammer ℝ d).comp (Polynomial.X + Polynomial.C (1 - (h : ℝ))), ?_, fun t => ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X]
    split_ifs with hht
    · set n := ((t:ℤ) - h).toNat with hn
      have hn' : (n : ℤ) = t - h := Int.toNat_of_nonneg (by linarith)
      have harg : (t : ℝ) + (1 - h) = ((n + 1 : ℕ) : ℝ) := by
        push_cast
        have : (n : ℝ) = ((n : ℤ) : ℝ) := rfl
        rw [this, hn']; push_cast; ring
      rw [harg, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
        Nat.ascFactorial_eq_factorial_mul_choose]
      push_cast
      have : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
      field_simp
    · push Not at hht
      set k := (h - t - 1).toNat with hk
      have hk' : (k : ℤ) = h - t - 1 := Int.toNat_of_nonneg (by linarith)
      have hkd : k < d := by omega
      have harg : (t : ℝ) + (1 - h) = -((k : ℕ) : ℝ) := by
        have : (k : ℝ) = ((k : ℤ) : ℝ) := rfl
        rw [this, hk']; push_cast; ring
      rw [harg, ascPochhammer_eval_neg_coe_nat_of_lt hkd]
      simp

end count

section total
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (w : ι → E κ) (wz : ι → Option κ → ℤ)

lemma total_finite (hw1 : ∀ i, w i none = 1) (t : ℤ) :
    Set.Finite {y : Option κ → ℤ | y none = t ∧ InK w (castE y)} := by
  set M : Option κ → ℤ := fun o => ⌈|(t:ℝ)| * ∑ i, |w i o|⌉ with hM
  refine (Set.finite_Icc (-M) M).subset fun y hy => ?_
  obtain ⟨hyt, c, hc0, hc⟩ := hy
  have hsum : ∑ i, c i = t := by
    have := congrFun hc none
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw1, mul_one] at this
    rw [this]; simp [castE, hyt]
  have hb : ∀ o, |(y o : ℝ)| ≤ |(t:ℝ)| * ∑ i, |w i o| := by
    intro o
    have h1 : (y o : ℝ) = ∑ i, c i * w i o := by
      have := congrFun hc o
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    rw [h1, ← hsum, abs_of_nonneg (Finset.sum_nonneg fun i _ => hc0 i), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hc0 i)]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (w j o)) (Finset.mem_univ i)) (hc0 i)
  constructor
  · intro o
    have h2 := (abs_le.mp ((hb o).trans (Int.le_ceil _))).1
    have : -(M o : ℝ) ≤ y o := by simpa [hM] using h2
    exact_mod_cast this
  · intro o
    have h2 := (abs_le.mp ((hb o).trans (Int.le_ceil _))).2
    have : (y o : ℝ) ≤ M o := by simpa [hM] using h2
    exact_mod_cast this

variable (hwz : ∀ i, w i = castE (wz i))
include hwz

lemma cell_poly (hwz1 : ∀ i, wz i none = 1) {q : E κ} (hgq : Gen w q) (hq0 : 0 < q none)
    {S : Finset ι} (hS : IsB w S) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ Fintype.card κ ∧ ∀ t : ℕ,
      P.eval (t : ℝ) = Nat.card {y : Option κ → ℤ // y none = t ∧ HO w q S (castE y)} := by
  classical
  set d := Fintype.card κ with hd
  have : Finite {π // Bx w q S π} := (bx_finite w hS).to_subtype
  let _ : Fintype {π // Bx w q S π} := Fintype.ofFinite _
  have hP : ∀ π : {π // Bx w q S π}, ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ t : ℕ,
      P.eval (t : ℝ) =
        ((if π.1 none ≤ t then (((t:ℤ) - π.1 none).toNat + d).choose d else 0 : ℕ) : ℝ) := by
    intro π
    obtain ⟨h0, hdd⟩ := bx_height w wz hwz hwz1 hq0 hS π.2
    exact poly_h d _ h0 hdd
  choose P hPd hPe using hP
  refine ⟨∑ π, P π, Polynomial.natDegree_sum_le_of_forall_le _ _ fun π _ => hPd π, fun t => ?_⟩
  have hfin : ∀ a : ℤ, Set.Finite {c : S → ℤ | a + ∑ i, c i = t ∧ ∀ i, 0 ≤ c i} := by
    intro a
    refine (Set.finite_Icc (0 : S → ℤ) (fun _ => (t:ℤ) - a)).subset fun c hc =>
      ⟨fun i => hc.2 i, fun i => ?_⟩
    have := Finset.single_le_sum (fun j _ => hc.2 j) (Finset.mem_univ i)
    simp only at this ⊢
    linarith [hc.1]
  have : ∀ π : {π // Bx w q S π},
      Finite {c : S → ℤ // π.1 none + ∑ i, c i = (t:ℤ) ∧ ∀ i, 0 ≤ c i} := by
    intro π
    have := (hfin (π.1 none)).to_subtype
    exact this
  rw [cell_count w wz hwz hwz1 hgq hS, Nat.card_sigma, Nat.cast_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hPe, fiber_card d S hS.2]

/-- lattice points of the cone at height `t`: a polynomial in `t` for all `t ≥ 0` -/
lemma total_poly (hwz1 : ∀ i, wz i none = 1) (hspan : Submodule.span ℝ (Set.range w) = ⊤)
    [Nonempty ι] :
    ∃ P : Polynomial ℝ, P.natDegree ≤ Fintype.card κ ∧ ∀ t : ℕ,
      P.eval (t : ℝ) = Nat.card {y : Option κ → ℤ // y none = t ∧ InK w (castE y)} := by
  classical
  have hw1 : ∀ i, w i none = 1 := fun i => by rw [hwz i]; simp [castE, hwz1]
  obtain ⟨ω, hω⟩ := exists_genW w
  obtain ⟨q, hq, hgq, hq0⟩ := exists_genq w hw1
  set C := Finset.univ.filter fun S => Cell w ω S with hCdef
  have hC : ∀ S : C, Cell w ω S.1 := fun S => (Finset.mem_filter.mp S.2).2
  have hP : ∀ S : C, ∃ P : Polynomial ℝ, P.natDegree ≤ Fintype.card κ ∧ ∀ t : ℕ,
      P.eval (t : ℝ) = Nat.card {y : Option κ → ℤ // y none = t ∧ HO w q S.1 (castE y)} :=
    fun S => cell_poly w wz hwz hwz1 hgq hq0 (hC S).1
  choose P hPd hPe using hP
  refine ⟨∑ S, P S, Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ => hPd S, fun t => ?_⟩
  have hpart : ∀ y : {y : Option κ → ℤ // y none = t ∧ InK w (castE y)},
      ∃! S, Cell w ω S ∧ HO w q S (castE y.1) :=
    fun y => partition w ω hw1 hspan hω hq hgq y.2.2
  let f : {y : Option κ → ℤ // y none = t ∧ InK w (castE y)} → C := fun y =>
    ⟨(hpart y).exists.choose,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpart y).exists.choose_spec.1⟩⟩
  have hfib : ∀ S : C, {y // f y = S} ≃
      {y : Option κ → ℤ // y none = t ∧ HO w q S.1 (castE y)} := fun S =>
    { toFun := fun y => ⟨y.1.1, y.1.2.1, by
        have hS : ((hpart y.1).exists.choose : Finset ι) = S.1 := congrArg Subtype.val y.2
        rw [← hS]; exact (hpart y.1).exists.choose_spec.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1, HO_inK w (hC S).1 y.2.2⟩, by
        apply Subtype.ext
        exact (hpart ⟨y.1, y.2.1, HO_inK w (hC S).1 y.2.2⟩).unique
          (hpart ⟨y.1, y.2.1, HO_inK w (hC S).1 y.2.2⟩).exists.choose_spec ⟨hC S, y.2.2⟩⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl }
  have : Finite {y : Option κ → ℤ // y none = t ∧ InK w (castE y)} := by
    have := (total_finite w hw1 t).to_subtype
    exact this
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Nat.cast_sum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hPe, Nat.card_congr (hfib S)]

end total

section final
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
open MeasureTheory

/-- homogenized integer point -/
def homZ (t : ℤ) (z : κ → ℤ) : Option κ → ℤ := fun o => Option.elim o t z

/-- homogenized real point -/
def homR (t : ℝ) (x : κ → ℝ) : E κ := fun o => Option.elim o t x

lemma castE_homZ (t : ℤ) (z : κ → ℤ) :
    castE (homZ t z) = homR (t : ℝ) (fun e => (z e : ℝ)) := by
  ext o; cases o <;> rfl

lemma conv_iff (V : Finset (κ → ℤ)) (x : κ → ℝ) :
    x ∈ convexHull ℝ ((fun v : κ → ℤ => fun e => (v e : ℝ)) '' (V : Set (κ → ℤ))) ↔
      ∃ c : V → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
        ∑ i, c i • (fun e => ((i.1 e : ℤ) : ℝ)) = x := by
  classical
  constructor
  · intro hx
    refine (convexHull_min (t := {x | ∃ c : V → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
        ∑ i, c i • (fun e => ((i.1 e : ℤ) : ℝ)) = x}) ?_ ?_) hx
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨fun i => if i = ⟨v, hv⟩ then 1 else 0, fun i => by
        show 0 ≤ (if i = ⟨v, hv⟩ then (1:ℝ) else 0); split_ifs <;> norm_num,
        by simp, ?_⟩
      simp [ite_smul]
    · intro x hx y hy a b ha hb hab
      obtain ⟨c, hc0, hc1, rfl⟩ := hx
      obtain ⟨d, hd0, hd1, rfl⟩ := hy
      refine ⟨fun i => a * c i + b * d i,
        fun i => add_nonneg (mul_nonneg ha (hc0 i)) (mul_nonneg hb (hd0 i)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hc1, hd1, mul_one, hab]
      · simp only [add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
  · rintro ⟨c, hc0, hc1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hc0 i) hc1
      (fun i _ => subset_convexHull ℝ _ ⟨i.1, i.2, rfl⟩)

lemma mem_dilate (V : Finset (κ → ℤ)) (hV : V.Nonempty) (t : ℕ) (x : κ → ℝ) :
    x ∈ (t : ℝ) • convexHull ℝ ((fun v : κ → ℤ => fun e => (v e : ℝ)) '' (V : Set (κ → ℤ))) ↔
      InK (fun v : V => homR 1 (fun e => ((v.1 e : ℤ) : ℝ))) (homR t x) := by
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, hc0, hc1, rfl⟩ := (conv_iff V y).mp hy
    refine ⟨fun i => t * c i, fun i => mul_nonneg (Nat.cast_nonneg _) (hc0 i), ?_⟩
    ext o; cases o
    · simp only [homR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Option.elim, mul_one]
      rw [← Finset.mul_sum, hc1, mul_one]
    · simp [homR, Finset.sum_apply, Finset.mul_sum, mul_assoc]
  · rintro ⟨c, hc0, hc⟩
    have ht : ∑ i, c i = t := by
      have := congrFun hc none
      simpa [homR, Finset.sum_apply] using this
    have hx : ∑ i, c i • (fun e => ((i.1 e : ℤ) : ℝ)) = x := by
      ext e
      have := congrFun hc (some e)
      simpa [homR, Finset.sum_apply] using this
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      obtain ⟨v, hv⟩ := hV
      refine ⟨fun e => (v e : ℝ), subset_convexHull ℝ _ ⟨v, hv, rfl⟩, ?_⟩
      have hc' : ∀ i, c i = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hc0 i)).mp (by simpa using ht)
        exact fun i => this i (Finset.mem_univ i)
      rw [← hx]; simp [hc']
    · have htr : (0:ℝ) < t := by exact_mod_cast hpos
      refine ⟨∑ i, (c i / t) • (fun e => ((i.1 e : ℤ) : ℝ)), (conv_iff V _).mpr
        ⟨fun i => c i / t, fun i => div_nonneg (hc0 i) htr.le,
          by rw [← Finset.sum_div, ht, div_self htr.ne'], rfl⟩, ?_⟩
      rw [← hx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ htr.ne']

/-- the coefficient of `t ^ d` is the limit of `p t / t ^ d` -/
lemma poly_limit (p : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d) :
    Tendsto (fun N : ℕ => p.eval (N : ℝ) / (N : ℝ) ^ d) atTop (𝓝 (p.coeff d)) := by
  have hX : ∀ x : ℝ, (Polynomial.X ^ d : Polynomial ℝ).eval x = x ^ d := fun x => by simp
  suffices h : Tendsto (fun x : ℝ => p.eval x / (Polynomial.X ^ d : Polynomial ℝ).eval x) atTop
      (𝓝 (p.coeff d)) by
    have := h.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, hX] using this
  rcases lt_or_eq_of_le hp with hlt | heq
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    apply Polynomial.div_tendsto_atTop_zero_of_degree_lt
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
  · by_cases hp0 : p = 0
    · subst hp0
      simp
    · have := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq p (Polynomial.X ^ d)
        (by rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp0, heq])
      rw [Polynomial.leadingCoeff_X_pow, div_one, Polynomial.leadingCoeff, heq] at this
      exact this

/-- the scaled unit cell of `z` -/
def cellN (N : ℕ) (z : κ → ℤ) : Set (κ → ℝ) :=
  Set.pi Set.univ fun e => Set.Ico ((z e : ℝ) / N) (((z e : ℝ) + 1) / N)

lemma mem_cellN {N : ℕ} (hN : 0 < N) (z : κ → ℤ) (y : κ → ℝ) :
    y ∈ cellN N z ↔ (fun e => ⌊(N:ℝ) * y e⌋) = z := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  simp only [cellN, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico, funext_iff,
    Int.floor_eq_iff]
  refine forall_congr' fun e => ?_
  rw [div_le_iff₀ hN', lt_div_iff₀ hN']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- lattice counts of dilates of a compact convex set, divided by `N ^ d`, tend to the volume -/
theorem count_limit (Q : Set (κ → ℝ)) (hQ : IsCompact Q) (hQc : Convex ℝ Q) :
    Tendsto (fun N : ℕ => (Nat.card {z : κ → ℤ // (fun e => (z e : ℝ)) ∈ (N : ℝ) • Q} : ℝ) /
      (N : ℝ) ^ Fintype.card κ) atTop (𝓝 (volume Q).toReal) := by
  classical
  obtain ⟨R, hR⟩ : ∃ R, Q ⊆ Metric.closedBall 0 R := hQ.isBounded.subset_closedBall 0
  set T : ℕ → Set (κ → ℤ) := fun N => {z | (fun e => (z e : ℝ)) ∈ (N : ℝ) • Q} with hT
  have hTfin : ∀ N, (T N).Finite := by
    intro N
    refine (Set.finite_Icc (fun _ => -⌈(N:ℝ) * R⌉) (fun _ => ⌈(N:ℝ) * R⌉)).subset
      fun z hz => ?_
    obtain ⟨y, hyQ, hy⟩ := Set.mem_smul_set.mp hz
    have hyR : ‖y‖ ≤ R := by simpa using hR hyQ
    have hb : ∀ e, |(z e : ℝ)| ≤ (N:ℝ) * R := by
      intro e
      have h1 : (z e : ℝ) = N * y e := by
        have := congrFun hy e
        simpa using this.symm
      have h2 : |y e| ≤ R := by
        have := norm_le_pi_norm y e
        rw [Real.norm_eq_abs] at this
        linarith
      rw [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    constructor
    · intro e
      show -⌈(N:ℝ) * R⌉ ≤ z e
      have := (abs_le.mp ((hb e).trans (Int.le_ceil _))).1
      exact_mod_cast this
    · intro e
      show z e ≤ ⌈(N:ℝ) * R⌉
      have := (abs_le.mp ((hb e).trans (Int.le_ceil _))).2
      exact_mod_cast this
  set A : ℕ → Set (κ → ℝ) := fun N => ⋃ z ∈ (hTfin N).toFinset, cellN N z with hA
  have hmemA : ∀ N, 0 < N → ∀ y, y ∈ A N ↔
      (fun e => ((⌊(N:ℝ) * y e⌋ : ℤ) : ℝ) / N) ∈ Q := by
    intro N hN y
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    simp only [hA, Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop, mem_cellN hN]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := hz
      simp only [hT, Set.mem_ofPred_eq] at this
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hN'.ne'] at this
      convert this using 1
      ext e; simp [div_eq_inv_mul]
    · intro h
      refine ⟨fun e => ⌊(N:ℝ) * y e⌋, ?_, rfl⟩
      simp only [hT, Set.mem_ofPred_eq]
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hN'.ne']
      convert h using 1
      ext e; simp [div_eq_inv_mul]
  have hvolA : ∀ N, 0 < N → volume (A N) =
      (Nat.card {z : κ → ℤ // (fun e => (z e : ℝ)) ∈ (N : ℝ) • Q} : ENNReal) *
        ENNReal.ofReal (1 / N) ^ Fintype.card κ := by
    intro N hN
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    rw [show A N = ⋃ z ∈ (hTfin N).toFinset, cellN N z from rfl, measure_biUnion_finset]
    · have hc : ∀ z : κ → ℤ, volume (cellN N z) = ENNReal.ofReal (1 / N) ^ Fintype.card κ := by
        intro z
        rw [cellN, Real.volume_pi_Ico, ← Finset.card_univ, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun e _ => ?_
        congr 1
        field_simp
        ring
      simp only [hc, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : Nat.card {z : κ → ℤ // (fun e => (z e : ℝ)) ∈ (N : ℝ) • Q} =
          (hTfin N).toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card (T N) (hTfin N)]
        rfl
      rw [this]
    · intro z1 _ z2 _ hne
      exact Set.disjoint_left.mpr fun y h1 h2 =>
        hne (((mem_cellN hN z1 y).mp h1).symm.trans ((mem_cellN hN z2 y).mp h2))
    · intro z _
      exact MeasurableSet.univ_pi fun e => measurableSet_Ico
  have hQmeas : MeasurableSet Q := hQ.isClosed.measurableSet
  have hAmeas : ∀ N, MeasurableSet (A N) := fun N =>
    Finset.measurableSet_biUnion _ fun z _ => MeasurableSet.univ_pi fun e => measurableSet_Ico
  have hsub : ∀ᶠ N in atTop, A N ⊆ Metric.closedBall 0 (R + 1) := by
    filter_upwards [eventually_gt_atTop 0] with N hN y hy
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h1 := hR ((hmemA N hN y).mp hy)
    rw [mem_closedBall_zero_iff] at h1 ⊢
    have hR0 : 0 ≤ R := (norm_nonneg _).trans h1
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun e => ?_
    have hu := (norm_le_pi_norm _ e).trans h1
    simp only [Real.norm_eq_abs] at hu ⊢
    have hf1 : (⌊(N:ℝ) * y e⌋ : ℝ) ≤ N * y e := Int.floor_le _
    have hf2 : (N:ℝ) * y e < ⌊(N:ℝ) * y e⌋ + 1 := Int.lt_floor_add_one _
    set u := ((⌊(N:ℝ) * y e⌋ : ℤ) : ℝ) / N with hu_def
    have hun : u * N = ⌊(N:ℝ) * y e⌋ := div_mul_cancel₀ _ hN'.ne'
    have hlo : u ≤ y e := by nlinarith
    have hhi : y e ≤ u + 1 := by nlinarith
    rw [abs_le] at hu ⊢
    constructor <;> linarith [hu.1, hu.2]
  have hfr : ∀ᵐ y ∂(volume : Measure (κ → ℝ)), y ∉ frontier Q :=
    measure_eq_zero_iff_ae_notMem.mp (Convex.addHaar_frontier volume hQc)
  have hlim : Tendsto (fun N => volume (A N)) atTop (𝓝 (volume Q)) := by
    refine tendsto_measure_of_ae_tendsto_indicator atTop hQmeas hAmeas
      Metric.isClosed_closedBall.measurableSet (measure_closedBall_lt_top).ne hsub ?_
    filter_upwards [hfr] with y hy
    have hu : Tendsto (fun N : ℕ => fun e => ((⌊(N:ℝ) * y e⌋ : ℤ) : ℝ) / N) atTop (𝓝 y) := by
      rw [tendsto_pi_nhds]
      intro e
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ => y e - 1 / (N:ℝ))
        (h := fun _ => y e) ?_ tendsto_const_nhds ?_ ?_
      · simpa using (tendsto_const_nhds (x := y e)).sub
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      · filter_upwards [eventually_gt_atTop 0] with N hN
        have hN' : (0:ℝ) < N := by exact_mod_cast hN
        rw [le_div_iff₀ hN', sub_mul, one_div, inv_mul_cancel₀ hN'.ne']
        have := Int.lt_floor_add_one ((N:ℝ) * y e)
        linarith
      · filter_upwards [eventually_gt_atTop 0] with N hN
        have hN' : (0:ℝ) < N := by exact_mod_cast hN
        rw [div_le_iff₀ hN']
        have := Int.floor_le ((N:ℝ) * y e)
        linarith
    by_cases hyQ : y ∈ interior Q
    · have := hu.eventually (isOpen_interior.mem_nhds hyQ)
      filter_upwards [this, eventually_gt_atTop 0] with N hN hN0
      rw [hmemA N hN0]
      exact ⟨fun _ => interior_subset hyQ, fun _ => interior_subset hN⟩
    · have hyQ' : y ∉ Q := by
        intro h; apply hy; rw [frontier, hQ.isClosed.closure_eq]; exact ⟨h, hyQ⟩
      have := hu.eventually (hQ.isClosed.isOpen_compl.mem_nhds hyQ')
      filter_upwards [this, eventually_gt_atTop 0] with N hN hN0
      rw [hmemA N hN0]
      exact ⟨fun h => absurd h hN, fun h => absurd h hyQ'⟩
  have hfinQ : volume Q ≠ ⊤ := hQ.measure_lt_top.ne
  refine ((ENNReal.tendsto_toReal hfinQ).comp hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp, hvolA N hN, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1 / N), ENNReal.toReal_natCast]
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- Ehrhart's theorem for a full-dimensional lattice polytope `conv V`: the lattice point count of
the `t`-th dilate is a polynomial in `t` (for all `t ≥ 0`) whose top coefficient is the volume -/
theorem ehrhart (V : Finset (κ → ℤ))
    (hspan : Submodule.span ℝ (Set.range (fun v : V => homR 1 (fun e => ((v.1 e : ℤ) : ℝ)))) = ⊤) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ Fintype.card κ ∧
      (∀ t : ℕ, p.eval (t : ℝ) = (Nat.card {z : κ → ℤ // (fun e => (z e : ℝ)) ∈
        (t : ℝ) • convexHull ℝ ((fun v : κ → ℤ => fun e => (v e : ℝ)) '' (V : Set (κ → ℤ)))} : ℝ)) ∧
      p.coeff (Fintype.card κ) = (volume (convexHull ℝ
        ((fun v : κ → ℤ => fun e => (v e : ℝ)) '' (V : Set (κ → ℤ))))).toReal := by
  classical
  set w : V → E κ := fun v => homR 1 (fun e => ((v.1 e : ℤ) : ℝ)) with hwdef
  set wz : V → Option κ → ℤ := fun v => homZ 1 v.1 with hwzdef
  have hwz : ∀ v, w v = castE (wz v) := fun v => by
    rw [hwdef, hwzdef, castE_homZ]; simp
  have hwz1 : ∀ v, wz v none = 1 := fun v => rfl
  have hVne : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have : Set.range w = ∅ := by
      ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, _⟩; exact Finset.notMem_empty _ v.2
    rw [this, Submodule.span_empty] at hspan
    exact bot_ne_top hspan
  have : Nonempty V := hVne.to_subtype
  obtain ⟨P, hPd, hPe⟩ := total_poly w wz hwz hwz1 hspan
  have hcount : ∀ t : ℕ, (Nat.card {z : κ → ℤ // (fun e => (z e : ℝ)) ∈ (t : ℝ) •
      convexHull ℝ ((fun v : κ → ℤ => fun e => (v e : ℝ)) '' (V : Set (κ → ℤ)))} : ℝ) =
        P.eval (t : ℝ) := by
    intro t
    rw [hPe t]
    congr 1
    refine Nat.card_congr
      { toFun := fun z => ⟨homZ t z.1, rfl, by
          rw [castE_homZ]; exact (mem_dilate V hVne t _).mp z.2⟩
        invFun := fun y => ⟨fun e => y.1 (some e), by
          rw [mem_dilate V hVne t]
          have : castE y.1 = homR (t : ℝ) (fun e => ((y.1 (some e) : ℤ) : ℝ)) := by
            ext o; cases o
            · simp [castE, homR, y.2.1]
            · rfl
          rw [← this]; exact y.2.2⟩
        left_inv := fun z => rfl
        right_inv := fun y => by
          apply Subtype.ext
          funext o
          cases o
          · exact y.2.1.symm
          · rfl }
  refine ⟨P, hPd, fun t => (hcount t).symm, ?_⟩
  have hQc : IsCompact (convexHull ℝ ((fun v : κ → ℤ => fun e => (v e : ℝ)) '' (V : Set (κ → ℤ)))) :=
    (V.finite_toSet.image _).isCompact_convexHull (𝕜 := ℝ)
  have h1 := count_limit _ hQc (convex_convexHull ℝ _)
  have h2 := poly_limit P _ hPd
  exact tendsto_nhds_unique h2 (h1.congr fun N => by rw [hcount N])

end final

lemma cone_smul {t : ℝ} (ht : 0 < t) {x : Edge n → ℝ} :
    x ∈ metricCone n ↔ t • x ∈ metricCone n := by
  have hent : ∀ i j : Fin n, entry (t • x) i j = t * entry x i j := by
    intro i j; unfold entry; split_ifs <;> simp
  simp only [metricCone, triangle, mem_setOf_eq, hent, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => mul_nonneg ht.le (h1 e), fun i j k => by rw [← mul_add]; gcongr; exact h2 i j k⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => nonneg_of_mul_nonneg_right (h1 e) ht, fun i j k => ?_⟩
    have := h2 i j k
    rw [← mul_add] at this
    exact le_of_mul_le_mul_left this ht

lemma cone_closed (n : ℕ) : IsClosed (metricCone n) := by
  have : metricCone n = (⋂ e, {x : Edge n → ℝ | 0 ≤ x e}) ∩
      ⋂ i, ⋂ j, ⋂ k, {x : Edge n → ℝ | entry x i j ≤ entry x i k + entry x k j} := by
    ext x; simp [metricCone, triangle]
  rw [this]
  have hc : ∀ i j : Fin n, Continuous fun x : Edge n → ℝ => entry x i j := by
    intro i j; unfold entry; split_ifs <;> fun_prop
  exact (isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_le (hc i j) ((hc i k).add (hc k j)))

/-- the truncated cone -/
def P (n : ℕ) : Set (Edge n → ℝ) := metricCone n ∩ {x | ∑ e, x e < 1}

lemma P_meas (n : ℕ) : MeasurableSet (P n) :=
  (cone_closed n).measurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)

lemma slice_eq {t : ℝ} (ht : 0 < t) :
    metricCone n ∩ {x | ∑ e, x e < t} = t • P n := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  simp only [P, mem_inter_iff, mem_setOf_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [cone_smul (inv_pos.mpr ht), inv_mul_lt_iff₀ ht, mul_one]

theorem lint_side (r : ℝ) (hr : 0 < r) :
    ∫⁻ x in metricCone n, ENNReal.ofReal (Real.exp (-r * ∑ e, x e)) =
      ENNReal.ofReal ((Fintype.card (Edge n)).factorial / r ^ Fintype.card (Edge n)) *
        volume (P n) := by
  set m := Fintype.card (Edge n) with hm
  have hCm := (cone_closed n).measurableSet
  set S : Set ((Edge n → ℝ) × ℝ) := {q | q.1 ∈ metricCone n ∧ r * ∑ e, q.1 e < q.2} with hS
  have hSm : MeasurableSet S :=
    (hCm.preimage measurable_fst).inter (measurableSet_lt (by fun_prop) measurable_snd)
  set K : (Edge n → ℝ) → ℝ → ℝ≥0∞ := fun x t =>
    S.indicator (fun q => ENNReal.ofReal (Real.exp (-q.2))) (x, t) with hK
  have hKm : Measurable (Function.uncurry K) :=
    (by fun_prop : Measurable fun q : (Edge n → ℝ) × ℝ => ENNReal.ofReal (Real.exp (-q.2))).indicator
      hSm
  -- layer cake
  have hlayer : ∀ x, (metricCone n).indicator
      (fun x => ENNReal.ofReal (Real.exp (-r * ∑ e, x e))) x = ∫⁻ t, K x t := by
    intro x
    by_cases hx : x ∈ metricCone n
    · rw [indicator_of_mem hx]
      have : (fun t => K x t) = (Ioi (r * ∑ e, x e)).indicator
          (fun t => ENNReal.ofReal (Real.exp (-t))) := by
        ext t
        by_cases ht : r * ∑ e, x e < t
        · rw [indicator_of_mem (show t ∈ Ioi _ from ht)]
          exact indicator_of_mem (show (x, t) ∈ S from ⟨hx, ht⟩) _
        · rw [indicator_of_notMem (show t ∉ Ioi _ from ht)]
          exact indicator_of_notMem (fun h : (x, t) ∈ S => ht h.2) _
      rw [this, lintegral_indicator measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
        (by
          have h := exp_neg_integrableOn_Ioi (r * ∑ e, x e) one_pos
          simp only [neg_mul, one_mul] at h
          exact h)
        (ae_of_all _ fun t => (Real.exp_pos _).le),
        integral_exp_neg_Ioi]
      ring_nf
    · rw [indicator_of_notMem hx]
      symm
      apply lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun t => ?_)
      exact indicator_of_notMem (fun h : (x, t) ∈ S => hx h.1) _
  rw [← lintegral_indicator hCm, lintegral_congr hlayer, lintegral_lintegral_swap hKm.aemeasurable]
  -- inner integral for each t
  have hin : ∀ t : ℝ, t ≠ 0 → ∫⁻ x, K x t =
      (Ioi (0:ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t) * (t / r) ^ m)) t *
        volume (P n) := by
    intro t ht0
    have hset : (fun x => K x t) = (metricCone n ∩ {x | ∑ e, x e < t / r}).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-t))) := by
      ext x
      have hiff : (x, t) ∈ S ↔ x ∈ metricCone n ∩ {x | ∑ e, x e < t / r} := by
        simp only [hS, mem_setOf_eq, mem_inter_iff, lt_div_iff₀ hr]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      by_cases h : (x, t) ∈ S
      · rw [indicator_of_mem (hiff.mp h)]; exact indicator_of_mem h _
      · rw [indicator_of_notMem (fun h' => h (hiff.mpr h'))]; exact indicator_of_notMem h _
    rw [hset, lintegral_indicator_const (hCm.inter (measurableSet_lt (by fun_prop) measurable_const))]
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from fun h => lt_asymm hneg h), zero_mul]
      have : metricCone n ∩ {x | ∑ e, x e < t / r} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro hx
        have := Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) => hx.1 e
        have : t / r < 0 := div_neg_of_neg_of_pos hneg hr
        linarith
      rw [this, measure_empty, mul_zero]
    · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from hpos), slice_eq (div_pos hpos hr),
        Measure.addHaar_smul, Module.finrank_fintype_fun_eq_card, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, abs_of_pos (by positivity)]
  rw [lintegral_congr_ae (by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht using hin t ht)]
  rw [lintegral_mul_const _ ((by fun_prop : Measurable fun s : ℝ =>
    ENNReal.ofReal (Real.exp (-s) * (s / r) ^ m)).indicator measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi]
  congr 1
  have hint : IntegrableOn (fun s : ℝ => Real.exp (-s) * (s / r) ^ m) (Ioi 0) := by
    have := (Real.GammaIntegral_convergent (show (0:ℝ) < m + 1 by positivity)).mul_const
      ((r ^ m)⁻¹)
    refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
    show Real.exp (-s) * s ^ ((m:ℝ) + 1 - 1) * (r ^ m)⁻¹ = Real.exp (-s) * (s / r) ^ m
    rw [show ((m:ℝ) + 1 - 1) = ((m:ℕ):ℝ) by ring, Real.rpow_natCast, div_pow]
    field_simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
      have : (0:ℝ) < s := hs
      positivity)]
  congr 1
  have hg := Real.Gamma_eq_integral (show (0:ℝ) < m + 1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hg
  rw [show ((m:ℝ) + 1 - 1) = (m:ℕ) by ring] at hg
  simp_rw [Real.rpow_natCast] at hg
  have : (fun s : ℝ => Real.exp (-s) * (s / r) ^ m) =
      fun s => (Real.exp (-s) * s ^ m) * (r ^ m)⁻¹ := by
    ext s; rw [div_pow]; field_simp
  rw [this, integral_mul_const, ← hg]
  field_simp

theorem exp_side (r : ℝ) (hr : 0 < r) :
    exponentialIntegral n r =
      (Fintype.card (Edge n)).factorial / r ^ Fintype.card (Edge n) * (volume (P n)).toReal := by
  unfold exponentialIntegral
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
    (by fun_prop : Measurable fun x : Edge n → ℝ => Real.exp (-r * ∑ e, x e)).aestronglyMeasurable,
    lint_side r hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- `m`-th forward difference of a polynomial of degree at most `m` -/
theorem fd_poly (p : Polynomial ℝ) (m : ℕ) (hp : p.natDegree ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - j) * (m.choose j : ℝ) * p.eval (j : ℝ) =
      (m.factorial : ℝ) * p.coeff m := by
  have h1 := fwdDiff_iter_eq_sum_shift (h := (1:ℝ)) (fun x : ℝ => p.eval x) m 0
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul] at h1
  have h2 : (fun x : ℝ => p.eval x) = fun x => ∑ i ∈ Finset.range (m + 1), p.coeff i * x ^ i := by
    ext x; exact Polynomial.eval_eq_sum_range' (by omega) x
  have h3 : (fwdDiff 1)^[m] (fun x : ℝ => p.eval x) 0 = (m.factorial : ℝ) * p.coeff m := by
    rw [h2, ← Finset.sum_fn]
    simp_rw [show ∀ i, (fun x : ℝ => p.coeff i * x ^ i) = p.coeff i • fun x : ℝ => x ^ i from
      fun i => by ext x; simp]
    rw [fwdDiff_iter_finsetSum, Finset.sum_apply, Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi => ?_), zero_add]
    · rw [fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]; simp [mul_comm]
    · rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (Finset.mem_range.mp hi)]
      simp
  rw [← h3, h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

section vertices
open Matrix
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

/-- the H-polytope of integer rows `a` and bounds `b` -/
def HP (a : ι → κ → ℤ) (b : ι → ℤ) : Set (κ → ℝ) :=
  {x | ∀ c, ∑ e, (a c e : ℝ) * x e ≤ b c}

/-- at an extreme point, the tight rows leave no free direction -/
theorem tight_rigid (a : ι → κ → ℤ) (b : ι → ℤ) {x : κ → ℝ}
    (hx : x ∈ (HP a b).extremePoints ℝ) (d : κ → ℝ)
    (hd : ∀ c, ∑ e, (a c e : ℝ) * x e = b c → ∑ e, (a c e : ℝ) * d e = 0) : d = 0 := by
  classical
  by_contra hne
  obtain ⟨hxQ, hext⟩ := hx
  -- a uniform step size
  set S := (Finset.univ.filter fun c => ∑ e, (a c e : ℝ) * x e ≠ b c) with hS
  have hslack : ∀ c ∈ S, 0 < (b c : ℝ) - ∑ e, (a c e : ℝ) * x e := by
    intro c hc
    have h1 := hxQ c
    have h2 : ∑ e, (a c e : ℝ) * x e ≠ b c := (Finset.mem_filter.mp hc).2
    exact sub_pos.mpr (lt_of_le_of_ne h1 h2)
  set ε : ℝ := if h : S.Nonempty then
      S.inf' h (fun c => ((b c : ℝ) - ∑ e, (a c e : ℝ) * x e) / (|∑ e, (a c e : ℝ) * d e| + 1))
    else 1 with hε
  have hεpos : 0 < ε := by
    rw [hε]; split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro c hc; exact div_pos (hslack c hc) (by positivity)
    · exact one_pos
  have hmem : ∀ s : ℝ, |s| ≤ ε → x + s • d ∈ HP a b := by
    intro s hs c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    by_cases hc : c ∈ S
    · have hle : ε ≤ ((b c : ℝ) - ∑ e, (a c e : ℝ) * x e) / (|∑ e, (a c e : ℝ) * d e| + 1) := by
        rw [hε, dif_pos ⟨c, hc⟩]; exact Finset.inf'_le _ hc
      have h3 : |s| * |∑ e, (a c e : ℝ) * d e| ≤ (b c : ℝ) - ∑ e, (a c e : ℝ) * x e := by
        have hpos : (0:ℝ) < |∑ e, (a c e : ℝ) * d e| + 1 := by positivity
        rw [le_div_iff₀ hpos] at hle
        nlinarith [abs_nonneg s, abs_nonneg (∑ e, (a c e : ℝ) * d e), hslack c hc]
      have h4 : ∑ e, (a c e : ℝ) * (s * d e) = s * ∑ e, (a c e : ℝ) * d e := by
        rw [Finset.mul_sum]; congr 1; ext e; ring
      rw [h4]
      have := neg_abs_le (s * ∑ e, (a c e : ℝ) * d e)
      have h5 : s * ∑ e, (a c e : ℝ) * d e ≤ |s| * |∑ e, (a c e : ℝ) * d e| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith
    · have htight : ∑ e, (a c e : ℝ) * x e = b c := by
        by_contra h; exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h4 : ∑ e, (a c e : ℝ) * (s * d e) = s * ∑ e, (a c e : ℝ) * d e := by
        rw [Finset.mul_sum]; congr 1; ext e; ring
      rw [h4, hd c htight, mul_zero, add_zero, htight]
  have hp := hmem ε (by rw [abs_of_pos hεpos])
  have hm := hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])
  have hseg : x ∈ openSegment ℝ (x + ε • d) (x + (-ε) • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have := hext hp hm hseg
  apply hne
  have h6 : ε • d = 0 := by
    have := congrArg (fun y => y - x) this
    simpa using this
  rcases smul_eq_zero.mp h6 with h | h
  · exact absurd h hεpos.ne'
  · exact h

/-- Vertices of an integer H-polytope whose rows have entries in `{-1,0,1}` have denominators at
most `(card κ)!`. -/
theorem vertex_denom (a : ι → κ → ℤ) (b : ι → ℤ) (ha : ∀ c e, |a c e| ≤ 1) {x : κ → ℝ}
    (hx : x ∈ (HP a b).extremePoints ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ (Fintype.card κ).factorial ∧ ∀ e, ∃ z : ℤ, (q : ℝ) * x e = z := by
  classical
  set row : ι → (κ → ℝ) := fun c e => (a c e : ℝ) with hrow
  set T : Set (κ → ℝ) := row '' {c | ∑ e, (a c e : ℝ) * x e = b c} with hT
  -- the tight rows span everything
  have hspan : Submodule.span ℝ T = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set d : κ → ℝ := fun e => f (Pi.single e 1) with hd
    have hfd : ∀ v : κ → ℝ, f v = ∑ e, v e * d e := by
      intro v
      conv_lhs => rw [show v = ∑ e, v e • (Pi.single e (1:ℝ) : κ → ℝ) by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; simp [hd, smul_eq_mul]
    have hd0 := tight_rigid a b hx d (fun c hc => by
      have hmem : row c ∈ Submodule.span ℝ T := Submodule.subset_span ⟨c, hc, rfl⟩
      have := hfle hmem
      rw [LinearMap.mem_ker, hfd] at this
      simpa [hrow] using this)
    apply hf0
    apply LinearMap.ext
    intro v
    rw [hfd]; simp [hd0]
  obtain ⟨B, hBT, hBspan, hBli⟩ := exists_linearIndependent ℝ T
  rw [hspan] at hBspan
  have hBfin : B.Finite := Set.Finite.subset (Set.finite_range row |>.subset
    (fun v hv => by obtain ⟨c, _, rfl⟩ := hv; exact ⟨c, rfl⟩)) hBT
  haveI : Fintype B := hBfin.fintype
  set basis := Module.Basis.mk hBli (by rw [Subtype.range_coe_subtype, setOf_mem_eq, hBspan])
  have hcard : Fintype.card B = Fintype.card κ := by
    have := Module.finrank_eq_card_basis basis
    rw [Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  set σ : κ ≃ B := Fintype.equivOfCardEq hcard.symm
  -- choose the constraint behind each basis row
  have hch : ∀ v : B, ∃ c, ∑ e, (a c e : ℝ) * x e = b c ∧ row c = v := by
    intro v; obtain ⟨c, hc, h⟩ := hBT v.2; exact ⟨c, hc, h⟩
  choose cc hcc using hch
  set M : Matrix κ κ ℤ := fun i j => a (cc (σ i)) j with hM
  set bv : κ → ℤ := fun i => b (cc (σ i)) with hbv
  set MR : Matrix κ κ ℝ := M.map (Int.castRingHom ℝ) with hMR
  have hrows : ∀ i, MR i = ((σ i : B) : κ → ℝ) := by
    intro i; ext j
    rw [← (hcc (σ i)).2]
    rfl
  have hMRx : MR *ᵥ x = fun i => (bv i : ℝ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hMR, hM, hbv, Matrix.map_apply, eq_intCast]
    exact (hcc (σ i)).1
  -- invertibility
  have hli : LinearIndependent ℝ MR.row := by
    have : MR.row = (fun v : B => (v : κ → ℝ)) ∘ σ := by
      ext i j; simp [Matrix.row, hrows]
    rw [this]
    exact hBli.comp σ σ.injective
  have hunit := (Matrix.linearIndependent_rows_iff_isUnit).mp hli
  have hdetR : MR.det ≠ 0 := by
    rw [Matrix.isUnit_iff_isUnit_det] at hunit; exact hunit.ne_zero
  have hdetZ : M.det ≠ 0 := by
    intro h; apply hdetR
    have := RingHom.map_det (Int.castRingHom ℝ) M
    rw [h, map_zero] at this
    exact this.symm
  -- Cramer
  have hcr : MR.det • x = MR.adjugate *ᵥ fun i => (bv i : ℝ) := by
    rw [← hMRx, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hdetZ, ?_, fun e => ?_⟩
  · have := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := 1) (fun i j => ha _ _)
    simp only [one_pow, nsmul_eq_mul, mul_one] at this
    have h2 : (M.det.natAbs : ℤ) ≤ (Fintype.card κ).factorial := by
      rw [Int.natCast_natAbs]; exact_mod_cast this
    exact_mod_cast h2
  · have he := congrFun hcr e
    simp only [Pi.smul_apply, smul_eq_mul] at he
    have hadj : MR.adjugate = M.adjugate.map (Int.castRingHom ℝ) :=
      (RingHom.map_adjugate (Int.castRingHom ℝ) M).symm
    rw [hadj] at he
    have hdet : MR.det = (M.det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [hdet] at he
    refine ⟨(if 0 ≤ M.det then 1 else -1) * (M.adjugate *ᵥ bv) e, ?_⟩
    have hval : ((M.adjugate.map (Int.castRingHom ℝ)) *ᵥ fun i => (bv i : ℝ)) e =
        ((M.adjugate *ᵥ bv) e : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hval] at he
    have hq : ((M.det.natAbs : ℕ) : ℝ) = |(M.det : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hq]
    rcases le_or_gt 0 M.det with h | h
    · rw [if_pos h, abs_of_nonneg (by exact_mod_cast h), he]; push_cast; ring
    · rw [if_neg (not_le.mpr h), abs_of_neg (by exact_mod_cast h), neg_mul, he]; push_cast; ring

end vertices


section edges

/-- the edge between two distinct vertices -/
def edge (i j : Fin n) (h : i ≠ j) : Edge n :=
  if hij : i < j then ⟨(i, j), hij⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h)⟩

lemma entry_eq (x : Edge n → ℝ) {i j : Fin n} (h : i ≠ j) : entry x i j = x (edge i j h) := by
  unfold entry edge
  by_cases hij : i < j
  · rw [dif_pos hij, dif_pos hij]
  · rw [dif_neg hij, dif_neg hij, dif_pos (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))]

lemma entry_self (x : Edge n → ℝ) (i : Fin n) : entry x i i = 0 := by
  unfold entry; simp

lemma edge_eq_iff {i j p q : Fin n} (h : i ≠ j) (h' : p ≠ q) :
    edge i j h = edge p q h' ↔ (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by
  unfold edge
  constructor
  · intro he
    split_ifs at he with h1 h2 h2 <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at he <;>
      first | exact Or.inl ⟨he.1, he.2⟩ | exact Or.inr ⟨he.2, he.1⟩ |
        exact Or.inr ⟨he.1.symm ▸ rfl, he.2.symm ▸ rfl⟩ | (exact Or.inl ⟨he.2, he.1⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · rfl
      · rfl
      · exact absurd (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h)) h2

end edges

section hdesc
open Classical

/-- the closed truncated cone -/
def Pc (n : ℕ) : Set (Edge n → ℝ) := metricCone n ∩ {x | ∑ e, x e ≤ 1}

abbrev Idx (n : ℕ) := Edge n ⊕ (Fin n × Fin n × Fin n) ⊕ Unit

def distinct3 (t : Fin n × Fin n × Fin n) : Prop := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- integer rows of the H-description -/
def rowA : Idx n → Edge n → ℤ
  | .inl e => fun e' => if e' = e then -1 else 0
  | .inr (.inl t) => fun e => if h : distinct3 t then
      ((if e = edge t.1 t.2.1 h.1 then 1 else 0) - (if e = edge t.1 t.2.2 h.2.1 then 1 else 0) -
        (if e = edge t.2.2 t.2.1 (Ne.symm h.2.2) then 1 else 0)) else 0
  | .inr (.inr _) => fun _ => 1

def rowB : Idx n → ℤ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

lemma entry_nonneg {x : Edge n → ℝ} (hx : ∀ e, 0 ≤ x e) (i j : Fin n) : 0 ≤ entry x i j := by
  unfold entry; split_ifs <;> first | exact hx _ | exact le_rfl

lemma rowA_bound : ∀ (c : Idx n) (e : Edge n), |rowA c e| ≤ 1 := by
  intro c e
  rcases c with e0 | t | u
  · simp only [rowA]; split_ifs <;> simp
  · simp only [rowA]
    by_cases h : distinct3 t
    · rw [dif_pos h]
      obtain ⟨h1, h2, h3⟩ := h
      have e12 : edge t.1 t.2.1 h1 ≠ edge t.1 t.2.2 h2 := by rw [Ne, edge_eq_iff]; grind
      have e13 : edge t.1 t.2.1 h1 ≠ edge t.2.2 t.2.1 (Ne.symm h3) := by rw [Ne, edge_eq_iff]; grind
      have e23 : edge t.1 t.2.2 h2 ≠ edge t.2.2 t.2.1 (Ne.symm h3) := by rw [Ne, edge_eq_iff]; grind
      split_ifs with a b c <;> simp_all
    · rw [dif_neg h]; simp
  · simp [rowA]

lemma Pc_eq : Pc n = HP (rowA (n := n)) rowB := by
  ext x
  simp only [Pc, metricCone, triangle, HP, mem_inter_iff, mem_setOf_eq]
  constructor
  · rintro ⟨⟨h0, htri⟩, hs⟩ c
    rcases c with e0 | t | u
    · simp only [rowA, rowB]
      rw [Finset.sum_eq_single e0 (fun e _ he => by simp [he]) (by simp)]
      simp; exact h0 e0
    · simp only [rowA, rowB]
      by_cases h : distinct3 t
      · simp only [dif_pos h]
        have hsum : ∑ e, ((((if e = edge t.1 t.2.1 h.1 then 1 else 0) -
            (if e = edge t.1 t.2.2 h.2.1 then 1 else 0) -
            (if e = edge t.2.2 t.2.1 (Ne.symm h.2.2) then 1 else 0) : ℤ) : ℝ)) * x e =
            entry x t.1 t.2.1 - entry x t.1 t.2.2 - entry x t.2.2 t.2.1 := by
          rw [entry_eq x h.1, entry_eq x h.2.1, entry_eq x (Ne.symm h.2.2)]
          push_cast
          simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hsum]
        have := htri t.1 t.2.1 t.2.2
        push_cast; linarith
      · simp [dif_neg h]
    · simp only [rowA, rowB]; push_cast; simpa using hs
  · intro hc
    have h0 : ∀ e, 0 ≤ x e := by
      intro e0
      have := hc (.inl e0)
      simp only [rowA, rowB] at this
      rw [Finset.sum_eq_single e0 (fun e _ he => by simp [he]) (by simp)] at this
      simp at this; linarith
    refine ⟨⟨h0, fun i j k => ?_⟩, ?_⟩
    · by_cases h : distinct3 (i, j, k)
      · have := hc (.inr (.inl (i, j, k)))
        simp only [rowA, rowB, dif_pos h] at this
        rw [entry_eq x h.1, entry_eq x h.2.1, entry_eq x (Ne.symm h.2.2)]
        push_cast at this
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
        linarith
      · simp only [distinct3, not_and_or, not_not] at h
        rcases h with rfl | rfl | rfl
        · rw [entry_self]
          exact add_nonneg (entry_nonneg h0 _ _) (entry_nonneg h0 _ _)
        · rw [entry_self, zero_add]
        · rw [entry_self, add_zero]
    · have := hc (.inr (.inr ()))
      simp only [rowA, rowB] at this
      push_cast at this
      simpa using this

/-- vertices of the truncated cone become lattice points after dilation by `D` -/
theorem vertex_lattice {v : Edge n → ℝ} (hv : v ∈ (Pc n).extremePoints ℝ) (e : Edge n) :
    ∃ z : ℤ, (dilation n : ℝ) * v e = z := by
  rw [Pc_eq] at hv
  obtain ⟨q, hq0, hqle, hz⟩ := vertex_denom rowA rowB rowA_bound hv
  obtain ⟨z, hz⟩ := hz e
  have hdvd : q ∣ dilation n := by
    unfold dilation edges; exact Nat.dvd_factorial hq0 hqle
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨k * z, ?_⟩
  rw [hk]; push_cast; rw [← hz]; ring

end hdesc

section vpoly

lemma Pc_bound {x : Edge n → ℝ} (hx : x ∈ Pc n) (e : Edge n) : 0 ≤ x e ∧ x e ≤ 1 := by
  refine ⟨hx.1.1 e, ?_⟩
  have := Finset.single_le_sum (fun e' _ => hx.1.1 e') (Finset.mem_univ e)
  have h2 : ∑ e, x e ≤ 1 := hx.2
  linarith

lemma Pc_compact (n : ℕ) : IsCompact (Pc n) := by
  have hcl : IsClosed (Pc n) :=
    (cone_closed n).inter (isClosed_le (by fun_prop) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_Icc (0 : Edge n → ℝ) 1).subset fun x hx => ?_
  exact ⟨fun e => (Pc_bound hx e).1, fun e => (Pc_bound hx e).2⟩

lemma Pc_convex (n : ℕ) : Convex ℝ (Pc n) := by
  rw [Pc_eq]
  unfold HP
  simp only [setOf_forall]
  refine convex_iInter fun c => ?_
  have : {x : Edge n → ℝ | ∑ e, (rowA c e : ℝ) * x e ≤ rowB c} =
      {x | (∑ e, (rowA c e : ℝ) • (LinearMap.proj (R := ℝ) (φ := fun _ : Edge n => ℝ) e)) x
        ≤ rowB c} := by
    ext x; simp [smul_eq_mul]
  rw [this]
  exact convex_halfSpace_le (LinearMap.isLinear _) _

lemma ext_finite (n : ℕ) : ((Pc n).extremePoints ℝ).Finite := by
  refine (Set.finite_range fun z : Edge n → Fin (dilation n + 1) =>
    fun e => ((z e : ℕ) : ℝ) / dilation n).subset fun v hv => ?_
  have hD : (0:ℝ) < dilation n := by unfold dilation; exact_mod_cast Nat.factorial_pos _
  have hz : ∀ e, ∃ k : ℕ, k ≤ dilation n ∧ (dilation n : ℝ) * v e = k := by
    intro e
    obtain ⟨z, hz⟩ := vertex_lattice hv e
    have hb := Pc_bound hv.1 e
    have h0 : (0:ℝ) ≤ z := by rw [← hz]; exact mul_nonneg hD.le hb.1
    have h1 : (z:ℝ) ≤ dilation n := by rw [← hz]; nlinarith [hb.2]
    refine ⟨z.toNat, ?_, ?_⟩
    · have : z ≤ dilation n := by exact_mod_cast h1
      omega
    · rw [hz]; have : (0:ℤ) ≤ z := by exact_mod_cast h0
      exact_mod_cast (Int.toNat_of_nonneg this).symm
  choose k hk using hz
  refine ⟨fun e => ⟨k e, Nat.lt_succ_of_le (hk e).1⟩, ?_⟩
  ext e
  simp only
  rw [← (hk e).2]; field_simp

theorem Pc_hull (n : ℕ) : Pc n = convexHull ℝ ((Pc n).extremePoints ℝ) := by
  have h := closure_convexHull_extremePoints (Pc_compact n) (Pc_convex n)
  rw [((ext_finite n).isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h
  exact h.symm

end vpoly

lemma entry_cast (x : Edge n → ℕ) (i j : Fin n) :
    entry (fun e => (x e : ℝ)) i j = ((entry x i j : ℕ) : ℝ) := by
  unfold entry; split_ifs <;> simp

/-- lattice points of the dilate `N • Pc` are counted by `latticeCount` -/
lemma count_eq (N : ℕ) :
    Nat.card {z : Edge n → ℤ // (fun e => (z e : ℝ)) ∈ (N : ℝ) • Pc n} = latticeCount n N := by
  classical
  have hmem : ∀ z : Edge n → ℤ, (fun e => (z e : ℝ)) ∈ (N : ℝ) • Pc n ↔
      (∀ e, 0 ≤ z e) ∧ ∑ e, z e ≤ N ∧ triangle (fun e => (z e : ℝ)) := by
    intro z
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hne : (Pc n).Nonempty := ⟨0, ⟨⟨fun e => le_rfl, fun i j k => by
          simp [entry]⟩, by simp⟩⟩
      rw [Nat.cast_zero, Set.zero_smul_set hne, Set.mem_zero]
      constructor
      · intro h
        have hz : ∀ e, z e = 0 := fun e => by have := congrFun h e; simpa using this
        refine ⟨fun e => by rw [hz e], by simp [hz], fun i j k => ?_⟩
        have hf : (fun e => (z e : ℝ)) = fun _ => (0:ℝ) := by ext e; simp [hz e]
        rw [hf]; simp [entry]
      · rintro ⟨h0, hs, _⟩
        ext e
        have h1 := Finset.single_le_sum (fun e' _ => h0 e') (Finset.mem_univ e)
        simp only [Nat.cast_zero] at hs
        have : z e = 0 := by linarith [h0 e]
        simp [this]
    · have hNr : (0:ℝ) < N := by exact_mod_cast hN
      rw [mem_smul_set_iff_inv_smul_mem₀ hNr.ne', Pc, mem_inter_iff, ← cone_smul (inv_pos.mpr hNr)]
      simp only [metricCone, mem_setOf_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      constructor
      · rintro ⟨⟨h0, ht⟩, hs⟩
        refine ⟨fun e => by exact_mod_cast h0 e, ?_, ht⟩
        rw [inv_mul_le_iff₀ hNr, mul_one] at hs
        exact_mod_cast hs
      · rintro ⟨h0, hs, ht⟩
        refine ⟨⟨fun e => by exact_mod_cast h0 e, ht⟩, ?_⟩
        rw [inv_mul_le_iff₀ hNr, mul_one]
        exact_mod_cast hs
  have hb : ∀ z : Edge n → ℤ, (∀ e, 0 ≤ z e) → ∑ e, z e ≤ N → ∀ e, (z e).toNat < N + 1 := by
    intro z h0 hs e
    have := Finset.single_le_sum (fun e' _ => h0 e') (Finset.mem_univ e)
    omega
  unfold latticeCount
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun z => ⟨fun e => ⟨(z.1 e).toNat, hb z.1 ((hmem z.1).mp z.2).1
          ((hmem z.1).mp z.2).2.1 e⟩, ?_⟩
      invFun := fun x => ⟨fun e => ((x.1 e : ℕ) : ℤ), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨h0, hs, ht⟩ := (hmem z.1).mp z.2
    have hz : ∀ e, ((z.1 e).toNat : ℤ) = z.1 e := fun e => Int.toNat_of_nonneg (h0 e)
    refine ⟨?_, ?_⟩
    · have : (∑ e, ((z.1 e).toNat : ℤ)) ≤ N := by simp only [hz]; exact hs
      exact_mod_cast this
    · intro i j k
      have := ht i j k
      have hc : (fun e => (z.1 e : ℝ)) = fun e => (((z.1 e).toNat : ℕ) : ℝ) := by
        ext e; exact_mod_cast (hz e).symm
      rw [hc, entry_cast, entry_cast, entry_cast] at this
      exact_mod_cast this
  · obtain ⟨hs, ht⟩ := x.2
    refine (hmem _).mpr ⟨fun e => by positivity, by exact_mod_cast hs, fun i j k => ?_⟩
    have := ht i j k
    have hc : (fun e => (((x.1 e : ℕ) : ℤ) : ℝ)) = fun e => ((x.1 e : ℕ) : ℝ) := by
      ext e; simp
    rw [hc, entry_cast, entry_cast, entry_cast]
    exact_mod_cast this
  · intro z
    obtain ⟨h0, _, _⟩ := (hmem z.1).mp z.2
    ext e; simp [Int.toNat_of_nonneg (h0 e)]
  · intro x
    ext e; simp

lemma sum_level_null {κ : Type*} [Fintype κ] (c : ℝ) (hc : c ≠ 0) :
    volume {x : κ → ℝ | ∑ e, x e = c} = 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨e0⟩⟩
  · have : {x : κ → ℝ | ∑ e, x e = c} = ∅ := by
      ext x; simp only [mem_setOf_eq, Finset.univ_eq_empty, Finset.sum_empty, mem_empty_iff_false,
        iff_false]; exact fun h => hc h.symm
    rw [this, measure_empty]
  · set ℓ : (κ → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i with hℓ
    have hℓa : ∀ h, ℓ h = ∑ i, h i := by intro h; simp [hℓ]
    set q : κ → ℝ := Pi.single e0 c with hq
    have hqs : ∑ i, q i = c := by simp [hq]
    have hset : {x : κ → ℝ | ∑ e, x e = c} =
        (fun h => h + (-q)) ⁻¹' (LinearMap.ker ℓ : Set (κ → ℝ)) := by
      ext h
      simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hℓa,
        Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, hqs]
      constructor <;> intro h1 <;> linarith
    rw [hset, measure_preimage_add_right]
    apply Measure.addHaar_submodule
    intro htop
    have : (Pi.single e0 (1:ℝ) : κ → ℝ) ∈ LinearMap.ker ℓ := by rw [htop]; trivial
    simp [hℓa] at this

lemma vol_Pc_eq (n : ℕ) : volume (Pc n) = volume (P n) := by
  apply le_antisymm
  · calc volume (Pc n) ≤ volume (P n ∪ {x : Edge n → ℝ | ∑ e, x e = 1}) := by
          refine measure_mono fun x hx => ?_
          rcases lt_or_eq_of_le (show ∑ e, x e ≤ 1 from hx.2) with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr h
      _ ≤ volume (P n) + volume {x : Edge n → ℝ | ∑ e, x e = 1} := measure_union_le _ _
      _ = volume (P n) := by rw [sum_level_null 1 one_ne_zero, add_zero]
  · exact measure_mono fun x hx => ⟨hx.1, show ∑ e, x e ≤ 1 from le_of_lt hx.2⟩


section dpspan

/-- arrays whose entries all lie between `a` and `2a` are metrics -/
lemma mem_cone_of_bounds {a : ℝ} (ha : 0 ≤ a) {x : Edge n → ℝ}
    (hx : ∀ e, a ≤ x e ∧ x e ≤ 2 * a) : x ∈ metricCone n := by
  have h0 : ∀ e, 0 ≤ x e := fun e => ha.trans (hx e).1
  refine ⟨h0, fun i j k => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [entry_self]
    exact add_nonneg (entry_nonneg h0 _ _) (entry_nonneg h0 _ _)
  by_cases hki : k = i
  · subst hki; rw [entry_self, zero_add]
  by_cases hkj : k = j
  · subst hkj; rw [entry_self, add_zero]
  have hik : i ≠ k := fun h => hki h.symm
  rw [entry_eq x hij, entry_eq x hik, entry_eq x hkj]
  have h1 := (hx (edge i j hij)).2
  have h2 := (hx (edge i k hik)).1
  have h3 := (hx (edge k j hkj)).1
  linarith

/-- the homogenized vertices of `D • Pc` span the whole space -/
lemma DP_span (V : Finset (Edge n → ℤ))
    (hhull : convexHull ℝ ((fun v : Edge n → ℤ => fun e => (v e : ℝ)) '' (V : Set (Edge n → ℤ))) =
      (dilation n : ℝ) • Pc n) :
    Submodule.span ℝ (Set.range (fun v : V => homR 1 (fun e => ((v.1 e : ℤ) : ℝ)))) = ⊤ := by
  classical
  set M := Submodule.span ℝ (Set.range (fun v : V => homR 1 (fun e => ((v.1 e : ℤ) : ℝ))))
    with hM
  have hD : (0:ℝ) < dilation n := by unfold dilation; exact_mod_cast Nat.factorial_pos _
  have hmem : ∀ y ∈ Pc n, homR 1 ((dilation n : ℝ) • y) ∈ M := by
    intro y hy
    have hx : (dilation n : ℝ) • y ∈ convexHull ℝ
        ((fun v : Edge n → ℤ => fun e => (v e : ℝ)) '' (V : Set (Edge n → ℤ))) := by
      rw [hhull]; exact Set.smul_mem_smul_set hy
    obtain ⟨c, hc0, hc1, hc⟩ := (conv_iff V _).mp hx
    have : homR 1 ((dilation n : ℝ) • y) = ∑ i, c i • homR 1 (fun e => ((i.1 e : ℤ) : ℝ)) := by
      rw [← hc]; ext o; cases o
      · simp only [homR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Option.elim, mul_one]
        rw [hc1]
      · simp [homR, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set m := Fintype.card (Edge n) with hm
  set c : ℝ := 1 / ((m : ℝ) + 1) with hcdef
  have hc : 0 < c := by positivity
  have hcm : c * ((m : ℝ) + 1) = 1 := by rw [hcdef]; field_simp
  have hzero : (0 : Edge n → ℝ) ∈ Pc n :=
    ⟨mem_cone_of_bounds le_rfl (fun e => by simp), by simp⟩
  have hyc : (fun _ : Edge n => c) ∈ Pc n := by
    refine ⟨mem_cone_of_bounds hc.le (fun e => ⟨le_rfl, by linarith⟩), ?_⟩
    show ∑ _e : Edge n, c ≤ 1
    rw [Finset.sum_const, Finset.card_univ, ← hm, nsmul_eq_mul]
    nlinarith
  have hye : ∀ e : Edge n, (fun e' : Edge n => c * (1 + if e' = e then 1 else 0)) ∈ Pc n := by
    intro e
    refine ⟨mem_cone_of_bounds hc.le (fun e' => ?_), ?_⟩
    · split_ifs <;> constructor <;> linarith
    · show ∑ e' : Edge n, c * (1 + if e' = e then 1 else 0) ≤ 1
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, ← hm,
        nsmul_eq_mul, mul_one]
      linarith
  have hb : ∀ o : Option (Edge n), (fun j => if o = j then (1:ℝ) else 0) ∈ M := by
    intro o
    cases o with
    | none =>
      have := hmem 0 hzero
      convert this using 1
      ext o; cases o <;> simp [homR]
    | some e =>
      have hdiff := M.sub_mem (hmem _ (hye e)) (hmem _ hyc)
      have heq : homR 1 ((dilation n : ℝ) • fun e' : Edge n => c * (1 + if e' = e then 1 else 0)) -
          homR 1 ((dilation n : ℝ) • fun _ : Edge n => c) =
            ((dilation n : ℝ) * c) • (fun j => if some e = j then (1:ℝ) else 0) := by
        ext o; cases o with
        | none => simp [homR]
        | some e' =>
          by_cases h : e' = e
          · subst h; simp [homR]; ring
          · have h' : ¬ (some e = some e') := fun hh => h (Option.some.inj hh).symm
            simp [homR, h, h']
      rw [heq] at hdiff
      have := M.smul_mem ((dilation n : ℝ) * c)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this
  rw [eq_top_iff]
  intro x _
  rw [pi_eq_sum_univ x]
  exact Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (hb o)

end dpspan


theorem ehrhart_DP (n : ℕ) : ∃ p : Polynomial ℝ, p.natDegree ≤ edges n ∧
    (∀ j : ℕ, p.eval (j : ℝ) = (latticeCount n (j * dilation n) : ℝ)) ∧
    p.coeff (edges n) = (dilation n : ℝ) ^ edges n * (volume (P n)).toReal := by
  classical
  have hD : (0:ℝ) < dilation n := by unfold dilation; exact_mod_cast Nat.factorial_pos _
  set E := (Pc n).extremePoints ℝ with hE
  have hfin := ext_finite n
  set V : Finset (Edge n → ℤ) :=
    hfin.toFinset.image (fun v => fun e => round ((dilation n : ℝ) * v e)) with hV
  have hcast : (fun v : Edge n → ℤ => fun e => (v e : ℝ)) '' (V : Set (Edge n → ℤ)) =
      (dilation n : ℝ) • E := by
    ext y
    simp only [hV, Finset.coe_image, Set.Finite.coe_toFinset, mem_image, mem_smul_set,
      smul_eq_mul]
    constructor
    · rintro ⟨z, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨v, hv, ?_⟩
      ext e
      obtain ⟨k, hk⟩ := vertex_lattice hv e
      simp only [Pi.smul_apply, smul_eq_mul, hk, round_intCast]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun e => round ((dilation n : ℝ) * v e), ⟨v, hv, rfl⟩, ?_⟩
      ext e
      obtain ⟨k, hk⟩ := vertex_lattice hv e
      simp only [Pi.smul_apply, smul_eq_mul, hk, round_intCast]
  have hhull : convexHull ℝ ((fun v : Edge n → ℤ => fun e => (v e : ℝ)) '' (V : Set (Edge n → ℤ))) =
      (dilation n : ℝ) • Pc n := by
    rw [hcast, convexHull_smul, ← Pc_hull]
  obtain ⟨p, hdeg, hval, hlead⟩ := ehrhart V (DP_span V hhull)
  refine ⟨p, hdeg, fun j => ?_, ?_⟩
  · rw [hval j, hhull, smul_smul, ← Nat.cast_mul, count_eq]
  · unfold edges
    rw [hlead, hhull, Measure.addHaar_smul, Module.finrank_fintype_fun_eq_card, vol_Pc_eq,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity)]


theorem main_proof : ∀ (n : ℕ) (rate : ℝ), 0 < rate →
      exponentialIntegral n rate =
        (∑ j ∈ Finset.range (edges n + 1),
          (-1 : ℝ)^(edges n - j) * ((edges n).choose j : ℝ) *
          (latticeCount n (j * dilation n) : ℝ)) /
        (((dilation n : ℝ) * rate)^(edges n)) := by
  intro n r hr
  obtain ⟨p, hdeg, hval, hlead⟩ := ehrhart_DP n
  have hsum : (∑ j ∈ Finset.range (edges n + 1),
      (-1 : ℝ)^(edges n - j) * ((edges n).choose j : ℝ) * (latticeCount n (j * dilation n) : ℝ)) =
      ((edges n).factorial : ℝ) * ((dilation n : ℝ) ^ edges n * (volume (P n)).toReal) := by
    rw [← hlead, ← fd_poly p (edges n) hdeg]
    exact Finset.sum_congr rfl fun j _ => by rw [hval]
  rw [hsum, exp_side r hr]
  have hD : (0:ℝ) < dilation n := by unfold dilation; exact_mod_cast Nat.factorial_pos _
  unfold edges
  rw [mul_pow]
  field_simp

end OMA.P_mo_10885

theorem OMA.rootSolution_mo_10885 : type_of% @OMA.S_mo_10885.main := by
  exact OMA.P_mo_10885.main_proof

theorem OMA.solution : OMA.R_mo_10885_R1.H1 :=
  fun n => by
    obtain ⟨p, hd, hv, -⟩ := OMA.P_mo_10885.ehrhart_DP n
    exact ⟨p, hd, hv⟩
