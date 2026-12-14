import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.Nonneg.Floor
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


namespace WilfKunzTail

open scoped BigOperators
open Classical

/-
# Section 1: Genuine Numerical Semigroups, Invariants, and Minimal Generators

A numerical semigroup is an additive submonoid `S : AddSubmonoid ℕ` whose complement in `ℕ`
is finite. We formalize its conductor `c(S)`, left element count `n(S) = |S ∩ [0, c(S))|`,
multiplicity `m(S)`, unique minimal generating set `minGens S`, and embedding dimension `e(S)`.
-/

/-- A numerical semigroup is a cofinite additive submonoid of `ℕ`. -/
def IsNumericalSemigroup (S : AddSubmonoid ℕ) : Prop :=
  (Set.univ \ (S : Set ℕ)).Finite

theorem isNumericalSemigroup_iff_eventually_mem (S : AddSubmonoid ℕ) :
    IsNumericalSemigroup S ↔ ∃ K : ℕ, ∀ x : ℕ, K ≤ x → x ∈ S := by
  constructor
  · intro hS
    refine ⟨hS.toFinset.sup id + 1, ?_⟩
    intro x hx
    by_contra hxS
    have hmem : x ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨Set.mem_univ x, hxS⟩
    have hle : x ≤ hS.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  · rintro ⟨K, hK⟩
    refine (Set.finite_lt_nat K).subset ?_
    intro x hx
    have hxnot : x ∉ S := hx.2
    change x < K
    by_contra hge
    exact hxnot (hK x (Nat.le_of_not_lt hge))

/-- The conductor `c(S)`: the least `c : ℕ` such that every `x ≥ c` belongs to `S`. -/
noncomputable def conductor (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  Nat.find ((isNumericalSemigroup_iff_eventually_mem S).mp hS)

theorem mem_of_conductor_le (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {x : ℕ} (hx : conductor S hS ≤ x) : x ∈ S :=
  Nat.find_spec ((isNumericalSemigroup_iff_eventually_mem S).mp hS) x hx

theorem conductor_le_of_forall_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {K : ℕ} (hK : ∀ x : ℕ, K ≤ x → x ∈ S) : conductor S hS ≤ K :=
  Nat.find_min' ((isNumericalSemigroup_iff_eventually_mem S).mp hS) hK

theorem conductor_sub_one_not_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : conductor S hS - 1 ∉ S := by
  intro hmem
  have hlt : conductor S hS - 1 < conductor S hS := Nat.sub_lt hc Nat.one_pos
  have hnot := Nat.find_min ((isNumericalSemigroup_iff_eventually_mem S).mp hS) hlt
  apply hnot
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hgt
  · exact hmem
  · exact mem_of_conductor_le S hS (by omega)

theorem conductor_eq_zero_iff (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    conductor S hS = 0 ↔ ∀ x : ℕ, x ∈ S := by
  constructor
  · intro hc x
    exact mem_of_conductor_le S hS (by omega)
  · intro hall
    have hle : conductor S hS ≤ 0 := conductor_le_of_forall_mem S hS (fun x _ => hall x)
    omega

/-- The finite set of left (sporadic) elements `S ∩ [0, c(S))`. -/
noncomputable def leftElements (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : Finset ℕ :=
  (Finset.range (conductor S hS)).filter (· ∈ S)

/-- `n(S) = |S ∩ [0, c(S))|`, the number of elements of `S` strictly below the conductor. -/
noncomputable def leftCount (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (leftElements S hS).card

theorem leftCount_le_conductor (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    leftCount S hS ≤ conductor S hS := by
  unfold leftCount leftElements
  calc ((Finset.range (conductor S hS)).filter (· ∈ S)).card
      ≤ (Finset.range (conductor S hS)).card := Finset.card_filter_le _ _
    _ = conductor S hS := Finset.card_range _

theorem leftCount_pos_of_conductor_pos (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : 0 < leftCount S hS := by
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  simp [leftElements, hc, S.zero_mem]

theorem exists_pos_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    ∃ x : ℕ, 0 < x ∧ x ∈ S :=
  ⟨max 1 (conductor S hS), by positivity, mem_of_conductor_le S hS (le_max_right _ _)⟩

/-- The multiplicity `m(S)`: the least positive element of `S`. -/
noncomputable def multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  Nat.find (exists_pos_mem S hS)

theorem multiplicity_pos (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    0 < multiplicity S hS :=
  (Nat.find_spec (exists_pos_mem S hS)).1

theorem multiplicity_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    multiplicity S hS ∈ S :=
  (Nat.find_spec (exists_pos_mem S hS)).2

theorem multiplicity_le_of_pos_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {x : ℕ} (hx0 : 0 < x) (hxS : x ∈ S) : multiplicity S hS ≤ x :=
  Nat.find_min' (exists_pos_mem S hS) ⟨hx0, hxS⟩

theorem multiplicity_eq_one_iff_conductor_eq_zero (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    multiplicity S hS = 1 ↔ conductor S hS = 0 := by
  constructor
  · intro hm
    rw [conductor_eq_zero_iff]
    intro x
    have h1 : 1 ∈ S := hm ▸ multiplicity_mem S hS
    simpa using S.nsmul_mem h1 x
  · intro hc
    have h1 : 1 ∈ S := ((conductor_eq_zero_iff S hS).mp hc) 1
    have hle : multiplicity S hS ≤ 1 := multiplicity_le_of_pos_mem S hS Nat.one_pos h1
    have hpos : 0 < multiplicity S hS := multiplicity_pos S hS
    omega

theorem conductor_ge_multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : multiplicity S hS ≤ conductor S hS :=
  multiplicity_le_of_pos_mem S hS hc (mem_of_conductor_le S hS (le_refl _))

/-- Multiples of `m(S)` below `c(S)` always force `c(S) ≤ m(S) * n(S)`. -/
theorem conductor_le_multiplicity_mul_leftCount (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    conductor S hS ≤ multiplicity S hS * leftCount S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · simp [hc0]
  · let q := (c - 1) / m
    let img := (Finset.range (q + 1)).image (fun k => k * m)
    have hsub : img ⊆ leftElements S hS := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkle : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkm : k * m ≤ c - 1 := by
        calc k * m ≤ q * m := Nat.mul_le_mul_right m hkle
          _ = ((c - 1) / m) * m := rfl
          _ ≤ c - 1 := Nat.div_mul_le_self (c - 1) m
      have hlt : k * m < c := Nat.lt_of_le_of_lt hkm (Nat.sub_lt hcpos Nat.one_pos)
      have hmem : k * m ∈ S := by
        simpa [smul_eq_mul] using S.nsmul_mem (multiplicity_mem S hS) k
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩
    have hinj : Set.InjOn (fun k : ℕ => k * m) (Finset.range (q + 1)) := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hm hab
    have hcard : q + 1 ≤ leftCount S hS := by
      calc q + 1 = (Finset.range (q + 1)).card := (Finset.card_range _).symm
        _ = img.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (leftElements S hS).card := Finset.card_le_card hsub
        _ = leftCount S hS := rfl
    have hdiv : c - 1 < m * (q + 1) := by
      have h1 : m * q + (c - 1) % m = c - 1 := Nat.div_add_mod (c - 1) m
      have h2 : (c - 1) % m < m := Nat.mod_lt (c - 1) hm
      linarith
    have hcle : c ≤ m * (q + 1) := by omega
    exact le_trans hcle (Nat.mul_le_mul_left m hcard)

/-- An irreducible (minimal) positive generator of `S`: a positive element of `S` not
expressible as a sum of two positive elements of `S`. -/
def IsMinimalGen (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∈ S ∧ ∀ a b : ℕ, a ∈ S → b ∈ S → 0 < a → 0 < b → x ≠ a + b

theorem isMinimalGen_lt_bound (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) {x : ℕ} (hx : IsMinimalGen S x) :
    x < conductor S hS + multiplicity S hS + 1 := by
  by_contra hge
  have hm_pos : 0 < multiplicity S hS := multiplicity_pos S hS
  have hm_mem : multiplicity S hS ∈ S := multiplicity_mem S hS
  have hdiff_ge : conductor S hS ≤ x - multiplicity S hS := by omega
  have hdiff_pos : 0 < x - multiplicity S hS := by omega
  have hdiff_mem : x - multiplicity S hS ∈ S := mem_of_conductor_le S hS hdiff_ge
  exact hx.2.2 (x - multiplicity S hS) (multiplicity S hS) hdiff_mem hm_mem hdiff_pos hm_pos
    (by omega)

/-- The unique finite minimal generating set of a numerical semigroup `S`. -/
noncomputable def minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : Finset ℕ :=
  (Finset.range (conductor S hS + multiplicity S hS + 1)).filter (IsMinimalGen S)

theorem mem_minGens_iff (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {x : ℕ} :
    x ∈ minGens S hS ↔ IsMinimalGen S x := by
  unfold minGens
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨isMinimalGen_lt_bound S hS h, h⟩⟩

/-- The minimal generators generate `S` as an `AddSubmonoid ℕ`. -/
theorem closure_minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    AddSubmonoid.closure (minGens S hS : Set ℕ) = S := by
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    intro x hx
    have hx' : x ∈ minGens S hS := hx
    exact ((mem_minGens_iff S hS).mp hx').2.1
  · intro x hxS
    induction x using Nat.strong_induction_on with
    | h x ih =>
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · exact (AddSubmonoid.closure _).zero_mem
      · by_cases hmin : IsMinimalGen S x
        · exact AddSubmonoid.subset_closure ((mem_minGens_iff S hS).mpr hmin)
        · unfold IsMinimalGen at hmin
          push Not at hmin
          rcases hmin hxpos hxS with ⟨a, b, haS, hbS, hapos, hbpos, hsum⟩
          rw [hsum]
          exact (AddSubmonoid.closure _).add_mem (ih a (by omega) haS) (ih b (by omega) hbS)

/-- Uniqueness/minimality: every generating set `G` of `S` contains `minGens S hS`. -/
theorem minGens_subset_of_closure_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {G : Set ℕ} (hG : AddSubmonoid.closure G = S) :
    (minGens S hS : Set ℕ) ⊆ G := by
  intro x hx
  have hxmin : IsMinimalGen S x := (mem_minGens_iff S hS).mp hx
  have hx0pos : 0 < x := hxmin.1
  have hxcl : x ∈ AddSubmonoid.closure G := hG.symm ▸ hxmin.2.1
  have hprop : ∀ y ∈ AddSubmonoid.closure G, y = 0 ∨ y ∈ G ∨
      ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ y = a + b := by
    intro y hy
    refine AddSubmonoid.closure_induction
      (fun g hg => Or.inr (Or.inl hg))
      (Or.inl rfl)
      (fun u v hu hv ihu ihv => ?_) hy
    have huS : u ∈ S := hG ▸ hu
    have hvS : v ∈ S := hG ▸ hv
    rcases Nat.eq_zero_or_pos u with rfl | hupos
    · simpa using ihv
    · rcases Nat.eq_zero_or_pos v with rfl | hvpos
      · simpa using ihu
      · exact Or.inr (Or.inr ⟨u, v, huS, hvS, hupos, hvpos, rfl⟩)
  rcases hprop x hxcl with hx0 | hxG | ⟨a, b, haS, hbS, hapos, hbpos, hsum⟩
  · omega
  · exact hxG
  · exact False.elim (hxmin.2.2 a b haS hbS hapos hbpos hsum)

theorem multiplicity_mem_minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    multiplicity S hS ∈ minGens S hS := by
  rw [mem_minGens_iff]
  refine ⟨multiplicity_pos S hS, multiplicity_mem S hS, ?_⟩
  intro a b haS hbS hapos hbpos hsum
  have ha := multiplicity_le_of_pos_mem S hS hapos haS
  have hb := multiplicity_le_of_pos_mem S hS hbpos hbS
  omega

/-- Embedding dimension `e(S) = |minGens S|`, the cardinality of the unique minimal
generating set of `S`. -/
noncomputable def embeddingDim (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (minGens S hS).card

theorem one_le_embeddingDim (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    1 ≤ embeddingDim S hS :=
  Finset.card_pos.mpr ⟨multiplicity S hS, multiplicity_mem_minGens S hS⟩

/-- Distinct minimal generators of `S` live in distinct residue classes modulo `m(S)`. -/
theorem minGens_mod_multiplicity_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    Set.InjOn (fun g => g % multiplicity S hS) (minGens S hS : Set ℕ) := by
  have haux : ∀ {x y : ℕ}, x ∈ minGens S hS → y ∈ minGens S hS →
      x % multiplicity S hS = y % multiplicity S hS → x < y → False := by
    intro x y hx hy hmod hlt
    have hxmin : IsMinimalGen S x := (mem_minGens_iff S hS).mp hx
    have hymin : IsMinimalGen S y := (mem_minGens_iff S hS).mp hy
    set m := multiplicity S hS
    have hmpos : 0 < m := multiplicity_pos S hS
    have hmmem : m ∈ S := multiplicity_mem S hS
    have hqx : m * (x / m) + x % m = x := Nat.div_add_mod x m
    have hqy : m * (y / m) + y % m = y := Nat.div_add_mod y m
    have hqlt : x / m < y / m := by
      by_contra hge
      have h1 : m * (y / m) ≤ m * (x / m) := Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)
      omega
    let k := y / m - x / m
    have hkpos : 0 < k := by omega
    have hy_eq : y = x + m * k := by
      have : m * k = m * (y / m) - m * (x / m) := Nat.mul_sub_left_distrib m (y / m) (x / m)
      have hle : m * (x / m) ≤ m * (y / m) := Nat.mul_le_mul_left m (Nat.le_of_lt hqlt)
      omega
    have hkm_pos : 0 < m * k := Nat.mul_pos hmpos hkpos
    have hkm_mem : m * k ∈ S := by
      simpa [smul_eq_mul, mul_comm] using S.nsmul_mem hmmem k
    exact hymin.2.2 x (m * k) hxmin.2.1 hkm_mem hxmin.1 hkm_pos hy_eq
  intro x hx y hy hmod
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact False.elim (haux hx hy hmod hlt)
  · rfl
  · exact False.elim (haux hy hx hmod.symm hgt)

theorem embeddingDim_le_multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    embeddingDim S hS ≤ multiplicity S hS := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  have hsub : (minGens S hS).image (fun g => g % m) ⊆ Finset.range m := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨g, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt g hm)
  calc embeddingDim S hS
      = (minGens S hS).card := rfl
    _ = ((minGens S hS).image (fun g => g % m)).card :=
        (Finset.card_image_of_injOn (minGens_mod_multiplicity_injOn S hS)).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

theorem embeddingDim_eq_one_iff_conductor_eq_zero (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    embeddingDim S hS = 1 ↔ conductor S hS = 0 := by
  constructor
  · intro he
    have hm_mem : multiplicity S hS ∈ minGens S hS := multiplicity_mem_minGens S hS
    have hsing : minGens S hS = {multiplicity S hS} := by
      rcases Finset.card_eq_one.mp he with ⟨a, ha⟩
      rw [ha] at hm_mem ⊢
      simp only [Finset.mem_singleton] at hm_mem
      rw [hm_mem]
    have hcl : AddSubmonoid.closure ({multiplicity S hS} : Set ℕ) = S := by
      simpa [hsing] using closure_minGens S hS
    set m := multiplicity S hS
    by_contra hcne
    have hcpos : 0 < conductor S hS := Nat.pos_of_ne_zero hcne
    have hmgt1 : 1 < m := by
      have := multiplicity_pos S hS
      have hne1 : m ≠ 1 := fun h1 =>
        hcne ((multiplicity_eq_one_iff_conductor_eq_zero S hS).mp h1)
      omega
    have hmem : m * conductor S hS + 1 ∈ S :=
      mem_of_conductor_le S hS (by nlinarith)
    have hdiv_all : ∀ y ∈ AddSubmonoid.closure ({m} : Set ℕ), m ∣ y := by
      intro y hy
      refine AddSubmonoid.closure_induction
        (fun g hg => by simp only [Set.mem_singleton_iff] at hg; rw [hg])
        (Nat.dvd_zero m)
        (fun u v _ _ hu hv => Nat.dvd_add hu hv) hy
    have hdvd : m ∣ (m * conductor S hS + 1) := hdiv_all _ (hcl.symm ▸ hmem)
    have hdvd1 : m ∣ 1 := (Nat.dvd_add_right ⟨conductor S hS, rfl⟩).mp hdvd
    have hle1 : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
    omega
  · intro hc
    have hm1 : multiplicity S hS = 1 :=
      (multiplicity_eq_one_iff_conductor_eq_zero S hS).mpr hc
    have h1 := one_le_embeddingDim S hS
    have h2 := embeddingDim_le_multiplicity S hS
    omega

theorem wilf_of_multiplicity_eq_embeddingDim (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (hme : multiplicity S hS = embeddingDim S hS) :
    conductor S hS ≤ embeddingDim S hS * leftCount S hS := by
  rw [← hme]
  exact conductor_le_multiplicity_mul_leftCount S hS

/-- Standard interval semigroup `⟨m, m+1, ..., m+e-1⟩` witnessing embedding dimension `e`
and multiplicity `m` whenever `2 ≤ e ≤ m`. -/
def intervalSemigroup (m e : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Finset.Ico m (m + e) : Set ℕ)

theorem intervalSemigroup_isNumerical (m e : ℕ) (he : 2 ≤ e) (hme : e ≤ m) :
    IsNumericalSemigroup (intervalSemigroup m e) := by
  rw [isNumericalSemigroup_iff_eventually_mem]
  refine ⟨m * m, fun x hx => ?_⟩
  have hmpos : 0 < m := by omega
  have hm_mem : m ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_refl m, by omega⟩))
  have hm1_mem : m + 1 ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  let r := x % m
  have hrlt : r < m := Nat.mod_lt x hmpos
  have hrle : r * (m + 1) ≤ x := by
    have : r ≤ m - 1 := by omega
    have h1 : r * (m + 1) ≤ (m - 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) this
    have h2 : (m - 1) * (m + 1) ≤ m * m := by
      rcases m with _ | m'
      · omega
      · simp only [Nat.add_sub_cancel]
        nlinarith
    omega
  have hdvd : m ∣ (x - r * (m + 1)) := by
    have hmod : x = m * (x / m) + r := (Nat.div_add_mod x m).symm
    have hq : r ≤ x / m := by
      by_contra hlt
      have h1 : x / m + 1 ≤ r := by omega
      have h2 : x < m * (x / m + 1) := by
        have : m * (x / m + 1) = m * (x / m) + m := by ring
        omega
      have h3 : m * (x / m + 1) ≤ m * r := Nat.mul_le_mul_left m h1
      have h4 : m * r ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
      have h5 : m * (m - 1) < m * m := by
        rcases m with _ | m'
        · omega
        · simp only [Nat.add_sub_cancel]; nlinarith
      omega
    refine ⟨x / m - r, ?_⟩
    have : m * (x / m - r) + r * (m + 1) = m * (x / m) + r := by
      rw [Nat.mul_sub_left_distrib]
      have hrm : m * r ≤ m * (x / m) := Nat.mul_le_mul_left m hq
      have : r * (m + 1) = m * r + r := by ring
      omega
    omega
  rcases hdvd with ⟨k, hk⟩
  have hx_eq : x = k * m + r * (m + 1) := by
    have : m * k = k * m := mul_comm m k
    omega
  rw [hx_eq]
  exact (intervalSemigroup m e).add_mem
    (by simpa [smul_eq_mul] using (intervalSemigroup m e).nsmul_mem hm_mem k)
    (by simpa [smul_eq_mul] using (intervalSemigroup m e).nsmul_mem hm1_mem r)

theorem intervalSemigroup_structure (m e : ℕ) (_he : 2 ≤ e) (_hme : e ≤ m) :
    ∀ x ∈ intervalSemigroup m e,
      x = 0 ∨ (m ≤ x ∧ (x < 2 * m → x ∈ Finset.Ico m (m + e))) := by
  intro x hx
  refine AddSubmonoid.closure_induction
    (fun g hg => ?_)
    (Or.inl rfl)
    (fun u v _ _ ihu ihv => ?_) hx
  · have hg' : g ∈ Finset.Ico m (m + e) := hg
    exact Or.inr ⟨(Finset.mem_Ico.mp hg').1, fun _ => hg'⟩
  · rcases ihu with rfl | ⟨hum, hu2⟩
    · simpa using ihv
    · rcases ihv with rfl | ⟨hvm, _⟩
      · rw [add_zero]; exact Or.inr ⟨hum, hu2⟩
      · exact Or.inr ⟨by omega, fun hlt => by omega⟩

theorem intervalSemigroup_multiplicity_and_embeddingDim (m e : ℕ) (he : 2 ≤ e) (hme : e ≤ m) :
    let hS := intervalSemigroup_isNumerical m e he hme
    multiplicity (intervalSemigroup m e) hS = m ∧
    embeddingDim (intervalSemigroup m e) hS = e := by
  intro hS
  have hmpos : 0 < m := by omega
  have hm_mem : m ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_refl m, by omega⟩))
  have hmult : multiplicity (intervalSemigroup m e) hS = m := by
    apply le_antisymm
    · exact multiplicity_le_of_pos_mem _ hS hmpos hm_mem
    · have hmp := multiplicity_pos _ hS
      have hmm := multiplicity_mem _ hS
      rcases intervalSemigroup_structure m e he hme _ hmm with h0 | ⟨hle, _⟩
      · omega
      · exact hle
  have hgens : minGens (intervalSemigroup m e) hS = Finset.Ico m (m + e) := by
    apply Finset.ext
    intro g
    rw [mem_minGens_iff]
    constructor
    · intro hgmin
      have hsub := minGens_subset_of_closure_eq (intervalSemigroup m e) hS
        (G := (Finset.Ico m (m + e) : Set ℕ)) rfl
      exact hsub ((mem_minGens_iff _ hS).mpr hgmin)
    · intro hgIco
      have hbounds := Finset.mem_Ico.mp hgIco
      refine ⟨by omega, AddSubmonoid.subset_closure hgIco, ?_⟩
      intro a b haS hbS hapos hbpos hsum
      rcases intervalSemigroup_structure m e he hme a haS with rfl | ⟨ham, _⟩
      · omega
      · rcases intervalSemigroup_structure m e he hme b hbS with rfl | ⟨hbm, _⟩
        · omega
        · omega
  exact ⟨hmult, by simp [embeddingDim, hgens]⟩

/-
# Section 2: Apéry Representatives, Genus Formula, Dimension 2, and Fiber Involution
-/

theorem exists_mem_mod_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    ∃ x : ℕ, x ∈ S ∧ x % multiplicity S hS = r % multiplicity S hS := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  refine ⟨m * conductor S hS + r % m, ?_, ?_⟩
  · apply mem_of_conductor_le S hS
    have : 1 * conductor S hS ≤ m * conductor S hS :=
      Nat.mul_le_mul_right (conductor S hS) hm
    omega
  · rw [Nat.mul_add_mod, Nat.mod_mod]

/-- The Apéry representative `a_r` of `S` in residue class `r mod m(S)`:
the least element of `S` congruent to `r` modulo `m(S)`. -/
noncomputable def apery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) : ℕ :=
  Nat.find (exists_mem_mod_eq S hS r)

theorem apery_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    apery S hS r ∈ S :=
  (Nat.find_spec (exists_mem_mod_eq S hS r)).1

theorem apery_mod_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    apery S hS r % multiplicity S hS = r % multiplicity S hS :=
  (Nat.find_spec (exists_mem_mod_eq S hS r)).2

theorem apery_mod (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r : ℕ}
    (hr : r < multiplicity S hS) : apery S hS r % multiplicity S hS = r := by
  rw [apery_mod_eq, Nat.mod_eq_of_lt hr]

theorem apery_le_of_mem_mod (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r x : ℕ}
    (hx : x ∈ S) (hmod : x % multiplicity S hS = r % multiplicity S hS) :
    apery S hS r ≤ x :=
  Nat.find_min' (exists_mem_mod_eq S hS r) ⟨hx, hmod⟩

theorem apery_zero (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    apery S hS 0 = 0 := by
  have hle := apery_le_of_mem_mod S hS (r := 0) (x := 0) S.zero_mem rfl
  omega

theorem mem_iff_apery_le (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (x : ℕ) :
    x ∈ S ↔ apery S hS (x % multiplicity S hS) ≤ x := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  constructor
  · intro hx
    exact apery_le_of_mem_mod S hS hx (Nat.mod_mod x m).symm
  · intro hle
    set a := apery S hS (x % m)
    have hamod : a % m = x % m := apery_mod S hS (Nat.mod_lt x hm)
    have hqa : m * (a / m) + a % m = a := Nat.div_add_mod a m
    have hqx : m * (x / m) + x % m = x := Nat.div_add_mod x m
    have hqle : a / m ≤ x / m := by
      by_contra hgt
      have : x / m + 1 ≤ a / m := by omega
      have h1 : m * (x / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m this
      have h2 : m * (x / m + 1) = m * (x / m) + m := by ring
      omega
    let k := x / m - a / m
    have hx_eq : x = a + k * m := by
      have : m * k = m * (x / m) - m * (a / m) := Nat.mul_sub_left_distrib m (x / m) (a / m)
      have hmul_le : m * (a / m) ≤ m * (x / m) := Nat.mul_le_mul_left m hqle
      have hcomm : m * k = k * m := mul_comm m k
      omega
    rw [hx_eq]
    exact S.add_mem (apery_mem S hS (x % m))
      (by simpa [smul_eq_mul] using S.nsmul_mem (multiplicity_mem S hS) k)

/-- `β(S) = max_{0 ≤ r < m(S)} a_r`, the largest Apéry representative of `S`. -/
noncomputable def maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (Finset.range (multiplicity S hS)).sup (apery S hS)

theorem apery_le_maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r : ℕ}
    (hr : r < multiplicity S hS) : apery S hS r ≤ maxApery S hS :=
  Finset.le_sup (f := apery S hS) (Finset.mem_range.mpr hr)

theorem exists_apery_eq_maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    ∃ r < multiplicity S hS, apery S hS r = maxApery S hS := by
  have hne : (Finset.range (multiplicity S hS)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (multiplicity_pos S hS)⟩
  have hsup : maxApery S hS = (Finset.range (multiplicity S hS)).sup' hne (apery S hS) := by
    unfold maxApery
    exact (Finset.sup'_eq_sup hne (apery S hS)).symm
  rcases Finset.exists_mem_eq_sup' hne (apery S hS) with ⟨r, hr, heq⟩
  exact ⟨r, Finset.mem_range.mp hr, by rw [hsup, heq]⟩

/-- When `c(S) > 0`, the largest Apéry representative satisfies `β = c + m - 1`. -/
theorem maxApery_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) :
    maxApery S hS = conductor S hS + multiplicity S hS - 1 := by
  set c := conductor S hS
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  apply le_antisymm
  · unfold maxApery
    apply Finset.sup_le
    intro r hr
    have hrlt : r < m := Finset.mem_range.mp hr
    by_contra hgt
    have hge : c + m ≤ apery S hS r := by omega
    have hsub_ge : c ≤ apery S hS r - m := by omega
    have hsub_mem : apery S hS r - m ∈ S := mem_of_conductor_le S hS hsub_ge
    have hsub_mod : (apery S hS r - m) % m = r % m := by
      have ha_eq : apery S hS r = (apery S hS r - m) + m := by omega
      have h1 : apery S hS r % m = ((apery S hS r - m) + m) % m := by rw [← ha_eq]
      rw [Nat.add_mod_right] at h1
      rw [← h1, apery_mod S hS hrlt, Nat.mod_eq_of_lt hrlt]
    have hmin := apery_le_of_mem_mod S hS hsub_mem hsub_mod
    omega
  · let r0 := (c - 1) % m
    have hr0 : r0 < m := Nat.mod_lt (c - 1) hm
    have hnot : c - 1 ∉ S := conductor_sub_one_not_mem S hS hc
    have hgt : c - 1 < apery S hS r0 := by
      by_contra hle
      exact hnot ((mem_iff_apery_le S hS (c - 1)).mpr (Nat.le_of_not_lt hle))
    have hamod : apery S hS r0 % m = r0 := apery_mod S hS hr0
    have hqa : m * (apery S hS r0 / m) + r0 = apery S hS r0 := by
      simpa [hamod] using Nat.div_add_mod (apery S hS r0) m
    have hqc : m * ((c - 1) / m) + r0 = c - 1 := Nat.div_add_mod (c - 1) m
    have hqgt : (c - 1) / m < apery S hS r0 / m := by
      by_contra hqle
      have : m * (apery S hS r0 / m) ≤ m * ((c - 1) / m) :=
        Nat.mul_le_mul_left m (Nat.le_of_not_lt hqle)
      omega
    have hge : c + m - 1 ≤ apery S hS r0 := by
      have : (c - 1) / m + 1 ≤ apery S hS r0 / m := hqgt
      have hmul : m * ((c - 1) / m + 1) ≤ m * (apery S hS r0 / m) :=
        Nat.mul_le_mul_left m this
      have hexp : m * ((c - 1) / m + 1) = m * ((c - 1) / m) + m := by ring
      omega
    exact le_trans hge (apery_le_maxApery S hS hr0)

/-- Exact Selmer–Apéry genus identity:
`2 * ∑_{r=0}^{m-1} a_r = 2 * m * (c - n) + m * (m - 1)`. -/
theorem two_mul_sum_apery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    2 * ∑ r ∈ Finset.range (multiplicity S hS), apery S hS r =
      2 * multiplicity S hS * (conductor S hS - leftCount S hS) +
        multiplicity S hS * (multiplicity S hS - 1) := by
  set c := conductor S hS
  set m := multiplicity S hS
  set n := leftCount S hS
  have hm : 0 < m := multiplicity_pos S hS
  let gaps := (Finset.range c).filter (· ∉ S)
  have hgaps_card : gaps.card = c - n := by
    have hpart : ((Finset.range c).filter (· ∈ S)).card +
        ((Finset.range c).filter (· ∉ S)).card = (Finset.range c).card :=
      Finset.card_filter_add_card_filter_not (s := Finset.range c) (p := (· ∈ S))
    rw [Finset.card_range] at hpart
    have hn_eq : ((Finset.range c).filter (· ∈ S)).card = n := rfl
    have hg_eq : ((Finset.range c).filter (· ∉ S)).card = gaps.card := rfl
    omega
  let sig := (Finset.range m).sigma (fun r => Finset.range (apery S hS r / m))
  have hbij : sig.card = gaps.card := by
    refine Finset.card_bij (fun p _ => m * p.2 + p.1) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hr, hj⟩
      have hrlt : p.1 < m := Finset.mem_range.mp hr
      have hjlt : p.2 < apery S hS p.1 / m := Finset.mem_range.mp hj
      have hmod : (m * p.2 + p.1) % m = p.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
      have hamod : apery S hS p.1 % m = p.1 := apery_mod S hS hrlt
      have haeq : m * (apery S hS p.1 / m) + p.1 = apery S hS p.1 := by
        simpa [hamod] using Nat.div_add_mod (apery S hS p.1) m
      have hlt_a : m * p.2 + p.1 < apery S hS p.1 := by
        have h1 : p.2 + 1 ≤ apery S hS p.1 / m := hjlt
        have h2 : m * (p.2 + 1) ≤ m * (apery S hS p.1 / m) := Nat.mul_le_mul_left m h1
        have h3 : m * (p.2 + 1) = m * p.2 + m := by ring
        omega
      have hnotS : m * p.2 + p.1 ∉ S := by
        intro hmem
        have := (mem_iff_apery_le S hS (m * p.2 + p.1)).mp hmem
        rw [hmod] at this
        omega
      have hlt_c : m * p.2 + p.1 < c := by
        by_contra hgec
        exact hnotS (mem_of_conductor_le S hS (Nat.le_of_not_lt hgec))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_c, hnotS⟩
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_sigma.mp hp1 with ⟨hr1, _⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨hr2, _⟩
      have hr1lt : p1.1 < m := Finset.mem_range.mp hr1
      have hr2lt : p2.1 < m := Finset.mem_range.mp hr2
      have hfst : p1.1 = p2.1 := by
        have h1 : (m * p1.2 + p1.1) % m = p1.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1lt]
        have h2 : (m * p2.2 + p2.1) % m = p2.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr2lt]
        rw [← h1, heq, h2]
      have hsnd : p1.2 = p2.2 := by
        rw [hfst] at heq
        have : m * p1.2 = m * p2.2 := Nat.add_right_cancel heq
        exact Nat.eq_of_mul_eq_mul_left hm this
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff] at hfst hsnd ⊢
      exact ⟨hfst, hsnd.recOn (by rfl)⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hxnot⟩
      let r := x % m
      let j := x / m
      have hrlt : r < m := Nat.mod_lt x hm
      have hxeq : m * j + r = x := Nat.div_add_mod x m
      have hxlt_a : x < apery S hS r := by
        by_contra hge
        exact hxnot ((mem_iff_apery_le S hS x).mpr (Nat.le_of_not_lt hge))
      have hamod : apery S hS r % m = r := apery_mod S hS hrlt
      have haeq : m * (apery S hS r / m) + r = apery S hS r := by
        simpa [hamod] using Nat.div_add_mod (apery S hS r) m
      have hjlt : j < apery S hS r / m := by
        by_contra hjge
        have : m * (apery S hS r / m) ≤ m * j :=
          Nat.mul_le_mul_left m (Nat.le_of_not_lt hjge)
        omega
      refine ⟨⟨r, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hrlt, Finset.mem_range.mpr hjlt⟩,
        hxeq⟩
  have hsig_card : sig.card = ∑ r ∈ Finset.range m, (apery S hS r / m) := by
    simp [sig, Finset.card_sigma, Finset.card_range]
  have hsum_q : ∑ r ∈ Finset.range m, (apery S hS r / m) = c - n := by
    rw [← hsig_card, hbij, hgaps_card]
  have hsum_a : ∑ r ∈ Finset.range m, apery S hS r =
      m * (c - n) + ∑ r ∈ Finset.range m, r := by
    calc ∑ r ∈ Finset.range m, apery S hS r
        = ∑ r ∈ Finset.range m, (m * (apery S hS r / m) + r) := by
            refine Finset.sum_congr rfl (fun r hr => ?_)
            have hrlt : r < m := Finset.mem_range.mp hr
            have hamod : apery S hS r % m = r := apery_mod S hS hrlt
            simpa [hamod] using (Nat.div_add_mod (apery S hS r) m).symm
      _ = (∑ r ∈ Finset.range m, m * (apery S hS r / m)) + ∑ r ∈ Finset.range m, r :=
            Finset.sum_add_distrib
      _ = m * (∑ r ∈ Finset.range m, (apery S hS r / m)) + ∑ r ∈ Finset.range m, r := by
            rw [← Finset.mul_sum]
      _ = m * (c - n) + ∑ r ∈ Finset.range m, r := by rw [hsum_q]
  have hrange : (∑ r ∈ Finset.range m, r) * 2 = m * (m - 1) :=
    Finset.sum_range_id_mul_two m
  calc 2 * ∑ r ∈ Finset.range m, apery S hS r
      = 2 * (m * (c - n)) + 2 * ∑ r ∈ Finset.range m, r := by
          rw [hsum_a, Nat.mul_add]
    _ = 2 * m * (c - n) + (∑ r ∈ Finset.range m, r) * 2 := by ring
    _ = 2 * m * (c - n) + m * (m - 1) := by rw [hrange]

/-- Sylvester's theorem for embedding dimension `e = 2`: `2 * n(S) = c(S)` identically. -/
theorem two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he : embeddingDim S hS = 2) :
    2 * leftCount S hS = conductor S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  set n := leftCount S hS
  have hcpos : 0 < c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hmpos : 0 < m := multiplicity_pos S hS
  have hm_mem : m ∈ minGens S hS := multiplicity_mem_minGens S hS
  have herase_card : ((minGens S hS).erase m).card = 1 := by
    rw [Finset.card_erase_of_mem hm_mem]
    change embeddingDim S hS - 1 = 1
    omega
  rcases Finset.card_eq_one.mp herase_card with ⟨g, hg_eq⟩
  have hg_in_erase : g ∈ (minGens S hS).erase m := by rw [hg_eq]; simp
  have hg_ne_m : g ≠ m := (Finset.mem_erase.mp hg_in_erase).1
  have hg_in_min : g ∈ minGens S hS := (Finset.mem_erase.mp hg_in_erase).2
  have hg_min : IsMinimalGen S g := (mem_minGens_iff S hS).mp hg_in_min
  have hmltg : m < g := by
    have := multiplicity_le_of_pos_mem S hS hg_min.1 hg_min.2.1
    omega
  have hpair : minGens S hS = {m, g} := by
    ext x
    constructor
    · intro hx
      by_cases hxm : x = m
      · simp [hxm]
      · have : x ∈ (minGens S hS).erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
        rw [hg_eq] at this
        simp only [Finset.mem_singleton] at this
        simp [this]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm_mem
      · exact hg_in_min
  have hcl : AddSubmonoid.closure ({m, g} : Set ℕ) = S := by
    simpa [hpair] using closure_minGens S hS
  have hrep : ∀ x ∈ S, ∃ u v : ℕ, x = u * m + v * g := by
    intro x hx
    have hx' : x ∈ AddSubmonoid.closure ({m, g} : Set ℕ) := hcl.symm ▸ hx
    refine AddSubmonoid.closure_induction
      (fun a ha => ?_)
      ⟨0, 0, by simp⟩
      (fun a b _ _ iha ihb => ?_) hx'
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · rcases iha with ⟨u1, v1, rfl⟩
      rcases ihb with ⟨u2, v2, rfl⟩
      exact ⟨u1 + u2, v1 + v2, by ring⟩
  have hcop : Nat.Coprime m g := by
    set p := Nat.gcd m g
    have hp_m : p ∣ m := Nat.gcd_dvd_left m g
    have hp_g : p ∣ g := Nat.gcd_dvd_right m g
    have hp_all : ∀ x ∈ S, p ∣ x := by
      intro x hx
      rcases hrep x hx with ⟨u, v, rfl⟩
      exact Nat.dvd_add (dvd_mul_of_dvd_right hp_m u) (dvd_mul_of_dvd_right hp_g v)
    have hpc : p ∣ c := hp_all c (mem_of_conductor_le S hS (le_refl c))
    have hpc1 : p ∣ (c + 1) := hp_all (c + 1) (mem_of_conductor_le S hS (by omega))
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpc).mp hpc1
    exact Nat.dvd_one.mp hp1
  have hapery_kg : ∀ k < m, apery S hS ((k * g) % m) = k * g := by
    intro k hk
    have hkg_mem : k * g ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem hg_min.2.1 k
    have hle : apery S hS ((k * g) % m) ≤ k * g :=
      apery_le_of_mem_mod S hS hkg_mem (Nat.mod_mod (k * g) m).symm
    set a := apery S hS ((k * g) % m)
    rcases hrep a (apery_mem S hS ((k * g) % m)) with ⟨u, v, ha_eq⟩
    by_cases hvk : k ≤ v
    · have : k * g ≤ v * g := Nat.mul_le_mul_right g hvk
      omega
    · have hvlt : v < k := by omega
      have hamod : a % m = (k * g) % m := apery_mod S hS (Nat.mod_lt (k * g) hmpos)
      have hdiv_diff : m ∣ (k * g - a) := by
        have h1 : m * (a / m) + a % m = a := Nat.div_add_mod a m
        have h2 : m * ((k * g) / m) + (k * g) % m = k * g := Nat.div_add_mod (k * g) m
        refine ⟨(k * g) / m - a / m, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hqle : a / m ≤ (k * g) / m := by
          by_contra hqgt
          have : (k * g) / m + 1 ≤ a / m := by omega
          have hmul : m * ((k * g) / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m this
          have hexp : m * ((k * g) / m + 1) = m * ((k * g) / m) + m := by ring
          omega
        have : m * (a / m) ≤ m * ((k * g) / m) := Nat.mul_le_mul_left m hqle
        omega
      have hkv_eq : (k - v) * g = (k * g - a) + u * m := by
        rw [Nat.sub_mul]
        have hvg : v * g ≤ a := by omega
        omega
      have hdvd_kvg : m ∣ (k - v) * g := by
        rw [hkv_eq]
        exact Nat.dvd_add hdiv_diff ⟨u, mul_comm u m⟩
      have hdvd_kv : m ∣ (k - v) := hcop.dvd_of_dvd_mul_right hdvd_kvg
      have hkv_pos : 0 < k - v := by omega
      have hle_kv : m ≤ k - v := Nat.le_of_dvd hkv_pos hdvd_kv
      omega
  have hinj : Set.InjOn (fun k : ℕ => (k * g) % m) (Finset.range m) := by
    intro k1 hk1 k2 hk2 hmod
    dsimp only at hmod
    have hk1' : k1 < m := Finset.mem_range.mp hk1
    have hk2' : k2 < m := Finset.mem_range.mp hk2
    have heq_a : k1 * g = k2 * g := by
      rw [← hapery_kg k1 hk1', hmod, hapery_kg k2 hk2']
    exact Nat.eq_of_mul_eq_mul_right hg_min.1 heq_a
  have himg : (Finset.range m).image (fun k => (k * g) % m) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt (k * g) hmpos)
    · rw [Finset.card_image_of_injOn hinj]
  have hmax : maxApery S hS = (m - 1) * g := by
    apply le_antisymm
    · unfold maxApery
      rw [← himg, Finset.sup_image]
      apply Finset.sup_le
      intro k hk
      have hklt : k < m := Finset.mem_range.mp hk
      change apery S hS ((k * g) % m) ≤ (m - 1) * g
      rw [hapery_kg k hklt]
      exact Nat.mul_le_mul_right g (by omega)
    · have hm1 : m - 1 < m := Nat.sub_lt hmpos Nat.one_pos
      have hle := apery_le_maxApery S hS (Nat.mod_lt ((m - 1) * g) hmpos)
      rw [hapery_kg (m - 1) hm1] at hle
      exact hle
  have hbeta : c + m - 1 = (m - 1) * g := by
    rw [← maxApery_eq S hS hcpos, hmax]
  have hsum : 2 * ∑ r ∈ Finset.range m, apery S hS r = g * (m * (m - 1)) := by
    rw [← himg, Finset.sum_image hinj]
    have hcongr : ∑ k ∈ Finset.range m, apery S hS ((k * g) % m) =
        ∑ k ∈ Finset.range m, g * k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hapery_kg k (Finset.mem_range.mp hk), mul_comm]
    rw [hcongr, ← Finset.mul_sum]
    have hrange : (∑ k ∈ Finset.range m, k) * 2 = m * (m - 1) :=
      Finset.sum_range_id_mul_two m
    calc 2 * (g * ∑ k ∈ Finset.range m, k)
        = g * ((∑ k ∈ Finset.range m, k) * 2) := by ring
      _ = g * (m * (m - 1)) := by rw [hrange]
  have hgenus := two_mul_sum_apery S hS
  have h_eq : 2 * m * (c - n) + m * (m - 1) = g * (m * (m - 1)) := by
    calc 2 * m * (c - n) + m * (m - 1)
        = 2 * ∑ r ∈ Finset.range m, apery S hS r := hgenus.symm
      _ = g * (m * (m - 1)) := hsum
  have h_div : 2 * (c - n) + (m - 1) = g * (m - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hmpos
    nlinarith
  have h_cn : n ≤ c := leftCount_le_conductor S hS
  have h_gm : g * (m - 1) = (m - 1) * g := mul_comm g (m - 1)
  omega

/-
## Downsets in `ℕ^d`, Fiber-Reflection Involution, Lex-First Apéry Downset, and Eqs. (1)–(2)
-/

/-- A finite subset `B ⊆ ℕ^d` is a downset (order ideal) if it contains `0` and is closed
downward under coordinatewise inequality. -/
def IsDownset {d : ℕ} (B : Finset (Fin d → ℕ)) : Prop :=
  (0 : Fin d → ℕ) ∈ B ∧ ∀ x ∈ B, ∀ y : Fin d → ℕ, (∀ i, y i ≤ x i) → y ∈ B

/-- The `i`-th standard coordinate unit vector `e_i ∈ ℕ^d`. -/
def unitVec {d : ℕ} (i : Fin d) : Fin d → ℕ :=
  Function.update 0 i 1

@[simp]
theorem unitVec_self {d : ℕ} (i : Fin d) : unitVec i i = 1 := by
  simp [unitVec]

theorem unitVec_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) : unitVec i j = 0 := by
  simp [unitVec, h]

/-- Integer linear weight `w(x) = ∑_i g_i x_i`. -/
def weightN {d : ℕ} (g : Fin d → ℕ) (x : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, g i * x i

/-- Real linear weight `w(x) = ∑_i g_i x_i`. -/
def weightR {d : ℕ} (g : Fin d → ℝ) (x : Fin d → ℕ) : ℝ :=
  ∑ i : Fin d, g i * (x i : ℝ)

theorem weightR_zero {d : ℕ} (g : Fin d → ℝ) : weightR g 0 = 0 := by
  simp [weightR]

theorem weightR_unitVec {d : ℕ} (g : Fin d → ℝ) (i : Fin d) :
    weightR g (unitVec i) = g i := by
  unfold weightR
  rw [Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hj; simp [unitVec_ne hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem weightR_update {d : ℕ} (g : Fin d → ℝ) (x : Fin d → ℕ) (i : Fin d) (t : ℕ) :
    weightR g (Function.update x i t) = weightR g x - g i * (x i : ℝ) + g i * (t : ℝ) := by
  unfold weightR
  have h1 : ∑ j : Fin d, g j * ((Function.update x i t j : ℕ) : ℝ) =
      g i * (t : ℝ) + ∑ j ∈ Finset.univ.erase i, g j * (x j : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : ∑ j : Fin d, g j * (x j : ℝ) =
      g i * (x i : ℝ) + ∑ j ∈ Finset.univ.erase i, g j * (x j : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

/-- Length `L_i(x)` of the `i`-fiber `{0, ..., L_i(x)}` through `x` in `B`. -/
def fiberLen {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d) (x : Fin d → ℕ) : ℕ :=
  ((Finset.range (B.sup (fun z => z i) + 2)).filter (fun t => Function.update x i t ∈ B)).sup id

theorem fiberLen_update {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d)
    (x : Fin d → ℕ) (s : ℕ) :
    fiberLen B i (Function.update x i s) = fiberLen B i x := by
  unfold fiberLen
  simp only [Function.update_idem]

theorem update_mem_iff_le_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) (t : ℕ) :
    Function.update x i t ∈ B ↔ t ≤ fiberLen B i x := by
  let S := (Finset.range (B.sup (fun z => z i) + 2)).filter (fun s => Function.update x i s ∈ B)
  have h0B : Function.update x i 0 ∈ B := by
    refine hB.2 x hx _ (fun j => ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0B⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hmax_mem : S.sup id ∈ S := by
    rw [← Finset.sup'_eq_sup hne id]
    rcases Finset.exists_mem_eq_sup' hne id with ⟨s, hs, heq⟩
    rw [heq]
    exact hs
  have hL_mem : Function.update x i (fiberLen B i x) ∈ B :=
    (Finset.mem_filter.mp hmax_mem).2
  constructor
  · intro htB
    have ht_le : t ≤ B.sup (fun z => z i) := by
      have := Finset.le_sup (f := fun z : Fin d → ℕ => z i) htB
      simpa using this
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htB⟩
    exact Finset.le_sup (f := id) htS
  · intro htle
    refine hB.2 (Function.update x i (fiberLen B i x)) hL_mem _ (fun j => ?_)
    by_cases hji : j = i
    · subst hji; simpa using htle
    · simp [hji]

theorem coord_le_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) : x i ≤ fiberLen B i x := by
  rw [← update_mem_iff_le_fiberLen hB i hx (x i), Function.update_eq_self]
  exact hx

theorem update_fiberLen_mem {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    Function.update x i (fiberLen B i x) ∈ B :=
  (update_mem_iff_le_fiberLen hB i hx (fiberLen B i x)).mpr (le_refl _)

/-- Fiber-reflection involution `σ_i(x) = update x i (L_i(x) - x_i)` on a downset `B`. -/
def fiberReflect {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d) (x : Fin d → ℕ) : Fin d → ℕ :=
  Function.update x i (fiberLen B i x - x i)

theorem fiberReflect_mem {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) : fiberReflect B i x ∈ B := by
  unfold fiberReflect
  rw [update_mem_iff_le_fiberLen hB i hx]
  omega

theorem fiberReflect_involutive {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    fiberReflect B i (fiberReflect B i x) = x := by
  have hle : x i ≤ fiberLen B i x := coord_le_fiberLen hB i hx
  unfold fiberReflect
  rw [fiberLen_update, Function.update_self, Function.update_idem]
  have hsub : fiberLen B i x - (fiberLen B i x - x i) = x i := by omega
  rw [hsub, Function.update_eq_self]

/-- Conditional symmetry along `i`-fibers: `2 * ∑_{x ∈ B} x_i = ∑_{x ∈ B} L_i(x)`. -/
theorem two_mul_sum_coord_eq_sum_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)}
    (hB : IsDownset B) (i : Fin d) :
    2 * ∑ x ∈ B, x i = ∑ x ∈ B, fiberLen B i x := by
  have hbij : ∑ x ∈ B, x i = ∑ x ∈ B, (fiberLen B i x - x i) := by
    refine Finset.sum_bij (fun x _ => fiberReflect B i x) ?_ ?_ ?_ ?_
    · intro x hx; exact fiberReflect_mem hB i hx
    · intro x1 hx1 x2 hx2 heq
      rw [← fiberReflect_involutive hB i hx1, heq, fiberReflect_involutive hB i hx2]
    · intro y hy
      exact ⟨fiberReflect B i y, fiberReflect_mem hB i hy, fiberReflect_involutive hB i hy⟩
    · intro x hx
      have hle := coord_le_fiberLen hB i hx
      unfold fiberReflect
      rw [fiberLen_update, Function.update_self]
      omega
  have hadd : (∑ x ∈ B, x i) + ∑ x ∈ B, (fiberLen B i x - x i) =
      ∑ x ∈ B, fiberLen B i x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hle := coord_le_fiberLen hB i hx
    omega
  omega

/-- Unnormalized endpoint slack `H(B, g, β) = ∑_i ∑_{x ∈ B} (β - w(update x i L_i(x)))`. -/
def unnormDefectR {d : ℕ} (B : Finset (Fin d → ℕ)) (g : Fin d → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x)))

/-- Equation (1) in unnormalized form (valid for all positive/arbitrary real weights):
`∑_{x ∈ B} (β - w(update x i L_i(x))) = |B|*β - ∑_{x ∈ B} w(x) - g_i * ∑_{x ∈ B} x_i`
and `H = d * |B| * β - (d + 1) * ∑_{x ∈ B} w(x)`. -/
theorem sum_fiber_slack_eq {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (g : Fin d → ℝ) (β : ℝ) (i : Fin d) :
    ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) =
      (B.card : ℝ) * β - (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) := by
  have hfib : (∑ x ∈ B, (fiberLen B i x : ℝ)) = 2 * ∑ x ∈ B, (x i : ℝ) := by
    exact_mod_cast (two_mul_sum_coord_eq_sum_fiberLen hB i).symm
  have hupd : ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x)) =
      (∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ) := by
    calc ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x))
        = ∑ x ∈ B, (weightR g x - g i * (x i : ℝ) + g i * (fiberLen B i x : ℝ)) := by
            refine Finset.sum_congr rfl (fun x _ => weightR_update g x i (fiberLen B i x))
      _ = (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) +
            g i * (∑ x ∈ B, (fiberLen B i x : ℝ)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ) := by
            rw [hfib]; ring
  calc ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x)))
      = (∑ _x ∈ B, β) - ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x)) := by
          rw [Finset.sum_sub_distrib]
    _ = (B.card : ℝ) * β - ((∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hupd]
    _ = (B.card : ℝ) * β - (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) := by ring

theorem unnormDefectR_eq {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (g : Fin d → ℝ) (β : ℝ) :
    unnormDefectR B g β =
      (d : ℝ) * (B.card : ℝ) * β - ((d : ℝ) + 1) * ∑ x ∈ B, weightR g x := by
  unfold unnormDefectR
  have h1 : ∑ i : Fin d, ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) =
      ∑ i : Fin d, ((B.card : ℝ) * β - (∑ x ∈ B, weightR g x) -
        g i * (∑ x ∈ B, (x i : ℝ))) :=
    Finset.sum_congr rfl (fun i _ => sum_fiber_slack_eq hB g β i)
  have h2 : ∑ i : Fin d, g i * (∑ x ∈ B, (x i : ℝ)) = ∑ x ∈ B, weightR g x := by
    calc ∑ i : Fin d, g i * (∑ x ∈ B, (x i : ℝ))
        = ∑ i : Fin d, ∑ x ∈ B, g i * (x i : ℝ) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
      _ = ∑ x ∈ B, ∑ i : Fin d, g i * (x i : ℝ) := Finset.sum_comm
      _ = ∑ x ∈ B, weightR g x := rfl
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h2]
  ring

/-- Strict lexicographic order on `Fin d → ℕ`. -/
def lexLt {d : ℕ} (x y : Fin d → ℕ) : Prop :=
  ∃ i : Fin d, x i < y i ∧ ∀ j : Fin d, j < i → x j = y j

theorem lexLt_irrefl {d : ℕ} (x : Fin d → ℕ) : ¬ lexLt x x := by
  rintro ⟨i, hlt, _⟩
  exact Nat.lt_irrefl _ hlt

theorem lexLt_trans {d : ℕ} {x y z : Fin d → ℕ}
    (hxy : lexLt x y) (hyz : lexLt y z) : lexLt x z := by
  rcases hxy with ⟨i1, h1, heq1⟩
  rcases hyz with ⟨i2, h2, heq2⟩
  rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
  · refine ⟨i1, ?_, fun j hj => (heq1 j hj).trans (heq2 j (lt_trans hj hlt))⟩
    rw [← heq2 i1 hlt]; exact h1
  · exact ⟨i1, lt_trans h1 h2, fun j hj => (heq1 j hj).trans (heq2 j hj)⟩
  · refine ⟨i2, ?_, fun j hj => (heq1 j (lt_trans hj hgt)).trans (heq2 j hj)⟩
    rw [heq1 i2 hgt]; exact h2

theorem lexLt_trichotomy {d : ℕ} (x y : Fin d → ℕ) :
    lexLt x y ∨ x = y ∨ lexLt y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hdiff_ex : ∃ i : Fin d, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    let D := Finset.univ.filter (fun i : Fin d => x i ≠ y i)
    have hDne : D.Nonempty := by
      rcases hdiff_ex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i0 := D.min' hDne
    have hi0_mem : i0 ∈ D := Finset.min'_mem D hDne
    have hi0_ne : x i0 ≠ y i0 := (Finset.mem_filter.mp hi0_mem).2
    have hprev : ∀ j : Fin d, j < i0 → x j = y j := by
      intro j hj
      by_contra hjne
      have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
      exact not_le_of_gt hj (Finset.min'_le D j hjD)
    rcases lt_or_gt_of_ne hi0_ne with hlt | hgt
    · exact Or.inl ⟨i0, hlt, hprev⟩
    · exact Or.inr (Or.inr ⟨i0, hgt, fun j hj => (hprev j hj).symm⟩)

theorem lexLt_add_right_iff {d : ℕ} (x y u : Fin d → ℕ) :
    lexLt (x + u) (y + u) ↔ lexLt x y := by
  unfold lexLt
  simp only [Pi.add_apply, Nat.add_lt_add_iff_right, add_left_inj]

theorem exists_lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, ¬ lexLt y x := by
  suffices h : ∀ n : ℕ, ∀ S : Finset (Fin d → ℕ), S.card = n → S.Nonempty →
      ∃ x ∈ S, ∀ y ∈ S, ¬ lexLt y x from h T.card T rfl hT
  intro n
  induction n with
  | zero =>
    intro S hcard hne
    rcases hne with ⟨x, hx⟩
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  | succ k ih =>
    intro S hcard hne
    rcases hne with ⟨a, ha⟩
    let s := S.erase a
    have hscard : s.card = k := by
      have h1 : s.card = S.card - 1 := Finset.card_erase_of_mem ha
      omega
    by_cases hs : s.Nonempty
    · rcases ih s hscard hs with ⟨m, hm, hmin⟩
      have hmS : m ∈ S := Finset.mem_of_mem_erase hm
      by_cases ham : lexLt a m
      · refine ⟨a, ha, fun y hy hya => ?_⟩
        by_cases hya_eq : y = a
        · subst hya_eq; exact lexLt_irrefl y hya
        · exact hmin y (Finset.mem_erase.mpr ⟨hya_eq, hy⟩) (lexLt_trans hya ham)
      · refine ⟨m, hmS, fun y hy hym => ?_⟩
        by_cases hya_eq : y = a
        · subst hya_eq; exact ham hym
        · exact hmin y (Finset.mem_erase.mpr ⟨hya_eq, hy⟩) hym
    · refine ⟨a, ha, fun y hy hya => ?_⟩
      by_cases hya_eq : y = a
      · subst hya_eq; exact lexLt_irrefl y hya
      · exact False.elim (hs ⟨y, Finset.mem_erase.mpr ⟨hya_eq, hy⟩⟩)

noncomputable def lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) : Fin d → ℕ :=
  Classical.choose (exists_lexMin T hT)

theorem lexMin_mem {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) :
    lexMin T hT ∈ T :=
  (Classical.choose_spec (exists_lexMin T hT)).1

theorem not_lexLt_lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty)
    {y : Fin d → ℕ} (hy : y ∈ T) : ¬ lexLt y (lexMin T hT) :=
  (Classical.choose_spec (exists_lexMin T hT)).2 y hy

theorem single_le_weightN {d : ℕ} (g x : Fin d → ℕ) (i : Fin d) :
    g i * x i ≤ weightN g x :=
  Finset.single_le_sum (f := fun j => g j * x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Given non-multiplicity minimal generators `g : Fin d → ℕ` of `S` (with `e(S) = d + 1`),
every Apéry representative `a_r` has at least one factorization in `g` alone (using zero
copies of `m(S)`). -/
theorem exists_apery_factorization (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) :
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r)).Nonempty := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_mem : ∀ i : Fin d, g i ∈ S := by
    intro i
    rw [← hg_closure]
    exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨i, rfl⟩)
  have hrep : ∀ z ∈ S, ∃ (k : ℕ) (x : Fin d → ℕ), z = k * m + weightN g x := by
    intro z hz
    have hz' : z ∈ AddSubmonoid.closure (insert m (Set.range g)) := hg_closure.symm ▸ hz
    refine AddSubmonoid.closure_induction
      (fun a ha => ?_)
      ⟨0, 0, by simp [weightN]⟩
      (fun u v _ _ ihu ihv => ?_) hz'
    · rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
      · exact ⟨1, 0, by simp [weightN]⟩
      · refine ⟨0, unitVec i, ?_⟩
        unfold weightN
        rw [Finset.sum_eq_single i]
        · simp [unitVec]
        · intro j _ hj; simp [unitVec_ne hj]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rcases ihu with ⟨k1, x1, rfl⟩
      rcases ihv with ⟨k2, x2, rfl⟩
      refine ⟨k1 + k2, x1 + x2, ?_⟩
      have hw : weightN g (x1 + x2) = weightN g x1 + weightN g x2 := by
        unfold weightN
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Nat.left_distrib]
      rw [hw]
      ring
  rcases hrep (apery S hS r) (apery_mem S hS r) with ⟨k, x, hax⟩
  have hwx_mem : weightN g x ∈ S := by
    unfold weightN
    refine S.sum_mem (fun i _ => ?_)
    simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_mem i) (x i)
  have hwx_mod : weightN g x % m = r % m := by
    have h1 : (k * m + weightN g x) % m = weightN g x % m := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left]
    rw [← h1, ← hax, apery_mod_eq]
  have hle : apery S hS r ≤ weightN g x := apery_le_of_mem_mod S hS hwx_mem hwx_mod
  have hwx_eq : weightN g x = apery S hS r := by omega
  refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hwx_eq⟩⟩
  rw [Finset.mem_range]
  have hxi : g i * x i ≤ weightN g x := single_le_weightN g x i
  have h1le : 1 * x i ≤ g i * x i := Nat.mul_le_mul_right (x i) (hg_pos i)
  omega

/-- Zhai's lexicographically first exponent vector `x^(r) ∈ ℕ^d` representing `a_r`. -/
noncomputable def aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) : Fin d → ℕ :=
  lexMin
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r))
    (exists_apery_factorization S hS g hg_closure hg_pos r)

/-- Zhai's Apéry factorization downset `B ⊆ ℕ^d` of cardinality `m(S)`. -/
noncomputable def aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) : Finset (Fin d → ℕ) :=
  (Finset.range (multiplicity S hS)).image (aperyLexVec S hS g hg_closure hg_pos)

theorem weightN_aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) :
    weightN g (aperyLexVec S hS g hg_closure hg_pos r) = apery S hS r := by
  unfold aperyLexVec
  have hmem := lexMin_mem
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r))
    (exists_apery_factorization S hS g hg_closure hg_pos r)
  exact (Finset.mem_filter.mp hmem).2

theorem not_lexLt_aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) {y : Fin d → ℕ}
    (hy : weightN g y = apery S hS r) :
    ¬ lexLt y (aperyLexVec S hS g hg_closure hg_pos r) := by
  apply not_lexLt_lexMin
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hy⟩
  rw [Finset.mem_range]
  have hxi : g i * y i ≤ weightN g y := single_le_weightN g y i
  have h1le : 1 * y i ≤ g i * y i := Nat.mul_le_mul_right (y i) (hg_pos i)
  omega

theorem aperyLexVec_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    Set.InjOn (aperyLexVec S hS g hg_closure hg_pos) (Finset.range (multiplicity S hS)) := by
  intro r1 hr1 r2 hr2 heq
  have hr1' : r1 < multiplicity S hS := Finset.mem_range.mp hr1
  have hr2' : r2 < multiplicity S hS := Finset.mem_range.mp hr2
  have hw := congrArg (fun x => weightN g x % multiplicity S hS) heq
  change weightN g (aperyLexVec S hS g hg_closure hg_pos r1) % multiplicity S hS =
    weightN g (aperyLexVec S hS g hg_closure hg_pos r2) % multiplicity S hS at hw
  rw [weightN_aperyLexVec, weightN_aperyLexVec, apery_mod S hS hr1', apery_mod S hS hr2'] at hw
  exact hw

theorem card_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    (aperyDownset S hS g hg_closure hg_pos).card = multiplicity S hS := by
  unfold aperyDownset
  rw [Finset.card_image_of_injOn (aperyLexVec_injOn S hS g hg_closure hg_pos), Finset.card_range]

theorem aperyDownset_residue_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    Set.InjOn (fun x => weightN g x % multiplicity S hS)
      (aperyDownset S hS g hg_closure hg_pos : Set (Fin d → ℕ)) := by
  intro x1 hx1 x2 hx2 hmod
  rcases Finset.mem_image.mp hx1 with ⟨r1, hr1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨r2, hr2, rfl⟩
  dsimp only at hmod
  rw [weightN_aperyLexVec, weightN_aperyLexVec,
    apery_mod S hS (Finset.mem_range.mp hr1),
    apery_mod S hS (Finset.mem_range.mp hr2)] at hmod
  rw [hmod]

theorem aperyDownset_isDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    IsDownset (aperyDownset S hS g hg_closure hg_pos) := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_mem : ∀ i : Fin d, g i ∈ S := by
    intro i
    rw [← hg_closure]
    exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨i, rfl⟩)
  have hw_mem : ∀ z : Fin d → ℕ, weightN g z ∈ S := by
    intro z
    unfold weightN
    refine S.sum_mem (fun i _ => ?_)
    simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_mem i) (z i)
  have hw_add : ∀ a b : Fin d → ℕ, weightN g (a + b) = weightN g a + weightN g b := by
    intro a b
    unfold weightN
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Nat.left_distrib]
  constructor
  · have h0_eq : aperyLexVec S hS g hg_closure hg_pos 0 = 0 := by
      have hw0 : weightN g (aperyLexVec S hS g hg_closure hg_pos 0) = 0 := by
        rw [weightN_aperyLexVec, apery_zero]
      funext i
      have hxi : g i * aperyLexVec S hS g hg_closure hg_pos 0 i ≤ 0 :=
        (single_le_weightN g (aperyLexVec S hS g hg_closure hg_pos 0) i).trans (le_of_eq hw0)
      have := hg_pos i
      simp only [Pi.zero_apply]
      nlinarith
    rw [← h0_eq]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hmpos, rfl⟩
  · intro x hx y hy_le
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hrlt : r < m := Finset.mem_range.mp hr
    let u : Fin d → ℕ := fun i => aperyLexVec S hS g hg_closure hg_pos r i - y i
    have hyu : y + u = aperyLexVec S hS g hg_closure hg_pos r := by
      funext i
      have := hy_le i
      simp only [Pi.add_apply, u]
      omega
    let r' := weightN g y % m
    have hr'lt : r' < m := Nat.mod_lt _ hmpos
    have hwy_ge : apery S hS r' ≤ weightN g y :=
      apery_le_of_mem_mod S hS (hw_mem y) (Nat.mod_mod _ _).symm
    have hwy_eq : weightN g y = apery S hS r' := by
      by_contra hne
      have hwy_gt : apery S hS r' < weightN g y := by omega
      let cand := apery S hS r' + weightN g u
      have hcand_mem : cand ∈ S := S.add_mem (apery_mem S hS r') (hw_mem u)
      have hcand_lt : cand < apery S hS r := by
        have h1 : weightN g (y + u) = apery S hS r := by
          rw [hyu, weightN_aperyLexVec]
        rw [hw_add] at h1
        omega
      have hcand_mod : cand % m = r % m := by
        have h1 : (apery S hS r' + weightN g u) % m = (weightN g y + weightN g u) % m := by
          rw [Nat.add_mod, apery_mod S hS hr'lt, ← Nat.add_mod]
        rw [h1, ← hw_add, hyu, weightN_aperyLexVec, apery_mod S hS hrlt, Nat.mod_eq_of_lt hrlt]
      have hmin := apery_le_of_mem_mod S hS hcand_mem hcand_mod
      omega
    let z := aperyLexVec S hS g hg_closure hg_pos r'
    have hy_eq_z : y = z := by
      rcases lexLt_trichotomy y z with hyz | heq | hzy
      · exact False.elim (not_lexLt_aperyLexVec S hS g hg_closure hg_pos r' hwy_eq hyz)
      · exact heq
      · have hzu_lt : lexLt (z + u) (y + u) := (lexLt_add_right_iff z y u).mpr hzy
        rw [hyu] at hzu_lt
        have hw_zu : weightN g (z + u) = apery S hS r := by
          rw [hw_add, weightN_aperyLexVec, ← hwy_eq, ← hw_add, hyu, weightN_aperyLexVec]
        exact False.elim (not_lexLt_aperyLexVec S hS g hg_closure hg_pos r hw_zu hzu_lt)
    rw [hy_eq_z]
    exact Finset.mem_image.mpr ⟨r', Finset.mem_range.mpr hr'lt, rfl⟩

theorem unitVec_mem_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_min : ∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS))
    (hg_inj : Function.Injective g) (i : Fin d) :
    unitVec i ∈ aperyDownset S hS g hg_closure
      (fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1) := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_pos : ∀ j : Fin d, 0 < g j :=
    fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
  have hgi_ne_m : g i ≠ m := (Finset.mem_erase.mp (hg_min i)).1
  have hgi_min : IsMinimalGen S (g i) :=
    (mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min i))
  let r := g i % m
  have hrlt : r < m := Nat.mod_lt (g i) hmpos
  have hapery_gi : apery S hS r = g i := by
    have hle : apery S hS r ≤ g i :=
      apery_le_of_mem_mod S hS hgi_min.2.1 (Nat.mod_mod _ _).symm
    by_contra hne
    have hlt : apery S hS r < g i := by omega
    have hamod : apery S hS r % m = r := apery_mod S hS hrlt
    have hdiv : m ∣ (g i - apery S hS r) := by
      have h1 : m * (apery S hS r / m) + r = apery S hS r := by
        simpa [hamod] using Nat.div_add_mod (apery S hS r) m
      have h2 : m * (g i / m) + r = g i := Nat.div_add_mod (g i) m
      have hqle : apery S hS r / m ≤ g i / m := by
        by_contra hqgt
        have : m * (g i / m + 1) ≤ m * (apery S hS r / m) :=
          Nat.mul_le_mul_left m (by omega)
        have : m * (g i / m + 1) = m * (g i / m) + m := by ring
        omega
      refine ⟨g i / m - apery S hS r / m, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have : m * (apery S hS r / m) ≤ m * (g i / m) := Nat.mul_le_mul_left m hqle
      omega
    rcases hdiv with ⟨k, hk⟩
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · omega
      · exact hkp
    rcases Nat.eq_zero_or_pos (apery S hS r) with ha0 | hapos
    · have hgieq : g i = m * k := by omega
      have hkgt1 : 1 < k := by
        by_cases h1k : k = 1
        · rw [h1k, mul_one] at hgieq; exact False.elim (hgi_ne_m hgieq)
        · omega
      have h1 : m * (k - 1) ∈ S := by
        simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (multiplicity_mem S hS) (k - 1)
      have h2 : 0 < m * (k - 1) := Nat.mul_pos hmpos (by omega)
      have hsum : g i = m * (k - 1) + m := by
        rw [hgieq, Nat.mul_sub_left_distrib, mul_one]
        have : m ≤ m * k := Nat.le_mul_of_pos_right m hkpos
        omega
      exact hgi_min.2.2 (m * (k - 1)) m h1 (multiplicity_mem S hS) h2 hmpos hsum
    · have hmk_mem : m * k ∈ S := by
        simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (multiplicity_mem S hS) k
      exact hgi_min.2.2 (apery S hS r) (m * k) (apery_mem S hS r) hmk_mem
        hapos (Nat.mul_pos hmpos hkpos) (by omega)
  let x := aperyLexVec S hS g hg_closure hg_pos r
  have hwx : weightN g x = g i := by
    rw [weightN_aperyLexVec, hapery_gi]
  have hx_eq : x = unitVec i := by
    rcases Nat.eq_zero_or_pos (x i) with hxi0 | hxipos
    · -- If x i = 0, total weight g i is a sum over j ≠ i
      have hdeg_pos : 0 < ∑ j : Fin d, x j := by
        by_contra hdeg0
        have hdeg0' : ∑ j : Fin d, x j = 0 := by omega
        have hall0 : ∀ j : Fin d, x j = 0 :=
          fun j => Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)).trans (le_of_eq hdeg0'))
        have hw0 : weightN g x = 0 := by
          unfold weightN; simp [hall0]
        have := hg_pos i
        omega
      by_cases hdeg1 : ∑ j : Fin d, x j = 1
      · -- Exactly one j has x j = 1
        have hexj : ∃ j : Fin d, 0 < x j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin d, x j = 0 :=
            Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
          omega
        rcases hexj with ⟨j, hjpos⟩
        have hxj1 : x j = 1 := by
          have := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        have hother0 : ∀ l : Fin d, l ≠ j → x l = 0 := by
          intro l hlj
          have hpair : x j + x l ≤ ∑ t : Fin d, x t := by
            have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
            have hmeml : l ∈ Finset.univ.erase j :=
              Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
            have hle := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hmeml
            omega
          omega
        have hw_gj : weightN g x = g j := by
          unfold weightN
          rw [Finset.sum_eq_single j]
          · simp [hxj1]
          · intro l _ hlj; simp [hother0 l hlj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        have hji : j = i := hg_inj (hw_gj.symm.trans hwx)
        subst hji
        omega
      · -- Total degree ≥ 2 splits x = y + z with positive weights in S!
        have hexj : ∃ j : Fin d, 0 < x j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin d, x j = 0 :=
            Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
          omega
        rcases hexj with ⟨j, hjpos⟩
        let y := unitVec j
        let z : Fin d → ℕ := fun l => x l - y l
        have hy_le : ∀ l, y l ≤ x l := by
          intro l
          by_cases hlj : l = j
          · subst hlj; simp only [y, unitVec_self]; omega
          · simp [y, unitVec_ne hlj]
        have hz_pos_deg : 0 < ∑ l : Fin d, z l := by
          have hsum_yz : (∑ l : Fin d, y l) + (∑ l : Fin d, z l) = ∑ l : Fin d, x l := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            have := hy_le l
            dsimp only [z]
            omega
          have hsum_y : ∑ l : Fin d, y l = 1 := by
            rw [Finset.sum_eq_single j]
            · simp [y]
            · intro l _ hlj; simp [y, unitVec_ne hlj]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
          omega
        have hex_z : ∃ l : Fin d, 0 < z l := by
          by_contra hall
          push Not at hall
          have h0 : ∑ l : Fin d, z l = 0 :=
            Finset.sum_eq_zero (fun l _ => Nat.eq_zero_of_le_zero (hall l))
          omega
        rcases hex_z with ⟨l0, hl0⟩
        have hwy_pos : 0 < weightN g y := by
          have hle := single_le_weightN g y j
          have : 0 < g j * y j := by simp [y, hg_pos j]
          omega
        have hwz_pos : 0 < weightN g z := by
          have hle := single_le_weightN g z l0
          have : 0 < g l0 * z l0 := Nat.mul_pos (hg_pos l0) hl0
          omega
        have hg_memS : ∀ l : Fin d, g l ∈ S := by
          intro l
          rw [← hg_closure]
          exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨l, rfl⟩)
        have hwy_S : weightN g y ∈ S :=
          S.sum_mem (fun l _ => by simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_memS l) (y l))
        have hwz_S : weightN g z ∈ S :=
          S.sum_mem (fun l _ => by simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_memS l) (z l))
        have hsum_w : g i = weightN g y + weightN g z := by
          rw [← hwx]
          unfold weightN
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          have := hy_le l
          dsimp only [z]
          rw [← Nat.left_distrib]
          congr 1
          omega
        exact False.elim (hgi_min.2.2 (weightN g y) (weightN g z) hwy_S hwz_S hwy_pos hwz_pos hsum_w)
    · -- x i ≥ 1 forces x i = 1 and x j = 0 for all j ≠ i
      have hsingle : g i * x i ≤ weightN g x := single_le_weightN g x i
      have hxi1 : x i = 1 := by
        have := hg_pos i
        nlinarith
      funext j
      by_cases hji : j = i
      · subst hji; simp [hxi1]
      · rw [unitVec_ne hji]
        have hpair : g i * x i + g j * x j ≤ weightN g x := by
          unfold weightN
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hjmem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have := Finset.single_le_sum (f := fun l => g l * x l) (fun _ _ => Nat.zero_le _) hjmem
          omega
        have := hg_pos j
        rw [hxi1, mul_one, hwx] at hpair
        nlinarith
  rw [← hx_eq]
  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrlt, rfl⟩

theorem sum_weightR_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    ∑ x ∈ aperyDownset S hS g hg_closure hg_pos, weightR (fun i => (g i : ℝ)) x =
      ∑ r ∈ Finset.range (multiplicity S hS), (apery S hS r : ℝ) := by
  unfold aperyDownset
  rw [Finset.sum_image (aperyLexVec_injOn S hS g hg_closure hg_pos)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hw : weightR (fun i => (g i : ℝ)) (aperyLexVec S hS g hg_closure hg_pos r) =
      (weightN g (aperyLexVec S hS g hg_closure hg_pos r) : ℝ) := by
    unfold weightR weightN
    push_cast
    rfl
  rw [hw, weightN_aperyLexVec]

/-- Equation (2): Exact Wilf surplus and left-element identities connecting `n`, `c`, `m`, `e`,
`β = c + m - 1`, and the normalized fiber-endpoint deficit `η = H / (m * β)`. -/
theorem wilf_surplus_and_leftCount_identities (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) {d : ℕ} (he : embeddingDim S hS = d + 1)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    let m := multiplicity S hS
    let c := conductor S hS
    let n := leftCount S hS
    let e := embeddingDim S hS
    let β := maxApery S hS
    let B := aperyDownset S hS g hg_closure hg_pos
    let H := unnormDefectR B (fun i => (g i : ℝ)) (β : ℝ)
    let η := H / ((m : ℝ) * (β : ℝ))
    ((e : ℝ) * (n : ℝ) - (c : ℝ) = (β : ℝ) * η - ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2) ∧
    ((n : ℝ) = (β : ℝ) * (1 + η) / (e : ℝ) - ((m : ℝ) - 1) / 2) := by
  intro m c n e β B H η
  have hmpos : 0 < m := multiplicity_pos S hS
  have hbeta_eq : β = c + m - 1 := maxApery_eq S hS hc
  have hbeta_pos : 0 < β := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbetaR : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heR_eq : (e : ℝ) = (d : ℝ) + 1 := by exact_mod_cast he
  have heR : (e : ℝ) ≠ 0 := by linarith
  have hBdown : IsDownset B := aperyDownset_isDownset S hS g hg_closure hg_pos
  have hBcard : B.card = m := card_aperyDownset S hS g hg_closure hg_pos
  have hH_eq : H = (d : ℝ) * (m : ℝ) * (β : ℝ) - ((d : ℝ) + 1) *
      ∑ r ∈ Finset.range m, (apery S hS r : ℝ) := by
    have h1 := unnormDefectR_eq hBdown (fun i => (g i : ℝ)) (β : ℝ)
    rw [hBcard, sum_weightR_aperyDownset] at h1
    exact h1
  have hcn : n ≤ c := leftCount_le_conductor S hS
  have hm1 : 1 ≤ m := hmpos
  have hbeta_cast : (β : ℝ) = (c : ℝ) + (m : ℝ) - 1 := by
    have : β + 1 = c + m := by omega
    have hcast : ((β + 1 : ℕ) : ℝ) = ((c + m : ℕ) : ℝ) := by rw [this]
    push_cast at hcast
    linarith
  have hgenus_nat := two_mul_sum_apery S hS
  have hgenus : 2 * (∑ r ∈ Finset.range m, (apery S hS r : ℝ)) =
      2 * (m : ℝ) * ((c : ℝ) - (n : ℝ)) + (m : ℝ) * ((m : ℝ) - 1) := by
    have hcast : ((2 * ∑ r ∈ Finset.range m, apery S hS r : ℕ) : ℝ) =
        ((2 * m * (c - n) + m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hgenus_nat
    push_cast [Nat.cast_sub hcn, Nat.cast_sub hm1] at hcast
    exact hcast
  have hbeta_eta : (β : ℝ) * η = H / (m : ℝ) := by
    dsimp only [η]
    field_simp
  have h2H : 2 * (H / (m : ℝ)) =
      2 * (d : ℝ) * (β : ℝ) - ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1)) := by
    have hmul : 2 * H = (m : ℝ) *
        (2 * (d : ℝ) * (β : ℝ) - ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1))) := by
      calc 2 * H
          = 2 * (d : ℝ) * (m : ℝ) * (β : ℝ) -
              ((d : ℝ) + 1) * (2 * ∑ r ∈ Finset.range m, (apery S hS r : ℝ)) := by
              rw [hH_eq]; ring
        _ = (m : ℝ) * (2 * (d : ℝ) * (β : ℝ) -
              ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1))) := by
              rw [hgenus]; ring
    field_simp [hmR]
    linarith
  have hsurp : (e : ℝ) * (n : ℝ) - (c : ℝ) =
      (β : ℝ) * η - ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2 := by
    rw [hbeta_eta]
    nlinarith [h2H, heR_eq, hbeta_cast]
  refine ⟨hsurp, ?_⟩
  have hen : (e : ℝ) * (n : ℝ) = (β : ℝ) * (1 + η) - (e : ℝ) * ((m : ℝ) - 1) / 2 := by
    nlinarith [hsurp, hbeta_cast]
  field_simp [heR] at hen ⊢
  nlinarith

/-
# Section 3: Discrete Simplices, Lemma 1 (Weighted Downset Defect), and Lemma 2 (Simplex SDR)
-/

/-- The discrete standard simplex `P_h = {x ∈ ℕ^d : ∑_i x_i ≤ h}`. -/
def simplex (d h : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (h + 1))).filter
    (fun x => ∑ i : Fin d, x i ≤ h)

theorem mem_simplex_iff {d h : ℕ} {x : Fin d → ℕ} :
    x ∈ simplex d h ↔ ∑ i : Fin d, x i ≤ h := by
  unfold simplex
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun hx => hx.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hxi : x i ≤ ∑ j : Fin d, x j :=
      Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem card_simplex (d h : ℕ) : (simplex d h).card = Nat.choose (h + d) d := by
  induction d generalizing h with
  | zero =>
    have heq : simplex 0 h = {0} := by
      ext x
      rw [mem_simplex_iff, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _; simp
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | succ d ih =>
    let sig := (Finset.range (h + 1)).sigma (fun t => simplex d (h - t))
    have hbij : sig.card = (simplex (d + 1) h).card := by
      refine Finset.card_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨ht, hp2⟩
        have htle : p.1 ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hsum2 : ∑ i : Fin d, p.2 i ≤ h - p.1 := mem_simplex_iff.mp hp2
        rw [mem_simplex_iff, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro p1 _ p2 _ heq
        have h1 : p1.1 = p2.1 := by
          have := congrFun heq 0
          simpa using this
        have h2 : p1.2 = p2.2 := by
          funext i
          have := congrFun heq i.succ
          simpa using this
        cases p1; cases p2
        simp only [Sigma.mk.inj_iff] at h1 h2 ⊢
        exact ⟨h1, h2.recOn (by rfl)⟩
      · intro x hx
        have hsum : ∑ i : Fin (d + 1), x i ≤ h := mem_simplex_iff.mp hx
        rw [Fin.sum_univ_succ] at hsum
        refine ⟨⟨x 0, fun i => x i.succ⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp only; exact Finset.mem_range.mpr (by omega)
        · dsimp only; rw [mem_simplex_iff]; omega
        · funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
    have hockey : ∀ H : ℕ, ∑ s ∈ Finset.range (H + 1), Nat.choose (s + d) d =
        Nat.choose (H + (d + 1)) (d + 1) := by
      intro H
      induction H with
      | zero => simp
      | succ H ihH =>
        rw [Finset.sum_range_succ, ihH]
        have h1 : H + 1 + (d + 1) = (H + d + 1) + 1 := by omega
        have h2 : H + (d + 1) = H + d + 1 := by omega
        have h3 : H + 1 + d = H + d + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ (H + d + 1) d, add_comm]
    rw [← hbij, Finset.card_sigma]
    have hcongr : ∑ t ∈ Finset.range (h + 1), (simplex d (h - t)).card =
        ∑ t ∈ Finset.range (h + 1), Nat.choose ((h - t) + d) d :=
      Finset.sum_congr rfl (fun t _ => ih (h - t))
    rw [hcongr]
    have hrefl := Finset.sum_range_reflect (fun s => Nat.choose (s + d) d) (h + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hrefl, hockey h]

theorem card_simplex_zero (d : ℕ) : (simplex d 0).card = 1 := by
  rw [card_simplex, zero_add, Nat.choose_self]

theorem card_simplex_one (d : ℕ) : (simplex d 1).card = d + 1 := by
  rw [card_simplex, add_comm 1 d, Nat.choose_succ_self_right]

/-- **Lemma 1** (Finite weighted downset endpoint-defect bound):
Let `B ⊆ ℕ^d` (`d ≥ 1`) be any finite downset containing the coordinate units `e_i`,
let `g_i > 0` be positive real weights, and let `β` satisfy `w(x) ≤ β` on `B`
(in particular `β = max_{x ∈ B} w(x)`). If `B ≠ P_h` for every simplex `P_h`, then
`H := ∑_i ∑_{x ∈ B} (β - w(update x i L_i(x))) ≥ β / 2`. -/
theorem weighted_downset_defect_ge_half_max {d : ℕ} (hd : 1 ≤ d)
    (B : Finset (Fin d → ℕ)) (hB : IsDownset B)
    (hunits : ∀ i : Fin d, unitVec i ∈ B)
    (g : Fin d → ℝ) (hg : ∀ i : Fin d, 0 < g i)
    (β : ℝ) (hβ_ub : ∀ x ∈ B, weightR g x ≤ β)
    (hnot_simplex : ∀ h : ℕ, B ≠ simplex d h) :
    β / 2 ≤ unnormDefectR B g β := by
  let i0 : Fin d := ⟨0, hd⟩
  have hgi_le_β : ∀ i : Fin d, g i ≤ β := by
    intro i
    rw [← weightR_unitVec g i]
    exact hβ_ub (unitVec i) (hunits i)
  have hβ_pos : 0 < β := lt_of_lt_of_le (hg i0) (hgi_le_β i0)
  have hslack_nonneg : ∀ (i : Fin d) {x : Fin d → ℕ}, x ∈ B →
      0 ≤ β - weightR g (Function.update x i (fiberLen B i x)) := by
    intro i x hx
    have hmem := update_fiberLen_mem hB i hx
    linarith [hβ_ub _ hmem]
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  let gmin := Finset.univ.inf' huniv_ne g
  have hgmin_pos : 0 < gmin := by
    rcases Finset.exists_mem_eq_inf' huniv_ne g with ⟨i, _, heq⟩
    change 0 < Finset.inf' Finset.univ huniv_ne g
    rw [heq]; exact hg i
  have hgmin_le : ∀ i : Fin d, gmin ≤ g i := fun i => Finset.inf'_le g (Finset.mem_univ i)
  let K := Nat.floor (β / gmin) + 1
  let Below := (Fintype.piFinset (fun _ : Fin d => Finset.range K)).filter
    (fun z => weightR g z ≤ β)
  have hmem_Below : ∀ z : Fin d → ℕ, z ∈ Below ↔ weightR g z ≤ β := by
    intro z
    unfold Below
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · exact fun hz => hz.2
    · intro hw
      refine ⟨fun i => ?_, hw⟩
      have hsingle : g i * (z i : ℝ) ≤ weightR g z := by
        unfold weightR
        exact Finset.single_le_sum (f := fun j => g j * (z j : ℝ))
          (fun j _ => mul_nonneg (le_of_lt (hg j)) (Nat.cast_nonneg _)) (Finset.mem_univ i)
      have hgm : gmin * (z i : ℝ) ≤ β := by
        have h1 : gmin * (z i : ℝ) ≤ g i * (z i : ℝ) :=
          mul_le_mul_of_nonneg_right (hgmin_le i) (Nat.cast_nonneg _)
        linarith
      have hdiv : (z i : ℝ) ≤ β / gmin := (le_div_iff₀ hgmin_pos).mpr (by linarith)
      have hlt_fl : β / gmin < (Nat.floor (β / gmin) : ℝ) + 1 :=
        Nat.lt_floor_add_one (β / gmin)
      have hcast : (z i : ℝ) < (K : ℝ) := by
        dsimp only [K]
        push_cast
        linarith
      exact_mod_cast hcast
  by_cases hhole : (Below \ B).Nonempty
  · -- Case 1: Minimal missing point z₀ ∈ Below \ B
    rcases Finset.exists_min_image (Below \ B) (fun z => ∑ i : Fin d, z i) hhole with
      ⟨z0, hz0_diff, hz0_min⟩
    have hz0_Below : z0 ∈ Below := (Finset.mem_sdiff.mp hz0_diff).1
    have hz0_notB : z0 ∉ B := (Finset.mem_sdiff.mp hz0_diff).2
    have hwz0 : weightR g z0 ≤ β := (hmem_Below z0).mp hz0_Below
    have hdeg_pos : 1 ≤ ∑ i : Fin d, z0 i := by
      by_contra h0
      have hall0 : ∀ i : Fin d, z0 i = 0 := by
        intro i
        have := Finset.single_le_sum (f := z0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hz0_eq : z0 = 0 := funext hall0
      rw [hz0_eq] at hz0_notB
      exact hz0_notB hB.1
    have hcoord_lb : ∀ i : Fin d,
        (z0 i : ℝ) * (β - weightR g z0 + g i) ≤
          ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) := by
      intro i
      rcases Nat.eq_zero_or_pos (z0 i) with hzi0 | hzipos
      · rw [hzi0, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg (fun x hx => hslack_nonneg i hx)
      · let y := Function.update z0 i (z0 i - 1)
        have hwy : weightR g y = weightR g z0 - g i := by
          rw [weightR_update]
          have hcast : ((z0 i - 1 : ℕ) : ℝ) = (z0 i : ℝ) - 1 := by
            rw [Nat.cast_sub hzipos, Nat.cast_one]
          rw [hcast]; ring
        have hy_Below : y ∈ Below := (hmem_Below y).mpr (by linarith [hg i])
        have hdegy : ∑ j : Fin d, y j < ∑ j : Fin d, z0 j := by
          have h1 : ∑ j : Fin d, y j = (z0 i - 1) + ∑ j ∈ Finset.univ.erase i, z0 j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [y, Function.update_self]
            congr 1
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have h2 : ∑ j : Fin d, z0 j = z0 i + ∑ j ∈ Finset.univ.erase i, z0 j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          omega
        have hy_B : y ∈ B := by
          by_contra hy_notB
          exact not_le_of_gt hdegy (hz0_min y (Finset.mem_sdiff.mpr ⟨hy_Below, hy_notB⟩))
        have hLy : fiberLen B i y = z0 i - 1 := by
          apply le_antisymm
          · by_contra hgt
            have hge : z0 i ≤ fiberLen B i y := by omega
            have hz0_in : Function.update y i (z0 i) ∈ B :=
              (update_mem_iff_le_fiberLen hB i hy_B (z0 i)).mpr hge
            have hupd : Function.update y i (z0 i) = z0 := by
              dsimp only [y]
              rw [Function.update_idem, Function.update_eq_self]
            rw [hupd] at hz0_in
            exact hz0_notB hz0_in
          · have hy_upd : Function.update y i (z0 i - 1) ∈ B := by
              dsimp only [y]; rw [Function.update_idem]; exact hy_B
            exact (update_mem_iff_le_fiberLen hB i hy_B (z0 i - 1)).mp hy_upd
        let Fi := (Finset.range (z0 i)).image (fun t => Function.update z0 i t)
        have hFi_sub : Fi ⊆ B := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          have htle : t ≤ z0 i - 1 := by
            have := Finset.mem_range.mp ht; omega
          have heq_upd : Function.update z0 i t = Function.update y i t := by
            dsimp only [y]; rw [Function.update_idem]
          rw [heq_upd, update_mem_iff_le_fiberLen hB i hy_B, hLy]
          exact htle
        have hFi_inj : Set.InjOn (fun t : ℕ => Function.update z0 i t) (Finset.range (z0 i)) := by
          intro t1 _ t2 _ heq
          have := congrFun heq i
          simpa using this
        have hFi_sum : ∑ x ∈ Fi, (β - weightR g (Function.update x i (fiberLen B i x))) =
            (z0 i : ℝ) * (β - weightR g z0 + g i) := by
          rw [Finset.sum_image hFi_inj]
          have hcongr : ∑ t ∈ Finset.range (z0 i),
              (β - weightR g (Function.update (Function.update z0 i t) i
                (fiberLen B i (Function.update z0 i t)))) =
              ∑ _t ∈ Finset.range (z0 i), (β - weightR g z0 + g i) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have hL : fiberLen B i (Function.update z0 i t) = z0 i - 1 := by
              rw [fiberLen_update]; dsimp only [y] at hLy; rw [fiberLen_update] at hLy; exact hLy
            rw [hL, Function.update_idem]
            change β - weightR g y = β - weightR g z0 + g i
            linarith [hwy]
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (z0 i : ℝ) * (β - weightR g z0 + g i)
            = ∑ x ∈ Fi, (β - weightR g (Function.update x i (fiberLen B i x))) := hFi_sum.symm
          _ ≤ ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hFi_sub (fun x hx _ => hslack_nonneg i hx)
    have hsum_lb : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) ≤ unnormDefectR B g β :=
      Finset.sum_le_sum (fun i _ => hcoord_lb i)
    have hident : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) =
        (∑ i : Fin d, (z0 i : ℝ)) * (β - weightR g z0) + weightR g z0 := by
      have h1 : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) =
          (∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0)) +
            ∑ i : Fin d, g i * (z0 i : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, ← Finset.sum_mul]
      rfl
    have hdegR : (1 : ℝ) ≤ ∑ i : Fin d, (z0 i : ℝ) := by exact_mod_cast hdeg_pos
    have hge_β : β ≤ (∑ i : Fin d, (z0 i : ℝ)) * (β - weightR g z0) + weightR g z0 := by
      nlinarith [hwz0, hdegR]
    linarith
  · -- Case 2: Full sublevel set B = {z : w(z) ≤ β}
    have hB_iff : ∀ z : Fin d → ℕ, z ∈ B ↔ weightR g z ≤ β := by
      intro z
      constructor
      · exact fun hz => hβ_ub z hz
      · intro hw
        have hzB : z ∈ Below := (hmem_Below z).mpr hw
        by_contra hnotB
        exact hhole ⟨z, Finset.mem_sdiff.mpr ⟨hzB, hnotB⟩⟩
    let hc : Fin d → ℕ := fun i => Nat.floor (β / g i)
    have hhc_pos : ∀ i : Fin d, 1 ≤ hc i := by
      intro i
      have : ((1 : ℕ) : ℝ) ≤ β / g i := by
        simpa using (one_le_div (hg i)).mpr (hgi_le_β i)
      exact Nat.le_floor this
    have hhc_le : ∀ i : Fin d, (hc i : ℝ) * g i ≤ β := by
      intro i
      have hpos : 0 ≤ β / g i := div_nonneg (le_of_lt hβ_pos) (le_of_lt (hg i))
      exact (le_div_iff₀ (hg i)).mp (Nat.floor_le hpos)
    have hhc_gt : ∀ i : Fin d, β < ((hc i : ℝ) + 1) * g i := by
      intro i
      exact (div_lt_iff₀ (hg i)).mp (Nat.lt_floor_add_one (β / g i))
    rcases Finset.exists_mem_eq_inf' huniv_ne hc with ⟨iG, _, hiG_eq⟩
    let h := hc iG
    have hh_pos : 1 ≤ h := hhc_pos iG
    have hh_le_all : ∀ i : Fin d, h ≤ hc i := by
      intro i
      dsimp only [h]
      rw [← hiG_eq]
      exact Finset.inf'_le hc (Finset.mem_univ i)
    by_cases hall_eq : ∀ i : Fin d, hc i = h
    · -- Subcase 2a: All ⌊β / g_i⌋ = h forces B = P_h, contradiction!
      exfalso
      apply hnot_simplex h
      ext x
      rw [hB_iff, mem_simplex_iff]
      constructor
      · intro hw
        by_contra hsum_gt
        have hsum_ge : h + 1 ≤ ∑ i : Fin d, x i := by omega
        have hsumR : ((h : ℝ) + 1) ≤ ∑ i : Fin d, (x i : ℝ) := by exact_mod_cast hsum_ge
        have hhex : ∃ j : Fin d, 0 < x j := by
          by_contra hall0
          push Not at hall0
          have h0 : ∑ i : Fin d, x i = 0 :=
            Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall0 i))
          omega
        rcases hhex with ⟨j0, hj0⟩
        have hstrict : (β / ((h : ℝ) + 1)) * (∑ i : Fin d, (x i : ℝ)) < weightR g x := by
          rw [Finset.mul_sum]
          unfold weightR
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
          · have hgi_gt : β / ((h : ℝ) + 1) < g i := by
              have := hhc_gt i; rw [hall_eq i] at this
              exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
            exact mul_le_mul_of_nonneg_right (le_of_lt hgi_gt) (Nat.cast_nonneg _)
          · have hgj_gt : β / ((h : ℝ) + 1) < g j0 := by
              have := hhc_gt j0; rw [hall_eq j0] at this
              exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
            have hxj_pos : (0 : ℝ) < (x j0 : ℝ) := Nat.cast_pos.mpr hj0
            exact mul_lt_mul_of_pos_right hgj_gt hxj_pos
        have h1 : β ≤ (β / ((h : ℝ) + 1)) * (∑ i : Fin d, (x i : ℝ)) := by
          have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
          have : (β / ((h : ℝ) + 1)) * ((h : ℝ) + 1) = β := div_mul_cancel₀ β (ne_of_gt hh1pos)
          nlinarith [mul_le_mul_of_nonneg_left hsumR (div_nonneg (le_of_lt hβ_pos) (le_of_lt hh1pos))]
        linarith
      · intro hsum_le
        have hsumR : (∑ i : Fin d, (x i : ℝ)) ≤ (h : ℝ) := by exact_mod_cast hsum_le
        have hhRpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
        calc weightR g x
            = ∑ i : Fin d, g i * (x i : ℝ) := rfl
          _ ≤ ∑ i : Fin d, (β / (h : ℝ)) * (x i : ℝ) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hgi_le : g i ≤ β / (h : ℝ) := by
                have := hhc_le i; rw [hall_eq i] at this
                exact (le_div_iff₀ hhRpos).mpr (by linarith)
              exact mul_le_mul_of_nonneg_right hgi_le (Nat.cast_nonneg _)
          _ = (β / (h : ℝ)) * ∑ i : Fin d, (x i : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ (β / (h : ℝ)) * (h : ℝ) :=
              mul_le_mul_of_nonneg_left hsumR (div_nonneg (le_of_lt hβ_pos) (le_of_lt hhRpos))
          _ = β := div_mul_cancel₀ β (ne_of_gt hhRpos)
    · -- Subcase 2b: Distinct coordinate floors h_{i_a} > h_{i_G} = h ≥ 1
      push Not at hall_eq
      rcases hall_eq with ⟨ia, hia_ne⟩
      have hia_gt : h < hc ia := lt_of_le_of_ne (hh_le_all ia) (Ne.symm hia_ne)
      have hia_ge : h + 1 ≤ hc ia := hia_gt
      have hia_ne_iG : ia ≠ iG := by
        intro heq; subst heq; exact Nat.lt_irrefl h hia_gt
      let a := g ia
      let G := g iG
      have ha_pos : 0 < a := hg ia
      have hG_pos : 0 < G := hg iG
      have ha_bound : ((h : ℝ) + 1) * a ≤ β := by
        have h1 : ((h : ℝ) + 1) ≤ (hc ia : ℝ) := by exact_mod_cast hia_ge
        nlinarith [hhc_le ia]
      have hG_le : (h : ℝ) * G ≤ β := hhc_le iG
      have hG_gt : β < ((h : ℝ) + 1) * G := hhc_gt iG
      have ha_lt_G : a < G := by
        have : ((h : ℝ) + 1) * a < ((h : ℝ) + 1) * G := lt_of_le_of_lt ha_bound hG_gt
        have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
        nlinarith
      -- Single coordinate iG contribution lower-bounds H
      have hiG_le_H : ∑ x ∈ B, (β - weightR g (Function.update x iG (fiberLen B iG x))) ≤
          unnormDefectR B g β := by
        unfold unnormDefectR
        exact Finset.single_le_sum
          (f := fun i => ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))))
          (fun i _ => Finset.sum_nonneg (fun x hx => hslack_nonneg i hx))
          (Finset.mem_univ iG)
      let s : ℕ → ℕ := fun k => Nat.floor ((β - ((k : ℝ) + 1) * G) / a) + 1
      have hs_pos : ∀ k : ℕ, 1 ≤ s k := fun _ => by dsimp only [s]; omega
      have hs_bounds : ∀ k < h,
          ((k : ℝ) + 1) * G - a ≤ β - (s k : ℝ) * a ∧
          β - (s k : ℝ) * a < ((k : ℝ) + 1) * G := by
        intro k hk
        have hk1 : (k : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hk
        have hnum_nn : 0 ≤ (β - ((k : ℝ) + 1) * G) / a := by
          apply div_nonneg _ (le_of_lt ha_pos)
          nlinarith
        have hfl_le := Nat.floor_le hnum_nn
        have hfl_lt := Nat.lt_floor_add_one ((β - ((k : ℝ) + 1) * G) / a)
        have hsk_cast : (s k : ℝ) = (Nat.floor ((β - ((k : ℝ) + 1) * G) / a) : ℝ) + 1 := by
          dsimp only [s]; push_cast; rfl
        have hmul1 : (Nat.floor ((β - ((k : ℝ) + 1) * G) / a) : ℝ) * a ≤
            β - ((k : ℝ) + 1) * G := (le_div_iff₀ ha_pos).mp hfl_le
        have hmul2 : β - ((k : ℝ) + 1) * G < (s k : ℝ) * a := by
          rw [hsk_cast]; exact (div_lt_iff₀ ha_pos).mp hfl_lt
        constructor <;> nlinarith
      have hs_inj : ∀ k1 < h, ∀ k2 < h, s k1 = s k2 → k1 = k2 := by
        intro k1 hk1 k2 hk2 hseq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk12 : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast hlt
          have hb1 := (hs_bounds k1 hk1).2
          have hb2 := (hs_bounds k2 hk2).1
          rw [hseq] at hb1
          nlinarith
        · have hk21 : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hgt
          have hb1 := (hs_bounds k1 hk1).1
          have hb2 := (hs_bounds k2 hk2).2
          rw [hseq] at hb1
          nlinarith
      -- Two-axis point constructor p(u, t) = u * e_{ia} + t * e_{iG}
      let pt : ℕ → ℕ → (Fin d → ℕ) :=
        fun u t => Function.update (Function.update 0 ia u) iG t
      have hpt_ia : ∀ u t : ℕ, pt u t ia = u := by
        intro u t; simp [pt, Function.update_of_ne hia_ne_iG]
      have hpt_iG : ∀ u t : ℕ, pt u t iG = t := by
        intro u t; simp [pt]
      have hpt_weight : ∀ u t : ℕ, weightR g (pt u t) = (u : ℝ) * a + (t : ℝ) * G := by
        intro u t
        dsimp only [pt]
        rw [weightR_update, weightR_update, weightR_zero]
        simp only [Function.update_of_ne hia_ne_iG.symm, Pi.zero_apply, Nat.cast_zero]
        ring
      -- Axis fiber (u = 0, 0 ≤ t ≤ h) and off-axis fibers (u = s k, 0 ≤ t ≤ k for k < h)
      let Faxis : Finset (Fin d → ℕ) := (Finset.range (h + 1)).image (pt 0)
      let Foff : ℕ → Finset (Fin d → ℕ) := fun k => (Finset.range (k + 1)).image (pt (s k))
      have hL_axis : ∀ t ≤ h, fiberLen B iG (pt 0 t) = h := by
        intro t _
        have h0h_B : pt 0 h ∈ B := (hB_iff (pt 0 h)).mpr (by rw [hpt_weight]; simp [hG_le])
        have h0h1_notB : pt 0 (h + 1) ∉ B := by
          rw [hB_iff, hpt_weight]; push_cast; linarith
        have hupd_eq : ∀ r : ℕ, Function.update (pt 0 t) iG r = pt 0 r := by
          intro r; dsimp only [pt]; rw [Function.update_idem]
        have hpt0t_B : pt 0 t ∈ B := (hB_iff (pt 0 t)).mpr (by
          rw [hpt_weight]
          simp only [Nat.cast_zero, zero_mul, zero_add]
          have htR : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast ‹t ≤ h›
          nlinarith)
        apply le_antisymm
        · by_contra hgt
          have hge : h + 1 ≤ fiberLen B iG (pt 0 t) := by omega
          have hin := (update_mem_iff_le_fiberLen hB iG hpt0t_B (h + 1)).mpr hge
          rw [hupd_eq] at hin
          exact h0h1_notB hin
        · have hin : Function.update (pt 0 t) iG h ∈ B := by rw [hupd_eq]; exact h0h_B
          exact (update_mem_iff_le_fiberLen hB iG hpt0t_B h).mp hin
      have hL_off : ∀ k < h, ∀ t ≤ k, fiberLen B iG (pt (s k) t) = k := by
        intro k hk t htk
        have hb := hs_bounds k hk
        have hsk_k_B : pt (s k) k ∈ B := (hB_iff _).mpr (by
          rw [hpt_weight]; linarith [hb.1, ha_lt_G])
        have hsk_k1_notB : pt (s k) (k + 1) ∉ B := by
          rw [hB_iff, hpt_weight]; push_cast; linarith [hb.2]
        have hupd_eq : ∀ r : ℕ, Function.update (pt (s k) t) iG r = pt (s k) r := by
          intro r; dsimp only [pt]; rw [Function.update_idem]
        have hpt_B : pt (s k) t ∈ B := (hB_iff _).mpr (by
          rw [hpt_weight]
          have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
          nlinarith [hb.1, ha_lt_G])
        apply le_antisymm
        · by_contra hgt
          have hge : k + 1 ≤ fiberLen B iG (pt (s k) t) := by omega
          have hin := (update_mem_iff_le_fiberLen hB iG hpt_B (k + 1)).mpr hge
          rw [hupd_eq] at hin
          exact hsk_k1_notB hin
        · have hin : Function.update (pt (s k) t) iG k ∈ B := by rw [hupd_eq]; exact hsk_k_B
          exact (update_mem_iff_le_fiberLen hB iG hpt_B k).mp hin
      have hFaxis_sub : Faxis ⊆ B := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        have htle : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have htR : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast htle
        rw [hB_iff, hpt_weight]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        nlinarith
      have hFoff_sub : ∀ k ∈ Finset.range h, Foff k ⊆ B := by
        intro k hk x hx
        have hklt : k < h := Finset.mem_range.mp hk
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        have htle : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htle
        rw [hB_iff, hpt_weight]; nlinarith [(hs_bounds k hklt).1, ha_lt_G]
      let Uoff := (Finset.range h).biUnion Foff
      have hdisj_off : Set.PairwiseDisjoint (Finset.range h : Set ℕ) Foff := by
        intro k1 hk1 k2 hk2 hne
        change Disjoint (Foff k1) (Foff k2)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨t1, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨t2, _, heq⟩
        have hia_eq : s k1 = s k2 := by
          have := congrFun heq ia
          rw [hpt_ia, hpt_ia] at this
          exact this.symm
        exact hne (hs_inj k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2) hia_eq)
      have hdisj_axis : Disjoint Faxis Uoff := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨t1, _, rfl⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨k, _, hxk⟩
        rcases Finset.mem_image.mp hxk with ⟨t2, _, heq⟩
        have hia_eq := congrFun heq ia
        rw [hpt_ia, hpt_ia] at hia_eq
        have := hs_pos k
        omega
      have hU_sub : Faxis ∪ Uoff ⊆ B := by
        rw [Finset.union_subset_iff]
        exact ⟨hFaxis_sub, Finset.biUnion_subset.mpr hFoff_sub⟩
      let slk : (Fin d → ℕ) → ℝ :=
        fun x => β - weightR g (Function.update x iG (fiberLen B iG x))
      have hsum_axis : ∑ x ∈ Faxis, slk x = ((h : ℝ) + 1) * (β - (h : ℝ) * G) := by
        have hinj0 : Set.InjOn (pt 0) (Finset.range (h + 1)) := by
          intro t1 _ t2 _ heq
          have := congrFun heq iG; rwa [hpt_iG, hpt_iG] at this
        rw [Finset.sum_image hinj0]
        have hcongr : ∑ t ∈ Finset.range (h + 1), slk (pt 0 t) =
            ∑ _t ∈ Finset.range (h + 1), (β - (h : ℝ) * G) := by
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have htle : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          dsimp only [slk]
          rw [hL_axis t htle]
          have : Function.update (pt 0 t) iG h = pt 0 h := by
            dsimp only [pt]; rw [Function.update_idem]
          rw [this, hpt_weight]
          simp
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      have hsum_off_k : ∀ k ∈ Finset.range h,
          ((k : ℝ) + 1) * (G - a) ≤ ∑ x ∈ Foff k, slk x := by
        intro k hk
        have hklt : k < h := Finset.mem_range.mp hk
        have hinjk : Set.InjOn (pt (s k)) (Finset.range (k + 1)) := by
          intro t1 _ t2 _ heq
          have := congrFun heq iG; rwa [hpt_iG, hpt_iG] at this
        rw [Finset.sum_image hinjk]
        calc ((k : ℝ) + 1) * (G - a)
            = ∑ _t ∈ Finset.range (k + 1), (G - a) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          _ ≤ ∑ t ∈ Finset.range (k + 1), slk (pt (s k) t) := by
                refine Finset.sum_le_sum (fun t ht => ?_)
                have htle : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                dsimp only [slk]
                rw [hL_off k hklt t htle]
                have : Function.update (pt (s k) t) iG k = pt (s k) k := by
                  dsimp only [pt]; rw [Function.update_idem]
                rw [this, hpt_weight]
                linarith [(hs_bounds k hklt).1]
      have hsum_Uoff : (∑ k ∈ Finset.range h, ((k : ℝ) + 1)) * (G - a) ≤ ∑ x ∈ Uoff, slk x := by
        rw [Finset.sum_mul, Finset.sum_biUnion hdisj_off]
        exact Finset.sum_le_sum hsum_off_k
      have htri : 2 * (∑ k ∈ Finset.range h, ((k : ℝ) + 1)) = (h : ℝ) * ((h : ℝ) + 1) := by
        have hnat : (∑ k ∈ Finset.range h, k) * 2 + 2 * h = h * (h + 1) := by
          rw [Finset.sum_range_id_mul_two]
          rcases h with _ | h'
          · simp
          · simp only [Nat.add_sub_cancel]; ring
        have hcast : ((∑ k ∈ Finset.range h, k : ℕ) : ℝ) * 2 + 2 * (h : ℝ) =
            (h : ℝ) * ((h : ℝ) + 1) := by exact_mod_cast hnat
        have hsplit : ∑ k ∈ Finset.range h, ((k : ℝ) + 1) =
            (∑ k ∈ Finset.range h, (k : ℝ)) + (h : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast at hcast
        linarith
      have htotal_iG : ((h : ℝ) + 1) * β - ((h : ℝ) * ((h : ℝ) + 1) / 2) * (a + G) ≤
          ∑ x ∈ B, slk x := by
        have h1 : ∑ x ∈ Faxis ∪ Uoff, slk x ≤ ∑ x ∈ B, slk x :=
          Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun x hx _ => hslack_nonneg iG hx)
        rw [Finset.sum_union hdisj_axis, hsum_axis] at h1
        nlinarith [h1, hsum_Uoff, htri]
      have hhalf : β / 2 ≤ ((h : ℝ) + 1) * β - ((h : ℝ) * ((h : ℝ) + 1) / 2) * (a + G) := by
        have hhR_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        nlinarith [ha_bound, hG_le, mul_le_mul_of_nonneg_left ha_bound hhR_nn,
          mul_le_mul_of_nonneg_left hG_le (by linarith : (0 : ℝ) ≤ (h : ℝ) + 1)]
      linarith

/-- Signed test set `D = {z ∈ ℤ^d : |z^+|_1 ≤ h - 1, |z^-|_1 ≤ 1}` for Lemma 2. -/
def signedSimplexTest (d h : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-1 : ℤ) (h : ℤ))).filter
    (fun z => (∑ i : Fin d, Int.toNat (z i) ≤ h - 1) ∧
              (∑ i : Fin d, Int.toNat (-z i) ≤ 1))

theorem int_eq_toNat_sub_toNat_neg (z : ℤ) :
    (Int.toNat z : ℤ) - (Int.toNat (-z) : ℤ) = z := by
  omega

theorem toNat_sub_le_add (a b : ℤ) :
    Int.toNat (a - b) ≤ Int.toNat a + Int.toNat (-b) := by
  omega

theorem card_simplex_lt_signedSimplexTest {d h : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h) :
    (simplex d h).card < (signedSimplexTest d h).card := by
  let S0 := simplex d (h - 1)
  let Fh := (simplex d h).filter (fun y => ∑ j : Fin d, y j = h)
  have hsplit_Ph : simplex d h = S0 ∪ Fh := by
    ext y
    simp only [Finset.mem_union, S0, Fh, Finset.mem_filter, mem_simplex_iff]
    omega
  have hdisj_Ph : Disjoint S0 Fh := by
    rw [Finset.disjoint_left]
    intro y hy0 hyF
    have h1 := mem_simplex_iff.mp hy0
    have h2 := (Finset.mem_filter.mp hyF).2
    omega
  have hcard_Ph : (simplex d h).card = S0.card + Fh.card := by
    rw [hsplit_Ph, Finset.card_union_of_disjoint hdisj_Ph]
  let SigA : Finset (Fin d × (Fin d → ℕ)) :=
    ((Finset.univ : Finset (Fin d)) ×ˢ S0).filter (fun p => p.2 p.1 = 0)
  let emb0 : (Fin d → ℕ) → (Fin d → ℤ) := fun x j => (x j : ℤ)
  let emb1 : (Fin d × (Fin d → ℕ)) → (Fin d → ℤ) :=
    fun p => Function.update (fun j => (p.2 j : ℤ)) p.1 (-1)
  let D0 := S0.image emb0
  let D1 := SigA.image emb1
  have hD0_card : D0.card = S0.card := by
    refine Finset.card_image_of_injOn (fun x1 _ x2 _ heq => ?_)
    funext j
    have := congrFun heq j
    dsimp only [emb0] at this
    exact_mod_cast this
  have hD1_card : D1.card = SigA.card := by
    refine Finset.card_image_of_injOn (fun p1 hp1 p2 hp2 heq => ?_)
    have hx1_0 : p1.2 p1.1 = 0 := (Finset.mem_filter.mp hp1).2
    have hx2_0 : p2.2 p2.1 = 0 := (Finset.mem_filter.mp hp2).2
    have hi_eq : p1.1 = p2.1 := by
      by_contra hne
      have hval := congrFun heq p1.1
      dsimp only [emb1] at hval
      rw [Function.update_self, Function.update_of_ne hne] at hval
      omega
    have hx_eq : p1.2 = p2.2 := by
      funext j
      by_cases hj : j = p1.1
      · rw [hj, hx1_0, hi_eq, hx2_0]
      · have hval := congrFun heq j
        dsimp only [emb1] at hval
        have hj2 : j ≠ p2.1 := by rwa [← hi_eq]
        rw [Function.update_of_ne hj, Function.update_of_ne hj2] at hval
        exact_mod_cast hval
    exact Prod.ext hi_eq hx_eq
  have hdisj_D : Disjoint D0 D1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨p, _, heq⟩
    have hval := congrFun heq p.1
    dsimp only [emb0, emb1] at hval
    rw [Function.update_self] at hval
    omega
  have hD_sub : D0 ∪ D1 ⊆ signedSimplexTest d h := by
    rw [Finset.union_subset_iff]
    constructor
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hsum : ∑ i : Fin d, x i ≤ h - 1 := mem_simplex_iff.mp hx
      unfold signedSimplexTest
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hxi : x i ≤ ∑ j : Fin d, x j :=
          Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp only [emb0]; omega
      · have : ∀ i : Fin d, Int.toNat (emb0 x i) = x i := fun i => by simp [emb0]
        simp only [this]; exact hsum
      · have : ∀ i : Fin d, Int.toNat (-emb0 x i) = 0 := fun i => by dsimp only [emb0]; omega
        simp [this]
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hxi0⟩
      have hxS0 : p.2 ∈ S0 := (Finset.mem_product.mp hp_prod).2
      have hsum : ∑ j : Fin d, p.2 j ≤ h - 1 := mem_simplex_iff.mp hxS0
      unfold signedSimplexTest
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        by_cases hjp : j = p.1
        · subst hjp; simp [emb1]
        · dsimp only [emb1]; rw [Function.update_of_ne hjp]
          have hxj : p.2 j ≤ ∑ l : Fin d, p.2 l :=
            Finset.single_le_sum (f := p.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
      · have hpos_eq : ∀ j : Fin d, Int.toNat (emb1 p j) = p.2 j := by
          intro j
          by_cases hjp : j = p.1
          · subst hjp; simp [emb1, hxi0]
          · dsimp only [emb1]; rw [Function.update_of_ne hjp]; simp
        simp only [hpos_eq]; exact hsum
      · have hneg_sum : ∑ j : Fin d, Int.toNat (-emb1 p j) = 1 := by
          rw [Finset.sum_eq_single p.1]
          · simp [emb1]
          · intro j _ hjp
            dsimp only [emb1]; rw [Function.update_of_ne hjp]; omega
          · intro ha; exact False.elim (ha (Finset.mem_univ p.1))
        omega
  -- Strict injection Fh → SigA missing (1, unitVec 0)
  have hFh_lt_SigA : Fh.card < SigA.card := by
    have hpos_Fh : ∀ y ∈ Fh, (Finset.univ.filter (fun j : Fin d => 0 < y j)).Nonempty := by
      intro y hy
      have hsum : ∑ j : Fin d, y j = h := (Finset.mem_filter.mp hy).2
      by_contra hempty
      have hall0 : ∀ j : Fin d, y j = 0 := by
        intro j
        by_contra hjne
        exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hjne⟩⟩
      have h0 : ∑ j : Fin d, y j = 0 := Finset.sum_eq_zero (fun j _ => hall0 j)
      omega
    let phi : (Fin d → ℕ) → (Fin d × (Fin d → ℕ)) := fun y =>
      if hy : y ∈ Fh then
        let imin := (Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)
        (imin, Function.update y imin 0)
      else (⟨0, by omega⟩, 0)
    have hphi_maps : Fh.image phi ⊆ SigA := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      have hphi_eq : phi y =
          ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy),
           Function.update y ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)) 0) :=
        dif_pos hy
      rw [hphi_eq]
      let Spos := Finset.univ.filter (fun j : Fin d => 0 < y j)
      let imin := Spos.min' (hpos_Fh y hy)
      have himin_mem : imin ∈ Spos := Finset.min'_mem Spos (hpos_Fh y hy)
      have hy_imin_pos : 0 < y imin := (Finset.mem_filter.mp himin_mem).2
      have hy_sum : ∑ j : Fin d, y j = h := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ imin, ?_⟩, ?_⟩
      · rw [mem_simplex_iff]
        have h1 : (∑ j : Fin d, Function.update y imin 0 j) + y imin = ∑ j : Fin d, y j := by
          have ha := Finset.add_sum_erase Finset.univ (Function.update y imin 0)
            (Finset.mem_univ imin)
          have hb := Finset.add_sum_erase Finset.univ y (Finset.mem_univ imin)
          simp only [Function.update_self, zero_add] at ha
          have hcongr : ∑ j ∈ Finset.univ.erase imin, Function.update y imin 0 j =
              ∑ j ∈ Finset.univ.erase imin, y j :=
            Finset.sum_congr rfl (fun j hj =>
              Function.update_of_ne (Finset.ne_of_mem_erase hj) 0 y)
          omega
        change ∑ j : Fin d, Function.update y imin 0 j ≤ h - 1
        omega
      · simp
    have hphi_inj : Set.InjOn phi (Fh : Set (Fin d → ℕ)) := by
      intro y1 hy1 y2 hy2 heq
      have hy1' : y1 ∈ Fh := hy1
      have hy2' : y2 ∈ Fh := hy2
      have hp1 : phi y1 =
          ((Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1'),
           Function.update y1 ((Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1')) 0) :=
        dif_pos hy1'
      have hp2 : phi y2 =
          ((Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2'),
           Function.update y2 ((Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2')) 0) :=
        dif_pos hy2'
      rw [hp1, hp2] at heq
      let i := (Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1')
      have himin_eq : i = (Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2') :=
        congrArg Prod.fst heq
      have hupd_eq : Function.update y1 i 0 = Function.update y2 i 0 := by
        have hsnd := congrArg Prod.snd heq
        dsimp only at hsnd
        rwa [← himin_eq] at hsnd
      have hother : ∀ j : Fin d, j ≠ i → y1 j = y2 j := by
        intro j hji
        have := congrFun hupd_eq j
        rwa [Function.update_of_ne hji, Function.update_of_ne hji] at this
      have hsum1 : ∑ j : Fin d, y1 j = h := (Finset.mem_filter.mp hy1').2
      have hsum2 : ∑ j : Fin d, y2 j = h := (Finset.mem_filter.mp hy2').2
      have hyi_eq : y1 i = y2 i := by
        have ha := Finset.add_sum_erase Finset.univ y1 (Finset.mem_univ i)
        have hb := Finset.add_sum_erase Finset.univ y2 (Finset.mem_univ i)
        have hcongr : ∑ j ∈ Finset.univ.erase i, y1 j = ∑ j ∈ Finset.univ.erase i, y2 j :=
          Finset.sum_congr rfl (fun j hj => hother j (Finset.ne_of_mem_erase hj))
        omega
      funext j
      by_cases hji : j = i
      · subst hji; exact hyi_eq
      · exact hother j hji
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, hd⟩
    have hi0_lt_i1 : i0 < i1 := by show (0 : ℕ) < 1; omega
    have hi0_ne_i1 : i1 ≠ i0 := ne_of_gt hi0_lt_i1
    let pstar : Fin d × (Fin d → ℕ) := (i1, unitVec i0)
    have hpstar_mem : pstar ∈ SigA := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i1, ?_⟩, ?_⟩
      · rw [mem_simplex_iff]
        have hsum1 : ∑ j : Fin d, unitVec i0 j = 1 := by
          rw [Finset.sum_eq_single i0]
          · simp
          · intro j _ hj; simp [unitVec_ne hj]
          · intro ha; exact False.elim (ha (Finset.mem_univ i0))
        dsimp only [pstar]; omega
      · exact unitVec_ne hi0_ne_i1
    have hpstar_not : pstar ∉ Fh.image phi := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, heq⟩
      have hp : phi y =
          ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy),
           Function.update y ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)) 0) :=
        dif_pos hy
      rw [hp] at heq
      let Spos := Finset.univ.filter (fun j : Fin d => 0 < y j)
      let imin := Spos.min' (hpos_Fh y hy)
      have himin_eq : imin = i1 := congrArg Prod.fst heq
      have hupd_eq : Function.update y i1 0 = unitVec i0 := by
        have hsnd := congrArg Prod.snd heq
        dsimp only [pstar] at hsnd
        change Function.update y imin 0 = unitVec i0 at hsnd
        rwa [himin_eq] at hsnd
      have hy0 : y i0 = 1 := by
        have := congrFun hupd_eq i0
        rw [Function.update_of_ne hi0_ne_i1.symm, unitVec_self] at this
        exact this
      have hi0_Spos : i0 ∈ Spos :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by omega⟩
      have hmin_le : imin ≤ i0 := Finset.min'_le Spos i0 hi0_Spos
      rw [himin_eq] at hmin_le
      exact not_le_of_gt hi0_lt_i1 hmin_le
    have hssub : Fh.image phi ⊂ SigA :=
      Finset.ssubset_iff_of_subset hphi_maps |>.mpr ⟨pstar, hpstar_mem, hpstar_not⟩
    calc Fh.card = (Fh.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
      _ < SigA.card := Finset.card_lt_card hssub
  have hD_ge : S0.card + SigA.card ≤ (signedSimplexTest d h).card := by
    calc S0.card + SigA.card
        = D0.card + D1.card := by rw [hD0_card, hD1_card]
      _ = (D0 ∪ D1).card := (Finset.card_union_of_disjoint hdisj_D).symm
      _ ≤ (signedSimplexTest d h).card := Finset.card_le_card hD_sub
  omega

/-- **Lemma 2** (Simplex residue obstruction):
For `d ≥ 2` and `h ≥ 2`, the discrete simplex `P_h = simplex d h` cannot be a system of
distinct representatives for an additive group `G` of order `|P_h|` under an additive
map from `ℤ^d`. -/
theorem simplex_not_residue_sdr {d h : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h)
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Fintype.card G = (simplex d h).card)
    (φ : (Fin d → ℤ) →+ G) :
    ¬ Set.InjOn (fun x : Fin d → ℕ => φ (fun i => (x i : ℤ)))
        (simplex d h : Set (Fin d → ℕ)) := by
  intro hinj
  let D := signedSimplexTest d h
  have hlt : (Finset.univ : Finset G).card < D.card := by
    rw [Finset.card_univ, hG]
    exact card_simplex_lt_signedSimplexTest hd hh
  have hnot_injD : ¬ Set.InjOn φ (D : Set (Fin d → ℤ)) := by
    intro hinjD
    have hle : D.card ≤ (Finset.univ : Finset G).card := by
      rw [← Finset.card_image_of_injOn hinjD]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  unfold Set.InjOn at hnot_injD
  push Not at hnot_injD
  rcases hnot_injD with ⟨z1, hz1, z2, hz2, hphi_eq, hzne⟩
  have hz1' := (Finset.mem_filter.mp hz1).2
  have hz2' := (Finset.mem_filter.mp hz2).2
  let u1 : Fin d → ℕ := fun i => Int.toNat (z1 i - z2 i)
  let u2 : Fin d → ℕ := fun i => Int.toNat (z2 i - z1 i)
  have hu1_mem : u1 ∈ simplex d h := by
    rw [mem_simplex_iff]
    calc ∑ i : Fin d, Int.toNat (z1 i - z2 i)
        ≤ ∑ i : Fin d, (Int.toNat (z1 i) + Int.toNat (-z2 i)) :=
            Finset.sum_le_sum (fun i _ => toNat_sub_le_add (z1 i) (z2 i))
      _ = (∑ i : Fin d, Int.toNat (z1 i)) + ∑ i : Fin d, Int.toNat (-z2 i) :=
            Finset.sum_add_distrib
      _ ≤ (h - 1) + 1 := Nat.add_le_add hz1'.1 hz2'.2
      _ = h := by omega
  have hu2_mem : u2 ∈ simplex d h := by
    rw [mem_simplex_iff]
    calc ∑ i : Fin d, Int.toNat (z2 i - z1 i)
        ≤ ∑ i : Fin d, (Int.toNat (z2 i) + Int.toNat (-z1 i)) :=
            Finset.sum_le_sum (fun i _ => toNat_sub_le_add (z2 i) (z1 i))
      _ = (∑ i : Fin d, Int.toNat (z2 i)) + ∑ i : Fin d, Int.toNat (-z1 i) :=
            Finset.sum_add_distrib
      _ ≤ (h - 1) + 1 := Nat.add_le_add hz2'.1 hz1'.2
      _ = h := by omega
  have hdiff_eq : (fun i => (u1 i : ℤ)) - (fun i => (u2 i : ℤ)) = z1 - z2 := by
    funext i
    simp only [Pi.sub_apply, u1, u2]
    have hneg : -(z1 i - z2 i) = z2 i - z1 i := by ring
    rw [← hneg]
    exact int_eq_toNat_sub_toNat_neg (z1 i - z2 i)
  have hphi_u : φ (fun i => (u1 i : ℤ)) = φ (fun i => (u2 i : ℤ)) := by
    have hsub0 : φ ((fun i => (u1 i : ℤ)) - (fun i => (u2 i : ℤ))) = 0 := by
      rw [hdiff_eq, map_sub, hphi_eq, sub_self]
    rwa [map_sub, sub_eq_zero] at hsub0
  have hu_eq : u1 = u2 := hinj hu1_mem hu2_mem hphi_u
  apply hzne
  funext i
  have h0 : (u1 i : ℤ) - (u2 i : ℤ) = 0 := by rw [hu_eq, sub_self]
  have hi := congrFun hdiff_eq i
  simp only [Pi.sub_apply] at hi
  linarith

/-- For `d ≥ 2` and `m(S) > d + 1`, Zhai's Apéry downset `B` differs from every `P_h`. -/
theorem aperyDownset_ne_simplex (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (hd : 2 ≤ d) (hm_gt : d + 1 < multiplicity S hS)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (h : ℕ) :
    aperyDownset S hS g hg_closure hg_pos ≠ simplex d h := by
  intro heq
  set m := multiplicity S hS
  have hcard : (simplex d h).card = m := by
    rw [← heq, card_aperyDownset]
  rcases h with _ | _ | h'
  · rw [card_simplex_zero] at hcard; omega
  · rw [card_simplex_one] at hcard; omega
  · have hh2 : 2 ≤ h' + 2 := by omega
    have : NeZero m := ⟨by omega⟩
    let φ : (Fin d → ℤ) →+ ZMod m :=
      { toFun := fun z => ∑ i : Fin d, (g i : ZMod m) * (z i : ZMod m)
        map_zero' := by simp
        map_add' := fun z1 z2 => by
          simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib] }
    have hnot := simplex_not_residue_sdr hd hh2 (G := ZMod m)
      (by rw [ZMod.card, hcard]) φ
    apply hnot
    rw [← heq]
    intro x1 hx1 x2 hx2 hphi
    dsimp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hphi
    have hcast : ∀ x : Fin d → ℕ,
        (∑ i : Fin d, (g i : ZMod m) * ((x i : ℤ) : ZMod m)) =
          ((weightN g x : ℕ) : ZMod m) := by
      intro x
      unfold weightN
      push_cast
      rfl
    rw [hcast x1, hcast x2] at hphi
    have hmod : weightN g x1 % m = weightN g x2 % m := by
      have h1 := (ZMod.natCast_eq_natCast_iff (weightN g x1) (weightN g x2) m).mp hphi
      exact h1
    exact aperyDownset_residue_injOn S hS g hg_closure hg_pos hx1 hx2 hmod

/-- Finite-multiplicity deficit bound from Lemmas 1 and 2:
for `d = e(S) - 1 ≥ 2` and `m(S) > e(S)`, `η ≥ 1 / (2 * m(S))`. -/
theorem apery_eta_ge_one_div_two_mul_multiplicity (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) {d : ℕ} (hd : 2 ≤ d)
    (hm_gt : d + 1 < multiplicity S hS)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_min : ∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS))
    (hg_inj : Function.Injective g) :
    let hg_pos : ∀ i : Fin d, 0 < g i :=
      fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
    let m := multiplicity S hS
    let β := maxApery S hS
    let B := aperyDownset S hS g hg_closure hg_pos
    let H := unnormDefectR B (fun i => (g i : ℝ)) (β : ℝ)
    (1 : ℝ) / (2 * (m : ℝ)) ≤ H / ((m : ℝ) * (β : ℝ)) := by
  intro hg_pos m β B H
  have hc_pos : 0 < conductor S hS := by
    by_contra hc0
    have hc0' : conductor S hS = 0 := by omega
    have hm1 := (multiplicity_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hβ_eq : β = conductor S hS + m - 1 := maxApery_eq S hS hc_pos
  have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_ub : ∀ x ∈ B, weightR (fun i => (g i : ℝ)) x ≤ (β : ℝ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hw : weightR (fun i => (g i : ℝ)) (aperyLexVec S hS g hg_closure hg_pos r) =
        (weightN g (aperyLexVec S hS g hg_closure hg_pos r) : ℝ) := by
      unfold weightR weightN; push_cast; rfl
    rw [hw, weightN_aperyLexVec]
    exact_mod_cast apery_le_maxApery S hS (Finset.mem_range.mp hr)
  have hH_lb : (β : ℝ) / 2 ≤ H :=
    weighted_downset_defect_ge_half_max (by omega) B
      (aperyDownset_isDownset S hS g hg_closure hg_pos)
      (unitVec_mem_aperyDownset S hS g hg_closure hg_min hg_inj)
      (fun i => (g i : ℝ)) (fun i => Nat.cast_pos.mpr (hg_pos i))
      (β : ℝ) hB_ub (aperyDownset_ne_simplex S hS hd hm_gt g hg_closure hg_pos)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Helper extracting an injective enumeration `g : Fin d → ℕ` of `(minGens S hS).erase m(S)`
whenever `embeddingDim S hS = d + 1`. -/
theorem exists_nonMultiplicity_gen_enum (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (he : embeddingDim S hS = d + 1) :
    ∃ g : Fin d → ℕ,
      Function.Injective g ∧
      (∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS)) ∧
      AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S := by
  set m := multiplicity S hS
  have hm_mem : m ∈ minGens S hS := multiplicity_mem_minGens S hS
  have hcard : ((minGens S hS).erase m).card = d := by
    rw [Finset.card_erase_of_mem hm_mem]
    change embeddingDim S hS - 1 = d
    omega
  let eqv : Fin d ≃ {x // x ∈ (minGens S hS).erase m} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let g : Fin d → ℕ := fun i => (eqv i).1
  have hg_inj : Function.Injective g := fun i1 i2 h12 => eqv.injective (Subtype.ext h12)
  have hg_mem : ∀ i : Fin d, g i ∈ (minGens S hS).erase m := fun i => (eqv i).2
  have hset_eq : insert m (Set.range g) = (minGens S hS : Set ℕ) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact hm_mem
      · exact Finset.mem_of_mem_erase (hg_mem i)
    · intro hx
      by_cases hxm : x = m
      · exact Or.inl hxm
      · right
        have hxe : x ∈ (minGens S hS).erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
        refine ⟨eqv.symm ⟨x, hxe⟩, ?_⟩
        dsimp only [g]
        simp
  refine ⟨g, hg_inj, hg_mem, ?_⟩
  rw [hset_eq]
  exact closure_minGens S hS

/-- Finite fixed-multiplicity conductor corollary of Lemmas 1 and 2:
for `e(S) ≥ 3` and `c(S) + m(S) - 1 ≥ m(S) * (e(S) - 2) * (m(S) - 1)`, Wilf's inequality
`c(S) ≤ e(S) * n(S)` holds. -/
theorem wilf_of_conductor_ge_quadratic_threshold (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he3 : 3 ≤ embeddingDim S hS)
    (hcond : multiplicity S hS * (embeddingDim S hS - 2) * (multiplicity S hS - 1) ≤
      conductor S hS + multiplicity S hS - 1) :
    conductor S hS ≤ embeddingDim S hS * leftCount S hS := by
  set m := multiplicity S hS
  set e := embeddingDim S hS
  set c := conductor S hS
  set n := leftCount S hS
  have he_le_m : e ≤ m := embeddingDim_le_multiplicity S hS
  rcases eq_or_lt_of_le he_le_m with hme | hm_gt
  · exact wilf_of_multiplicity_eq_embeddingDim S hS hme.symm
  · let d := e - 1
    have hd : 2 ≤ d := by omega
    have he_eq : e = d + 1 := by omega
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc0' : c = 0 := by omega
      have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
      omega
    rcases exists_nonMultiplicity_gen_enum S hS he_eq with ⟨g, hg_inj, hg_min, hg_cl⟩
    have hg_pos : ∀ i : Fin d, 0 < g i :=
      fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
    have heta := apery_eta_ge_one_div_two_mul_multiplicity S hS hd (by omega)
      g hg_cl hg_min hg_inj
    have hid := (wilf_surplus_and_leftCount_identities S hS hc_pos he_eq g hg_cl hg_pos).1
    set β := maxApery S hS
    have hβ_eq : β = c + m - 1 := maxApery_eq S hS hc_pos
    have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hβ_eta : (β : ℝ) / (2 * (m : ℝ)) ≤
        (β : ℝ) * (unnormDefectR (aperyDownset S hS g hg_cl hg_pos)
          (fun i => (g i : ℝ)) (β : ℝ) / ((m : ℝ) * (β : ℝ))) := by
      have := mul_le_mul_of_nonneg_left heta (le_of_lt hβ_pos)
      linarith [show (β : ℝ) * ((1 : ℝ) / (2 * (m : ℝ))) = (β : ℝ) / (2 * (m : ℝ)) by ring]
    have hcondR : (m : ℝ) * ((e : ℝ) - 2) * ((m : ℝ) - 1) ≤ (β : ℝ) := by
      have hcast : ((m * (e - 2) * (m - 1) : ℕ) : ℝ) ≤ (β : ℝ) := by
        rw [hβ_eq]; exact_mod_cast hcond
      have he2 : 2 ≤ e := by omega
      have hm1 : 1 ≤ m := by omega
      push_cast [Nat.cast_sub he2, Nat.cast_sub hm1] at hcast
      exact hcast
    have hdiv : ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2 ≤ (β : ℝ) / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsurp_nn : (0 : ℝ) ≤ (e : ℝ) * (n : ℝ) - (c : ℝ) := by
      linarith [hid, hβ_eta, hdiv]
    have hcast_le : (c : ℝ) ≤ ((e * n : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast_le

/-
# Section 4: Explicit Rational Constants and the Uniform Relative Deficit Theorem (`η ≥ δ_d`)
-/

/-- `γ_d = 1 / (128 d (d + 1))`. -/
def wilfGamma (d : ℕ) : ℚ :=
  1 / (128 * (d : ℚ) * ((d : ℚ) + 1))

/-- `v_d = 1 / (4 (d + 1))`. -/
def wilfV (d : ℕ) : ℚ :=
  1 / (4 * ((d : ℚ) + 1))

/-- `r_d = v_d * γ_d / 32`. -/
def wilfR (d : ℕ) : ℚ :=
  wilfV d * wilfGamma d / 32

/-- `t_d = 1 - 1 / (16 d)`. -/
def wilfT (d : ℕ) : ℚ :=
  1 - 1 / (16 * (d : ℚ))

/-- `M_0(d) = (1 + 1 / r_d)^d`. -/
def wilfM0 (d : ℕ) : ℚ :=
  (1 + 1 / wilfR d) ^ d

/-- Explicit uniform relative deficit constant
`δ_d = min { 1/(2 M_0), v_d, 2 v_d r_d, (γ_d / d) (γ_d^2 / 2)^d }` for `d = e - 1 ≥ 2`. -/
def wilfDelta (d : ℕ) : ℚ :=
  min (1 / (2 * wilfM0 d))
    (min (wilfV d)
      (min (2 * wilfV d * wilfR d)
        (wilfGamma d / (d : ℚ) * (wilfGamma d ^ 2 / 2) ^ d)))

/-- Explicit rational Wilf density gap `b_e = δ_{e-1} / (2 e) > 0` (`e ≥ 3`). -/
def wilfGap (e : ℕ) : ℚ :=
  wilfDelta (e - 1) / (2 * (e : ℚ))

/-- Symbolic rational conductor cutoff `C_e = (1 + 2 e / δ_{e-1})^e - 1` (`e ≥ 3`). -/
def conductorCutoff (e : ℕ) : ℚ :=
  (1 + 2 * (e : ℚ) / wilfDelta (e - 1)) ^ e - 1

theorem wilfGamma_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wilfGamma d := by
  unfold wilfGamma
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem wilfV_pos (d : ℕ) : 0 < wilfV d := by
  unfold wilfV; positivity

theorem wilfR_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wilfR d := by
  unfold wilfR
  have := wilfGamma_pos hd
  have := wilfV_pos d
  positivity

theorem wilfM0_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wilfM0 d := by
  unfold wilfM0
  have := wilfR_pos hd
  positivity

theorem wilfDelta_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wilfDelta d := by
  unfold wilfDelta
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have h1 := wilfGamma_pos hd
  have h2 := wilfV_pos d
  have h3 := wilfR_pos hd
  have h4 := wilfM0_pos hd
  refine lt_min (by positivity) (lt_min h2 (lt_min (by positivity) (by positivity)))

theorem wilfGap_pos {e : ℕ} (he : 3 ≤ e) : 0 < wilfGap e := by
  unfold wilfGap
  have hd : 1 ≤ e - 1 := by omega
  have h1 := wilfDelta_pos hd
  have heQ : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem wilfDelta_le_inv_two_M0 (d : ℕ) : wilfDelta d ≤ 1 / (2 * wilfM0 d) :=
  min_le_left _ _

theorem wilfDelta_le_V (d : ℕ) : wilfDelta d ≤ wilfV d :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem wilfDelta_le_two_V_R (d : ℕ) : wilfDelta d ≤ 2 * wilfV d * wilfR d :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))

theorem wilfDelta_le_markov (d : ℕ) :
    wilfDelta d ≤ wilfGamma d / (d : ℚ) * (wilfGamma d ^ 2 / 2) ^ d :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

/-- Normalized fiber capacity `C_i(x) = 1 - ∑_{j ≠ i} λ_j x_j`. -/
def normCap {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) (x : Fin d → ℕ) : ℝ :=
  1 - weightR lam (Function.update x i 0)

/-- Normalized fiber-endpoint slack `S_i(x) = 1 - w_λ(update x i L_i(x)) = C_i(x) - λ_i L_i(x)`. -/
def normSlack {d : ℕ} (B : Finset (Fin d → ℕ)) (lam : Fin d → ℝ)
    (i : Fin d) (x : Fin d → ℕ) : ℝ :=
  1 - weightR lam (Function.update x i (fiberLen B i x))

theorem normSlack_eq_cap_sub {d : ℕ} (B : Finset (Fin d → ℕ)) (lam : Fin d → ℝ)
    (i : Fin d) (x : Fin d → ℕ) :
    normSlack B lam i x = normCap lam i x - lam i * (fiberLen B i x : ℝ) := by
  unfold normSlack normCap
  rw [weightR_update lam x i (fiberLen B i x), weightR_update lam x i 0]
  simp only [Nat.cast_zero, mul_zero]
  ring

theorem normSlack_nonneg {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {lam : Fin d → ℝ} (hB_ub : ∀ x ∈ B, weightR lam x ≤ 1)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    0 ≤ normSlack B lam i x := by
  unfold normSlack
  have hmem := update_fiberLen_mem hB i hx
  linarith [hB_ub _ hmem]

theorem normCap_le_one {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, 0 < lam j)
    (i : Fin d) (x : Fin d → ℕ) :
    normCap lam i x ≤ 1 := by
  unfold normCap
  have hnn : 0 ≤ weightR lam (Function.update x i 0) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (le_of_lt (hlam j)) (Nat.cast_nonneg _))
  linarith

/-- **Sub-lemma 4.1** (Uniform upper bound on mesh sizes):
If `d ≥ 2`, `|B| = m > M_0(d)`, and `η = H_1 / m < δ_d`, then every normalized weight
satisfies `λ_i < γ_d`. -/
theorem all_mesh_lt_gamma {d m : ℕ} (hd : 2 ≤ d)
    {B : Finset (Fin d → ℕ)} (hB : IsDownset B) (hcard : B.card = m)
    {lam : Fin d → ℝ} (hlam : ∀ i : Fin d, 0 < lam i)
    (hB_ub : ∀ x ∈ B, weightR lam x ≤ 1)
    (hm_gt : (wilfM0 d : ℝ) < (m : ℝ))
    (heta_lt : unnormDefectR B lam 1 / (m : ℝ) < (wilfDelta d : ℝ)) :
    ∀ i : Fin d, lam i < (wilfGamma d : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hM0_pos : (0 : ℝ) < (wilfM0 d : ℝ) := by exact_mod_cast wilfM0_pos hd1
  have hmR_pos : (0 : ℝ) < (m : ℝ) := lt_trans hM0_pos hm_gt
  have hm_pos : 0 < m := Nat.cast_pos.mp hmR_pos
  set γ : ℝ := (wilfGamma d : ℝ)
  set v : ℝ := (wilfV d : ℝ)
  set r : ℝ := (wilfR d : ℝ)
  have hγ_pos : 0 < γ := Rat.cast_pos.mpr (wilfGamma_pos hd1)
  have hv_pos : 0 < v := Rat.cast_pos.mpr (wilfV_pos d)
  have hr_pos : 0 < r := Rat.cast_pos.mpr (wilfR_pos hd1)
  have hv_eq : v = 1 / (4 * ((d : ℝ) + 1)) := by
    dsimp only [v, wilfV]; push_cast; rfl
  have hγ_eq : γ = 1 / (128 * (d : ℝ) * ((d : ℝ) + 1)) := by
    dsimp only [γ, wilfGamma]; push_cast; rfl
  have hr_eq : r = v * γ / 32 := by
    dsimp only [r, v, γ, wilfR]; push_cast; rfl
  -- Step 4.1a: Existence of some j with lam j ≤ r
  have hex_small : ∃ j : Fin d, lam j ≤ r := by
    by_contra hall_gt
    push Not at hall_gt
    let K : Fin d → ℕ := fun l => Nat.floor (1 / lam l)
    have hB_box : B ⊆ Fintype.piFinset (fun l => Finset.range (K l + 1)) := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro l
      rw [Finset.mem_range]
      have hsingle : lam l * (x l : ℝ) ≤ weightR lam x :=
        Finset.single_le_sum (f := fun t => lam t * (x t : ℝ))
          (fun t _ => mul_nonneg (le_of_lt (hlam t)) (Nat.cast_nonneg _))
          (Finset.mem_univ l)
      have hle1 : lam l * (x l : ℝ) ≤ 1 := le_trans hsingle (hB_ub x hx)
      have hdiv : (x l : ℝ) ≤ 1 / lam l := (le_div_iff₀ (hlam l)).mpr (by linarith only [hle1])
      have hfl : x l ≤ K l := Nat.le_floor hdiv
      omega
    have hcard_box : (m : ℝ) ≤ ∏ l : Fin d, ((K l : ℝ) + 1) := by
      have hnat : m ≤ ∏ l : Fin d, (K l + 1) := by
        rw [← hcard]
        calc B.card
            ≤ (Fintype.piFinset (fun l => Finset.range (K l + 1))).card :=
                Finset.card_le_card hB_box
          _ = ∏ l : Fin d, (Finset.range (K l + 1)).card := Fintype.card_piFinset _
          _ = ∏ l : Fin d, (K l + 1) := by simp
      exact_mod_cast hnat
    have hprod_bound : ∀ S : Finset (Fin d),
        ∏ l ∈ S, ((K l : ℝ) + 1) ≤ (1 + 1 / r) ^ S.card := by
      intro S
      refine Finset.induction_on S (by simp) (fun {l0 s} hl0 ih => ?_)
      rw [Finset.prod_insert hl0, Finset.card_insert_of_notMem hl0, pow_succ']
      have h1 : (K l0 : ℝ) ≤ 1 / lam l0 :=
        Nat.floor_le (div_nonneg zero_le_one (le_of_lt (hlam l0)))
      have h2 : 1 / lam l0 ≤ 1 / r :=
        one_div_le_one_div_of_le hr_pos (le_of_lt (hall_gt l0))
      have hterm : (K l0 : ℝ) + 1 ≤ 1 + 1 / r := by linarith only [h1, h2]
      exact mul_le_mul hterm ih (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    have hprod_le : ∏ l : Fin d, ((K l : ℝ) + 1) ≤ (wilfM0 d : ℝ) := by
      have hM0_eq : (wilfM0 d : ℝ) = (1 + 1 / r) ^ d := by
        dsimp only [wilfM0, r]; push_cast; rfl
      rw [hM0_eq]
      simpa using hprod_bound Finset.univ
    linarith only [hm_gt, hcard_box, hprod_le]
  rcases hex_small with ⟨j, hj_le_r⟩
  -- Step 4.1b: Contradiction if any coordinate i has lam i ≥ γ
  intro i
  by_contra hi_ge_γ
  push Not at hi_ge_γ
  set a := lam j
  set b := lam i
  have ha_pos : 0 < a := hlam j
  have hb_pos : 0 < b := hlam i
  have hr_lt_γ : r < γ := by
    have hv_lt1 : v < 1 := by rw [hv_eq]; rw [div_lt_one (by positivity)]; linarith
    rw [hr_eq]; nlinarith only [hv_lt1, hγ_pos, hv_pos]
  have hij : i ≠ j := by
    intro heq; subst heq
    change γ ≤ a at hi_ge_γ
    linarith only [hj_le_r, hi_ge_γ, hr_lt_γ]
  -- Lower bound on ∑_{x ∈ B} a * L_j(x) ≥ 6 * v * m
  have hH_lt_mdelta : unnormDefectR B lam 1 < (m : ℝ) * (wilfDelta d : ℝ) := by
    have := (div_lt_iff₀ hmR_pos).mp heta_lt
    linarith only [this]
  have hdelta_le_v : (wilfDelta d : ℝ) ≤ v := Rat.cast_le.mpr (wilfDelta_le_V d)
  have hdelta_le_2vr : (wilfDelta d : ℝ) ≤ 2 * v * r := by
    have hq := Rat.cast_le (K := ℝ).mpr (wilfDelta_le_two_V_R d)
    push_cast at hq
    exact hq
  have hSj_le_H : ∑ x ∈ B, normSlack B lam j x ≤ unnormDefectR B lam 1 := by
    unfold unnormDefectR normSlack
    exact Finset.single_le_sum
      (f := fun l => ∑ x ∈ B, (1 - weightR lam (Function.update x l (fiberLen B l x))))
      (fun l _ => Finset.sum_nonneg (fun x hx => normSlack_nonneg hB hB_ub l hx))
      (Finset.mem_univ j)
  have hH_nonneg : 0 ≤ unnormDefectR B lam 1 :=
    le_trans (Finset.sum_nonneg (fun x hx => normSlack_nonneg hB hB_ub j hx)) hSj_le_H
  have hsum_aL : 6 * v * (m : ℝ) ≤ ∑ x ∈ B, a * (fiberLen B j x : ℝ) := by
    have hSj_eq := sum_fiber_slack_eq hB lam 1 j
    have hH_eq := unnormDefectR_eq hB lam 1
    rw [hcard, mul_one] at hSj_eq hH_eq
    change ∑ x ∈ B, normSlack B lam j x =
      (m : ℝ) - (∑ x ∈ B, weightR lam x) - a * (∑ x ∈ B, (x j : ℝ)) at hSj_eq
    have hSj_lt_mv : ∑ x ∈ B, normSlack B lam j x < (m : ℝ) * v := by
      calc ∑ x ∈ B, normSlack B lam j x
          ≤ unnormDefectR B lam 1 := hSj_le_H
        _ < (m : ℝ) * (wilfDelta d : ℝ) := hH_lt_mdelta
        _ ≤ (m : ℝ) * v := mul_le_mul_of_nonneg_left hdelta_le_v (le_of_lt hmR_pos)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have h4v : 4 * ((d : ℝ) + 1) * v = 1 := by
      rw [hv_eq]; field_simp
    have hax_lb : 3 * v * (m : ℝ) ≤ a * ∑ x ∈ B, (x j : ℝ) := by
      have hmul : ((d : ℝ) + 1) * (3 * v * (m : ℝ)) ≤
          ((d : ℝ) + 1) * (a * ∑ x ∈ B, (x j : ℝ)) := by
        nlinarith [hSj_eq, hH_eq, hH_nonneg, hSj_lt_mv, h4v]
      nlinarith
    have hfib : (∑ x ∈ B, (fiberLen B j x : ℝ)) = 2 * ∑ x ∈ B, (x j : ℝ) := by
      exact_mod_cast (two_mul_sum_coord_eq_sum_fiberLen hB j).symm
    rw [← Finset.mul_sum, hfib]
    nlinarith
  -- Wide subset B_wide = {x ∈ B : 2 v ≤ a * L_j(x)} has |B_wide| ≥ 4 v m
  let Bwide := B.filter (fun x => 2 * v ≤ a * (fiberLen B j x : ℝ))
  have haL_le1 : ∀ x ∈ B, a * (fiberLen B j x : ℝ) ≤ 1 := by
    intro x hx
    have hmem := update_fiberLen_mem hB j hx
    have hsingle : a * (fiberLen B j x : ℝ) ≤
        weightR lam (Function.update x j (fiberLen B j x)) := by
      have := Finset.single_le_sum
        (f := fun l => lam l * ((Function.update x j (fiberLen B j x) l : ℕ) : ℝ))
        (fun l _ => mul_nonneg (le_of_lt (hlam l)) (Nat.cast_nonneg _))
        (Finset.mem_univ j)
      simpa [weightR, a] using this
    exact le_trans hsingle (hB_ub _ hmem)
  have hBwide_card : 4 * v * (m : ℝ) ≤ (Bwide.card : ℝ) := by
    let Brest := B.filter (fun x => ¬ (2 * v ≤ a * (fiberLen B j x : ℝ)))
    have hsplit : ∑ x ∈ B, a * (fiberLen B j x : ℝ) =
        (∑ x ∈ Bwide, a * (fiberLen B j x : ℝ)) +
          ∑ x ∈ Brest, a * (fiberLen B j x : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not B (fun x => 2 * v ≤ a * (fiberLen B j x : ℝ))
        (fun x => a * (fiberLen B j x : ℝ))).symm
    have h1 : ∑ x ∈ Bwide, a * (fiberLen B j x : ℝ) ≤ (Bwide.card : ℝ) := by
      calc ∑ x ∈ Bwide, a * (fiberLen B j x : ℝ)
          ≤ ∑ _x ∈ Bwide, (1 : ℝ) :=
              Finset.sum_le_sum (fun x hx => haL_le1 x (Finset.mem_of_mem_filter x hx))
        _ = (Bwide.card : ℝ) := by simp
    have h2 : ∑ x ∈ Brest, a * (fiberLen B j x : ℝ) ≤ (m : ℝ) * (2 * v) := by
      have hcard_rest : (Brest.card : ℝ) ≤ (m : ℝ) := by
        rw [← hcard]; exact_mod_cast Finset.card_filter_le B _
      calc ∑ x ∈ Brest, a * (fiberLen B j x : ℝ)
          ≤ ∑ _x ∈ Brest, (2 * v) := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have := (Finset.mem_filter.mp hx).2
              linarith
        _ = (Brest.card : ℝ) * (2 * v) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (2 * v) := by nlinarith
    linarith
  -- Partition Bwide into j-fibers over Bases = Bwide.image (fun x => update x j 0)
  let Bases := Bwide.image (fun x => Function.update x j 0)
  let Fib : (Fin d → ℕ) → Finset (Fin d → ℕ) :=
    fun x0 => (Finset.range (fiberLen B j x0 + 1)).image (Function.update x0 j)
  have hBases_B : ∀ x0 ∈ Bases, x0 ∈ B ∧ x0 j = 0 ∧ 2 * v ≤ a * (fiberLen B j x0 : ℝ) := by
    intro x0 hx0
    rcases Finset.mem_image.mp hx0 with ⟨x, hx, rfl⟩
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
    have hwide : 2 * v ≤ a * (fiberLen B j x : ℝ) := (Finset.mem_filter.mp hx).2
    refine ⟨?_, Function.update_self j 0 x, by rwa [fiberLen_update]⟩
    exact (update_mem_iff_le_fiberLen hB j hxB 0).mpr (Nat.zero_le _)
  have hBwide_eq : Bwide = Bases.biUnion Fib := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hwide⟩
      let x0 := Function.update x j 0
      have hx0_Bases : x0 ∈ Bases := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨x0, hx0_Bases, ?_⟩
      refine Finset.mem_image.mpr ⟨x j, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hle := coord_le_fiberLen hB j hxB
        dsimp only [x0]; rw [fiberLen_update]; omega
      · dsimp only [x0]; rw [Function.update_idem, Function.update_eq_self]
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨x0, hx0, hxf⟩
      rcases hBases_B x0 hx0 with ⟨hx0B, _, hwide0⟩
      rcases Finset.mem_image.mp hxf with ⟨k, hk, rfl⟩
      have hkle : k ≤ fiberLen B j x0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨(update_mem_iff_le_fiberLen hB j hx0B k).mpr hkle, ?_⟩
      rwa [fiberLen_update]
  have hFib_disj : Set.PairwiseDisjoint (Bases : Set (Fin d → ℕ)) Fib := by
    intro x1 _ x2 _ hne
    change Disjoint (Fib x1) (Fib x2)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨k1, _, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨k2, _, heq⟩
    have hx10 : x1 j = 0 := (hBases_B x1 ‹_›).2.1
    have hx20 : x2 j = 0 := (hBases_B x2 ‹_›).2.1
    have hrecover : Function.update (Function.update x1 j k1) j 0 =
        Function.update (Function.update x2 j k2) j 0 := by rw [← heq]
    simp only [Function.update_idem] at hrecover
    have h1 : Function.update x1 j 0 = x1 := by rw [← hx10, Function.update_eq_self]
    have h2 : Function.update x2 j 0 = x2 := by rw [← hx20, Function.update_eq_self]
    rw [h1, h2] at hrecover
    exact hne hrecover
  have hFib_card : ∀ x0 : Fin d → ℕ, (Fib x0).card = fiberLen B j x0 + 1 := by
    intro x0
    have hinj : Set.InjOn (Function.update x0 j) (Finset.range (fiberLen B j x0 + 1)) := by
      intro k1 _ k2 _ heq
      have := congrFun heq j
      simpa using this
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  -- Per-fiber bound: (Fib x0).card * r ≤ 2 * ∑_{y ∈ Fib x0} S_i(y)
  let Qmax : ℕ := 128 * d * (d + 1)
  have hQmax_γ : (Qmax : ℝ) * γ = 1 := by
    dsimp only [Qmax]; rw [hγ_eq]; push_cast
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hFib_slack : ∀ x0 ∈ Bases,
      ((Fib x0).card : ℝ) * r ≤ 2 * ∑ y ∈ Fib x0, normSlack B lam i y := by
    intro x0 hx0
    rcases hBases_B x0 hx0 with ⟨hx0B, hx0j, hwide0⟩
    let L := fiberLen B j x0
    have hinj : Set.InjOn (Function.update x0 j) (Finset.range (L + 1)) := by
      intro k1 _ k2 _ heq
      have := congrFun heq j; simpa using this
    let xk : ℕ → (Fin d → ℕ) := Function.update x0 j
    have hxk_B : ∀ k ∈ Finset.range (L + 1), xk k ∈ B := by
      intro k hk
      exact (update_mem_iff_le_fiberLen hB j hx0B k).mpr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    let C0 : ℝ := normCap lam i x0
    have hCap_xk : ∀ k : ℕ, normCap lam i (xk k) = C0 - a * (k : ℝ) := by
      intro k
      dsimp only [C0, normCap, xk]
      have hcomm : Function.update (Function.update x0 j k) i 0 =
          Function.update (Function.update x0 i 0) j k :=
        Function.update_comm hij.symm k 0 x0
      rw [hcomm, weightR_update]
      have hx0i_j : Function.update x0 i 0 j = 0 := by
        rw [Function.update_of_ne hij.symm, hx0j]
      rw [hx0i_j]
      simp only [Nat.cast_zero, mul_zero]
      dsimp only [a]; ring
    have hLi_le_Qmax : ∀ k ∈ Finset.range (L + 1), fiberLen B i (xk k) ≤ Qmax := by
      intro k hk
      have hmem := update_fiberLen_mem hB i (hxk_B k hk)
      have hsingle : b * (fiberLen B i (xk k) : ℝ) ≤
          weightR lam (Function.update (xk k) i (fiberLen B i (xk k))) := by
        have := Finset.single_le_sum
          (f := fun l => lam l * ((Function.update (xk k) i (fiberLen B i (xk k)) l : ℕ) : ℝ))
          (fun l _ => mul_nonneg (le_of_lt (hlam l)) (Nat.cast_nonneg _))
          (Finset.mem_univ i)
        simpa [weightR, b] using this
      have hbL : b * (fiberLen B i (xk k) : ℝ) ≤ 1 := le_trans hsingle (hB_ub _ hmem)
      have hγL : γ * (fiberLen B i (xk k) : ℝ) ≤ (Qmax : ℝ) * γ := by
        rw [hQmax_γ]
        calc γ * (fiberLen B i (xk k) : ℝ)
            ≤ b * (fiberLen B i (xk k) : ℝ) :=
              mul_le_mul_of_nonneg_right hi_ge_γ (Nat.cast_nonneg _)
          _ ≤ 1 := hbL
      have hleR : (fiberLen B i (xk k) : ℝ) ≤ (Qmax : ℝ) := by
        nlinarith only [hγL, hγ_pos]
      exact_mod_cast hleR
    let Bad := (Finset.range (L + 1)).filter (fun k => normSlack B lam i (xk k) < r)
    let BadQ : ℕ → Finset ℕ := fun q => Bad.filter (fun k => fiberLen B i (xk k) = q)
    have hBad_sub : Bad ⊆ (Finset.range (Qmax + 1)).biUnion BadQ := by
      intro k hk
      have hk_range : k ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hk).1
      have hqle : fiberLen B i (xk k) < Qmax + 1 :=
        Nat.lt_succ_of_le (hLi_le_Qmax k hk_range)
      exact Finset.mem_biUnion.mpr ⟨fiberLen B i (xk k), Finset.mem_range.mpr hqle,
        Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    have hBadQ_card : ∀ q : ℕ, (BadQ q).card ≤ Nat.floor (r / a) + 1 := by
      intro q
      by_cases hne : (BadQ q).Nonempty
      · let kmin := (BadQ q).min' hne
        have hkmin_mem : kmin ∈ BadQ q := Finset.min'_mem (BadQ q) hne
        have hkmin_Bad : kmin ∈ Bad := (Finset.mem_filter.mp hkmin_mem).1
        have hkmin_q : fiberLen B i (xk kmin) = q := (Finset.mem_filter.mp hkmin_mem).2
        have hkmin_slk_lt : normSlack B lam i (xk kmin) < r := (Finset.mem_filter.mp hkmin_Bad).2
        rw [normSlack_eq_cap_sub, hCap_xk, hkmin_q] at hkmin_slk_lt
        have hsub_img : BadQ q ⊆ (Finset.range (Nat.floor (r / a) + 1)).image (fun t => kmin + t) := by
          intro k hk
          have hmin_le : kmin ≤ k := Finset.min'_le (BadQ q) k hk
          have hk_Bad : k ∈ Bad := (Finset.mem_filter.mp hk).1
          have hk_range : k ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hk_Bad).1
          have hk_q : fiberLen B i (xk k) = q := (Finset.mem_filter.mp hk).2
          have hk_slk_nn : 0 ≤ normSlack B lam i (xk k) :=
            normSlack_nonneg hB hB_ub i (hxk_B k hk_range)
          rw [normSlack_eq_cap_sub, hCap_xk, hk_q] at hk_slk_nn
          have hdiff_a : a * ((k - kmin : ℕ) : ℝ) < r := by
            rw [Nat.cast_sub hmin_le]
            linarith only [hkmin_slk_lt, hk_slk_nn]
          have hdiff_div : ((k - kmin : ℕ) : ℝ) ≤ r / a :=
            le_of_lt ((lt_div_iff₀ ha_pos).mpr (by linarith only [hdiff_a]))
          have hfl : k - kmin ≤ Nat.floor (r / a) := Nat.le_floor hdiff_div
          exact Finset.mem_image.mpr ⟨k - kmin, Finset.mem_range.mpr (by omega), by omega⟩
        calc (BadQ q).card
            ≤ ((Finset.range (Nat.floor (r / a) + 1)).image (fun t => kmin + t)).card :=
                Finset.card_le_card hsub_img
          _ ≤ (Finset.range (Nat.floor (r / a) + 1)).card := Finset.card_image_le
          _ = Nat.floor (r / a) + 1 := Finset.card_range _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hBad_card_R : 2 * (Bad.card : ℝ) ≤ (L : ℝ) + 1 := by
      have hnat : Bad.card ≤ (Qmax + 1) * (Nat.floor (r / a) + 1) := by
        calc Bad.card
            ≤ ((Finset.range (Qmax + 1)).biUnion BadQ).card := Finset.card_le_card hBad_sub
          _ ≤ ∑ q ∈ Finset.range (Qmax + 1), (BadQ q).card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ Finset.range (Qmax + 1), (Nat.floor (r / a) + 1) :=
                Finset.sum_le_sum (fun q _ => hBadQ_card q)
          _ = (Qmax + 1) * (Nat.floor (r / a) + 1) := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hcast : (Bad.card : ℝ) ≤ ((Qmax : ℝ) + 1) * ((Nat.floor (r / a) : ℝ) + 1) := by
        exact_mod_cast hnat
      have hQ1 : (Qmax : ℝ) + 1 ≤ 2 / γ := by
        have hQpos : 1 ≤ Qmax := by dsimp only [Qmax]; nlinarith only [hd]
        have hQposR : (1 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast hQpos
        have hQeq : (Qmax : ℝ) = 1 / γ := (eq_div_iff (ne_of_gt hγ_pos)).mpr hQmax_γ
        have h2γ : 2 / γ = 1 / γ + 1 / γ := by ring
        linarith only [hQposR, hQeq, h2γ]
      have hfl_ra : (Nat.floor (r / a) : ℝ) + 1 ≤ 2 * r / a := by
        have h1 : (Nat.floor (r / a) : ℝ) ≤ r / a :=
          Nat.floor_le (div_nonneg (le_of_lt hr_pos) (le_of_lt ha_pos))
        have h2 : 1 ≤ r / a := (one_le_div ha_pos).mpr hj_le_r
        have h2ra : 2 * r / a = r / a + r / a := by ring
        linarith only [h1, h2, h2ra]
      have hprod : ((Qmax : ℝ) + 1) * ((Nat.floor (r / a) : ℝ) + 1) ≤ (2 / γ) * (2 * r / a) :=
        mul_le_mul hQ1 hfl_ra (by positivity) (by positivity)
      have hsimp : (2 / γ) * (2 * r / a) = v / (8 * a) := by
        rw [hr_eq]
        field_simp [ne_of_gt hγ_pos, ne_of_gt ha_pos]
        ring
      have hva_le : 2 * (v / (8 * a)) ≤ (L : ℝ) + 1 := by
        have h1 : 2 * v / a ≤ (L : ℝ) := (div_le_iff₀ ha_pos).mpr (by linarith only [hwide0])
        have h2 : 2 * (v / (8 * a)) = (2 * v / a) / 8 := by ring
        have h3 : 0 ≤ 2 * v / a := by positivity
        linarith only [h1, h2, h3]
      linarith only [hcast, hprod, hsimp, hva_le]
    let Good := (Finset.range (L + 1)).filter (fun k => ¬ (normSlack B lam i (xk k) < r))
    have hGood_Bad : Bad.card + Good.card = L + 1 := by
      have := Finset.card_filter_add_card_filter_not
        (s := Finset.range (L + 1)) (p := fun k => normSlack B lam i (xk k) < r)
      rwa [Finset.card_range] at this
    have hGood_R : (L : ℝ) + 1 ≤ 2 * (Good.card : ℝ) := by
      have hcast : (Bad.card : ℝ) + (Good.card : ℝ) = (L : ℝ) + 1 := by
        exact_mod_cast hGood_Bad
      linarith only [hBad_card_R, hcast]
    rw [hFib_card x0]
    change ((L + 1 : ℕ) : ℝ) * r ≤ 2 * ∑ y ∈ (Finset.range (L + 1)).image xk, normSlack B lam i y
    rw [Finset.sum_image hinj]
    have hGood_sub : Good ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
    have hsum_good : (Good.card : ℝ) * r ≤ ∑ k ∈ Finset.range (L + 1), normSlack B lam i (xk k) := by
      calc (Good.card : ℝ) * r
          = ∑ _k ∈ Good, r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Good, normSlack B lam i (xk k) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              have := (Finset.mem_filter.mp hk).2
              linarith
        _ ≤ ∑ k ∈ Finset.range (L + 1), normSlack B lam i (xk k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hGood_sub
                (fun k hk _ => normSlack_nonneg hB hB_ub i (hxk_B k hk))
    have hcastL : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
    rw [hcastL]
    nlinarith only [hGood_R, hsum_good, hr_pos]
  -- Sum over all fibers in Bases to contradict H_1 / m < δ_d ≤ 2 v r
  have hBwide_sub : Bwide ⊆ B := Finset.filter_subset _ _
  have hSi_total : 2 * v * r * (m : ℝ) ≤ ∑ y ∈ B, normSlack B lam i y := by
    have h1 : (Bwide.card : ℝ) * r ≤ 2 * ∑ y ∈ Bwide, normSlack B lam i y := by
      rw [hBwide_eq, Finset.card_biUnion hFib_disj, Finset.sum_biUnion hFib_disj]
      push_cast
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum hFib_slack
    have h2 : ∑ y ∈ Bwide, normSlack B lam i y ≤ ∑ y ∈ B, normSlack B lam i y :=
      Finset.sum_le_sum_of_subset_of_nonneg hBwide_sub
        (fun y hy _ => normSlack_nonneg hB hB_ub i hy)
    nlinarith only [h1, h2, hBwide_card, hr_pos]
  have hSi_le_H : ∑ y ∈ B, normSlack B lam i y ≤ unnormDefectR B lam 1 := by
    unfold unnormDefectR normSlack
    exact Finset.single_le_sum
      (f := fun l => ∑ y ∈ B, (1 - weightR lam (Function.update y l (fiberLen B l y))))
      (fun l _ => Finset.sum_nonneg (fun y hy => normSlack_nonneg hB hB_ub l hy))
      (Finset.mem_univ i)
  have hm_2vr : (m : ℝ) * (wilfDelta d : ℝ) ≤ (m : ℝ) * (2 * v * r) :=
    mul_le_mul_of_nonneg_left hdelta_le_2vr (le_of_lt hmR_pos)
  nlinarith only [hSi_total, hSi_le_H, hH_lt_mdelta, hm_2vr]

/-
## Sub-lemma 4.2: Discrete `Fin (Q * M)` Two-Sweep Refresh (`t Δ ∩ ∏ λ_i ℕ ⊆ λ B`)
-/

theorem fiberLen_succ_dvd_factorial {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    (fiberLen B i x + 1) ∣ Nat.factorial B.card := by
  have hsub : (Finset.range (fiberLen B i x + 1)).image (Function.update x i) ⊆ B := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact (update_mem_iff_le_fiberLen hB i hx k).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hinj : Set.InjOn (Function.update x i) (Finset.range (fiberLen B i x + 1)) := by
    intro k1 _ k2 _ heq
    have := congrFun heq i; simpa using this
  have hle : fiberLen B i x + 1 ≤ B.card := by
    calc fiberLen B i x + 1
        = (Finset.range (fiberLen B i x + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (fiberLen B i x + 1)).image (Function.update x i)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ B.card := Finset.card_le_card hsub
  exact Nat.dvd_factorial (Nat.succ_pos _) hle

/-- Single discrete Gibbs/fiber refresh of coordinate `i` driven by uniform clock `u ∈ [0, Nu)`. -/
def refreshStep {d : ℕ} (B : Finset (Fin d → ℕ)) (Nu : ℕ) (i : Fin d)
    (x : Fin d → ℕ) (u : ℕ) : Fin d → ℕ :=
  Function.update x i (u / (Nu / (fiberLen B i x + 1)))

theorem refreshStep_mem {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) {i : Fin d} (hdvd : ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu)
    {x : Fin d → ℕ} (hx : x ∈ B) {u : ℕ} (hu : u < Nu) :
    refreshStep B Nu i x u ∈ B := by
  unfold refreshStep
  rw [update_mem_iff_le_fiberLen hB i hx]
  set L1 := fiberLen B i x + 1
  set D := Nu / L1
  have hDL1 : D * L1 = Nu := Nat.div_mul_cancel (hdvd x hx)
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := Nat.eq_zero_of_not_pos h0
    rw [hD0, zero_mul] at hDL1
    omega
  have hq_lt : u / D < L1 := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm, hDL1]; exact hu)
  omega

/-- Exact discrete measure preservation of `refreshStep` via the self-inverse fiber-clock swap
`Φ(x, u) = (update x i (u / D), x_i * D + u % D)`. -/
theorem refreshStep_sum_eq {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (i : Fin d)
    (hdvd : ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu)
    (f : (Fin d → ℕ) → ℝ) :
    ∑ x ∈ B, ∑ u ∈ Finset.range Nu, f (refreshStep B Nu i x u) =
      (Nu : ℝ) * ∑ y ∈ B, f y := by
  let Dom := B ×ˢ Finset.range Nu
  let Phi : ((Fin d → ℕ) × ℕ) → ((Fin d → ℕ) × ℕ) := fun p =>
    let D := Nu / (fiberLen B i p.1 + 1)
    (Function.update p.1 i (p.2 / D), p.1 i * D + p.2 % D)
  have hD_prop : ∀ x ∈ B, (Nu / (fiberLen B i x + 1)) * (fiberLen B i x + 1) = Nu ∧
      0 < Nu / (fiberLen B i x + 1) := by
    intro x hx
    have hmul := Nat.div_mul_cancel (hdvd x hx)
    refine ⟨hmul, ?_⟩
    by_contra h0
    have h0' : Nu / (fiberLen B i x + 1) = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hmul; omega
  have hPhi_mem : ∀ p ∈ Dom, Phi p ∈ Dom := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hu⟩
    have hult : p.2 < Nu := Finset.mem_range.mp hu
    rcases hD_prop p.1 hx with ⟨hmul, hDpos⟩
    set D := Nu / (fiberLen B i p.1 + 1)
    refine Finset.mem_product.mpr ⟨refreshStep_mem hB hNu_pos hdvd hx hult, Finset.mem_range.mpr ?_⟩
    dsimp only [Phi]
    change p.1 i * D + p.2 % D < Nu
    have hxi_le : p.1 i ≤ fiberLen B i p.1 := coord_le_fiberLen hB i hx
    have hrem : p.2 % D < D := Nat.mod_lt p.2 hDpos
    have h1 : p.1 i * D + p.2 % D < (p.1 i + 1) * D := by
      have : (p.1 i + 1) * D = p.1 i * D + D := by ring
      omega
    have h2 : (p.1 i + 1) * D ≤ (fiberLen B i p.1 + 1) * D :=
      Nat.mul_le_mul_right D (Nat.add_le_add_right hxi_le 1)
    have h3 : (fiberLen B i p.1 + 1) * D = Nu := by rw [mul_comm]; exact hmul
    omega
  have hPhi_inv : ∀ p ∈ Dom, Phi (Phi p) = p := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, _⟩
    rcases hD_prop p.1 hx with ⟨_, hDpos⟩
    set D := Nu / (fiberLen B i p.1 + 1)
    have hD_upd : Nu / (fiberLen B i (Function.update p.1 i (p.2 / D)) + 1) = D := by
      rw [fiberLen_update]
    have hrem : p.2 % D < D := Nat.mod_lt p.2 hDpos
    have hdiv_eq : (p.1 i * D + p.2 % D) / D = p.1 i := by
      rw [mul_comm (p.1 i) D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hrem, add_zero]
    have hmod_eq : (p.1 i * D + p.2 % D) % D = p.2 % D := by
      rw [add_comm, mul_comm (p.1 i) D, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
    dsimp only [Phi]
    rw [hD_upd, hdiv_eq, hmod_eq]
    ext1
    · rw [Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self]
      change (p.2 / D) * D + p.2 % D = p.2
      rw [mul_comm]
      exact Nat.div_add_mod p.2 D
  have hsum_prod : ∑ p ∈ Dom, f (refreshStep B Nu i p.1 p.2) = ∑ q ∈ Dom, f q.1 := by
    refine Finset.sum_bij (fun p _ => Phi p) hPhi_mem ?_ ?_ ?_
    · intro p1 hp1 p2 hp2 heq
      rw [← hPhi_inv p1 hp1, heq, hPhi_inv p2 hp2]
    · intro q hq
      exact ⟨Phi q, hPhi_mem q hq, hPhi_inv q hq⟩
    · intro p _
      rfl
  rw [← Finset.sum_product']
  change ∑ p ∈ Dom, f (refreshStep B Nu i p.1 p.2) = (Nu : ℝ) * ∑ y ∈ B, f y
  rw [hsum_prod]
  dsimp only [Dom]
  rw [Finset.sum_product]
  calc ∑ y ∈ B, ∑ _u ∈ Finset.range Nu, f y
      = ∑ y ∈ B, (Nu : ℝ) * f y := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (Nu : ℝ) * ∑ y ∈ B, f y := (Finset.mul_sum _ _ _).symm

theorem refreshStep_rounding {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, 0 < lam j)
    (hB_ub : ∀ x ∈ B, weightR lam x ≤ 1)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (i : Fin d)
    (hdvd : ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu)
    {x : Fin d → ℕ} (hx : x ∈ B) {u : ℕ} (hu : u < Nu) :
    let U : ℝ := (u : ℝ) / (Nu : ℝ)
    let x' := refreshStep B Nu i x u
    lam i * (x' i : ℝ) ≤ U * (normCap lam i x - normSlack B lam i x + lam i) ∧
    U * normCap lam i x - lam i - normSlack B lam i x ≤ lam i * (x' i : ℝ) ∧
    lam i * (x' i : ℝ) ≤ U * normCap lam i x + lam i := by
  intro U x'
  set L := fiberLen B i x
  set D := Nu / (L + 1)
  have hDL : D * (L + 1) = Nu := Nat.div_mul_cancel (hdvd x hx)
  have hD_pos : 0 < D := by
    by_contra h0; have h0' : D = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hDL; omega
  have hNuR : (0 : ℝ) < (Nu : ℝ) := Nat.cast_pos.mpr hNu_pos
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hxi' : x' i = u / D := by simp [x', refreshStep, D, L]
  have hdivmod : D * (u / D) + u % D = u := Nat.div_add_mod u D
  have hrem_lt : u % D < D := Nat.mod_lt u hD_pos
  have hq_le : (D : ℝ) * ((u / D : ℕ) : ℝ) ≤ (u : ℝ) := by
    have : D * (u / D) ≤ u := by omega
    exact_mod_cast this
  have hq_gt : (u : ℝ) - (D : ℝ) < (D : ℝ) * ((u / D : ℕ) : ℝ) := by
    have : u < D * (u / D) + D := by omega
    have hcast : (u : ℝ) < (D : ℝ) * ((u / D : ℕ) : ℝ) + (D : ℝ) := by exact_mod_cast this
    linarith only [hcast]
  have hUD : (u : ℝ) / (D : ℝ) = U * ((L : ℝ) + 1) := by
    dsimp only [U]
    have hDL_R : (D : ℝ) * ((L : ℝ) + 1) = (Nu : ℝ) := by exact_mod_cast hDL
    rw [← hDL_R]
    field_simp [ne_of_gt hDR]
  have h_ub_q : ((x' i : ℕ) : ℝ) ≤ U * ((L : ℝ) + 1) := by
    rw [hxi', ← hUD, le_div_iff₀ hDR]
    linarith only [hq_le]
  have h_lb_q : U * ((L : ℝ) + 1) - 1 < ((x' i : ℕ) : ℝ) := by
    rw [hxi', ← hUD]
    have h1 : ((u : ℝ) - (D : ℝ)) / (D : ℝ) < ((u / D : ℕ) : ℝ) :=
      (div_lt_iff₀ hDR).mpr (by linarith only [hq_gt])
    have h2 : ((u : ℝ) - (D : ℝ)) / (D : ℝ) = (u : ℝ) / (D : ℝ) - 1 := by
      field_simp [ne_of_gt hDR]
    linarith only [h1, h2]
  have hL_id : lam i * ((L : ℝ) + 1) = normCap lam i x - normSlack B lam i x + lam i := by
    rw [normSlack_eq_cap_sub]
    ring
  have hslk_nn : 0 ≤ normSlack B lam i x := normSlack_nonneg hB hB_ub i hx
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hU_lt1 : U < 1 := by
    dsimp only [U]; rw [div_lt_one hNuR]; exact_mod_cast hu
  have hli_pos : 0 < lam i := hlam i
  have hub1 : lam i * (x' i : ℝ) ≤ U * (normCap lam i x - normSlack B lam i x + lam i) := by
    have h1 := mul_le_mul_of_nonneg_left h_ub_q (le_of_lt hli_pos)
    have h2 : lam i * (U * ((L : ℝ) + 1)) = U * (lam i * ((L : ℝ) + 1)) := by ring
    rw [h2, hL_id] at h1
    exact h1
  have hlb1 : U * normCap lam i x - lam i - normSlack B lam i x ≤ lam i * (x' i : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left h_lb_q hli_pos
    have h2 : lam i * (U * ((L : ℝ) + 1) - 1) = U * (lam i * ((L : ℝ) + 1)) - lam i := by ring
    rw [h2, hL_id] at h1
    nlinarith only [h1, hslk_nn, hU_nn, hU_lt1, hli_pos]
  have hub2 : lam i * (x' i : ℝ) ≤ U * normCap lam i x + lam i := by
    nlinarith only [hub1, hslk_nn, hU_nn, hU_lt1, hli_pos]
  exact ⟨hub1, hlb1, hub2⟩

/-- Coordinate refreshed at step `t` in the cyclic two-sweep schedule (`t mod d`). -/
def sweepCoord {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : Fin d :=
  ⟨t % d, Nat.mod_lt t (by omega)⟩

/-- `k`-step discrete refresh trajectory starting from `x0` driven by `u : Fin k → ℕ`. -/
def traj {d : ℕ} (hd : 1 ≤ d) (B : Finset (Fin d → ℕ)) (Nu : ℕ) :
    ∀ (k : ℕ), (Fin d → ℕ) → (Fin k → ℕ) → (Fin d → ℕ)
  | 0, x0, _ => x0
  | k + 1, x0, u =>
      refreshStep B Nu (sweepCoord hd k)
        (traj hd B Nu k x0 (fun s : Fin k => u s.castSucc))
        (u (Fin.last k))

/-- Clock box `[0, Nu)^k`. -/
def clockBox (Nu k : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => Finset.range Nu)

theorem card_clockBox (Nu k : ℕ) : (clockBox Nu k).card = Nu ^ k := by
  unfold clockBox
  rw [Fintype.card_piFinset]
  simp

theorem traj_mem {d : ℕ} {hd : 1 ≤ d} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (hdvd : ∀ (i : Fin d), ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu) :
    ∀ (k : ℕ) {x0 : Fin d → ℕ}, x0 ∈ B → ∀ {u : Fin k → ℕ}, u ∈ clockBox Nu k →
      traj hd B Nu k x0 u ∈ B
  | 0, _, hx0, _, _ => hx0
  | k + 1, _, hx0, u, hu => by
      have hu_all := Fintype.mem_piFinset.mp hu
      have hu_prev : (fun s : Fin k => u s.castSucc) ∈ clockBox Nu k :=
        Fintype.mem_piFinset.mpr (fun s => hu_all s.castSucc)
      have hu_last : u (Fin.last k) < Nu := Finset.mem_range.mp (hu_all (Fin.last k))
      exact refreshStep_mem hB hNu_pos (hdvd (sweepCoord hd k))
        (traj_mem hB hNu_pos hdvd k hx0 hu_prev) hu_last

/-- Splitting bijection `clockBox Nu (k + 1) ≃ clockBox Nu k ×ˢ Finset.range Nu`. -/
theorem sum_clockBox_succ {Nu k : ℕ} (F : (Fin (k + 1) → ℕ) → ℝ) :
    ∑ u ∈ clockBox Nu (k + 1), F u =
      ∑ v ∈ clockBox Nu k, ∑ w ∈ Finset.range Nu, F (Fin.snoc (α := fun _ => ℕ) v w) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Fin.snoc (α := fun _ => ℕ) p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hv, hw⟩
    rw [clockBox, Fintype.mem_piFinset] at hv ⊢
    intro s
    refine Fin.lastCases ?_ ?_ s
    · simpa using hw
    · intro j; simpa using hv j
  · intro p1 _ p2 _ heq
    have h1 : p1.1 = p2.1 := by
      funext j
      have := congrFun heq j.castSucc
      simpa using this
    have h2 : p1.2 = p2.2 := by
      have := congrFun heq (Fin.last k)
      simpa using this
    exact Prod.ext h1 h2
  · intro u hu
    have hu_all := Fintype.mem_piFinset.mp hu
    refine ⟨(fun j : Fin k => u j.castSucc, u (Fin.last k)),
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => hu_all j.castSucc),
        hu_all (Fin.last k)⟩, ?_⟩
    funext s
    refine Fin.lastCases ?_ ?_ s
    · simp
    · intro j; simp
  · intro p _; rfl

theorem traj_sum_eq {d : ℕ} {hd : 1 ≤ d} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (hdvd : ∀ (i : Fin d), ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu) :
    ∀ (k : ℕ) (f : (Fin d → ℕ) → ℝ),
      ∑ x0 ∈ B, ∑ u ∈ clockBox Nu k, f (traj hd B Nu k x0 u) =
        ((Nu : ℝ) ^ k) * ∑ x ∈ B, f x
  | 0, f => by
      have h0 : clockBox Nu 0 = {fun i => Fin.elim0 i} := by
        ext u
        simp only [clockBox, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · intro _ i; exact Fin.elim0 i
      simp [h0, traj]
  | k + 1, f => by
      have hstep : ∀ x0 ∈ B, ∑ u ∈ clockBox Nu (k + 1), f (traj hd B Nu (k + 1) x0 u) =
          ∑ v ∈ clockBox Nu k, ∑ w ∈ Finset.range Nu,
            f (refreshStep B Nu (sweepCoord hd k) (traj hd B Nu k x0 v) w) := by
        intro x0 _
        rw [sum_clockBox_succ]
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
        dsimp only [traj]
        have hprev : (fun s : Fin k => Fin.snoc (α := fun _ => ℕ) v w s.castSucc) = v := by
          funext s; simp
        have hlast : Fin.snoc (α := fun _ => ℕ) v w (Fin.last k) = w := by simp
        rw [hprev, hlast]
      rw [Finset.sum_congr rfl hstep]
      let g : (Fin d → ℕ) → ℝ :=
        fun x => ∑ w ∈ Finset.range Nu, f (refreshStep B Nu (sweepCoord hd k) x w)
      change ∑ x0 ∈ B, ∑ v ∈ clockBox Nu k, g (traj hd B Nu k x0 v) =
        ((Nu : ℝ) ^ (k + 1)) * ∑ x ∈ B, f x
      rw [traj_sum_eq hB hNu_pos hdvd k g]
      have hg : ∑ x ∈ B, g x = (Nu : ℝ) * ∑ y ∈ B, f y :=
        refreshStep_sum_eq hB hNu_pos (sweepCoord hd k) (hdvd (sweepCoord hd k)) f
      rw [hg, pow_succ]
      ring

/-- Prefix of `u : Fin n → ℕ` of length `k ≤ n`. -/
def prefixClock {n k : ℕ} (hkn : k ≤ n) (u : Fin n → ℕ) : Fin k → ℕ :=
  fun s => u ⟨s.1, lt_of_lt_of_le s.2 hkn⟩

theorem prefixClock_mem {Nu n k : ℕ} (hkn : k ≤ n) {u : Fin n → ℕ} (hu : u ∈ clockBox Nu n) :
    prefixClock hkn u ∈ clockBox Nu k := by
  have hu_all := Fintype.mem_piFinset.mp hu
  exact Fintype.mem_piFinset.mpr (fun s => hu_all ⟨s.1, lt_of_lt_of_le s.2 hkn⟩)

theorem sum_clockBox_prefix {Nu n k : ℕ} (hkn : k ≤ n) (G : (Fin k → ℕ) → ℝ) :
    ∑ u ∈ clockBox Nu n, G (prefixClock hkn u) =
      ((Nu : ℝ) ^ (n - k)) * ∑ v ∈ clockBox Nu k, G v := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hpref : ∀ u : Fin 0 → ℕ, prefixClock (le_refl 0) u = u := by
      intro u; funext s; exact Fin.elim0 s
    simp [hpref]
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · have hpref : ∀ u : Fin (n + 1) → ℕ, prefixClock (le_refl (n + 1)) u = u := by
        intro u; funext s; rfl
      simp [hpref]
    · have hkn' : k ≤ n := by omega
      rw [sum_clockBox_succ]
      have hcongr : ∀ v ∈ clockBox Nu n,
          ∑ w ∈ Finset.range Nu, G (prefixClock hkn (Fin.snoc (α := fun _ => ℕ) v w)) =
            (Nu : ℝ) * G (prefixClock hkn' v) := by
        intro v _
        have heq : ∀ w : ℕ, prefixClock hkn (Fin.snoc (α := fun _ => ℕ) v w) =
            prefixClock hkn' v := by
          intro w; funext s
          dsimp only [prefixClock]
          have hslt : s.1 < n := lt_of_lt_of_le s.2 hkn'
          have hcast : (⟨s.1, lt_of_lt_of_le s.2 hkn⟩ : Fin (n + 1)) =
              (⟨s.1, hslt⟩ : Fin n).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        simp [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ih hkn']
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, pow_succ]
      ring

/-- Every closed interval `[α * Nu, β' * Nu] ⊂ [0, Nu)` of length `≥ K` (with `0 ≤ α` and
`β' < 1`) contains at least `K` integer clocks in `Finset.range Nu`. -/
theorem interval_clock_count_ge {Nu K : ℕ} {α β' : ℝ}
    (hNu_pos : 0 < Nu) (hα_nn : 0 ≤ α) (hβ_lt1 : β' < 1)
    (hlen : (K : ℝ) ≤ (β' - α) * (Nu : ℝ)) :
    K ≤ ((Finset.range Nu).filter
      (fun u : ℕ => α ≤ (u : ℝ) / (Nu : ℝ) ∧ (u : ℝ) / (Nu : ℝ) ≤ β')).card := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · exact Nat.zero_le _
  · have hNuR : (0 : ℝ) < (Nu : ℝ) := Nat.cast_pos.mpr hNu_pos
    let a0 := Nat.ceil (α * (Nu : ℝ))
    have ha0_ge : α * (Nu : ℝ) ≤ (a0 : ℝ) := Nat.le_ceil _
    have ha0_lt : (a0 : ℝ) < α * (Nu : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    let img := (Finset.range K).image (fun j => a0 + j)
    have hinj : Set.InjOn (fun j : ℕ => a0 + j) (Finset.range K) := by
      intro j1 _ j2 _ heq
      dsimp only at heq
      omega
    have hsub : img ⊆ (Finset.range Nu).filter
        (fun u : ℕ => α ≤ (u : ℝ) / (Nu : ℝ) ∧ (u : ℝ) / (Nu : ℝ) ≤ β') := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      have hj_le : j ≤ K - 1 := by have := Finset.mem_range.mp hj; omega
      have hj_R : (j : ℝ) ≤ (K : ℝ) - 1 := by
        have h1 : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
        rw [Nat.cast_sub hK_pos, Nat.cast_one] at h1
        exact h1
      have hub_β : ((a0 + j : ℕ) : ℝ) ≤ β' * (Nu : ℝ) := by
        push_cast; linarith only [ha0_lt, hj_R, hlen]
      have hub_Nu : ((a0 + j : ℕ) : ℝ) < (Nu : ℝ) := by
        have hβNu : β' * (Nu : ℝ) < 1 * (Nu : ℝ) := mul_lt_mul_of_pos_right hβ_lt1 hNuR
        linarith only [hub_β, hβNu]
      have hlb_α : α * (Nu : ℝ) ≤ ((a0 + j : ℕ) : ℝ) := by
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        push_cast; linarith only [ha0_ge, hj_nn]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast hub_Nu), ?_, ?_⟩
      · exact (le_div_iff₀ hNuR).mpr hlb_α
      · exact (div_le_iff₀ hNuR).mpr hub_β
    calc K = (Finset.range K).card := (Finset.card_range K).symm
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range Nu).filter
            (fun u : ℕ => α ≤ (u : ℝ) / (Nu : ℝ) ∧ (u : ℝ) / (Nu : ℝ) ≤ β')).card :=
            Finset.card_le_card hsub

/-- Recursive Finset of `k`-step clock trajectories starting at `x0` satisfying step-by-step
requests `req`. -/
def goodClocks {d : ℕ} (hd : 1 ≤ d) (B : Finset (Fin d → ℕ)) (Nu : ℕ)
    (req : ℕ → (Fin d → ℕ) → ℕ → Prop)
    [∀ k x w, Decidable (req k x w)] :
    ∀ (k : ℕ), (Fin d → ℕ) → Finset (Fin k → ℕ)
  | 0, _ => clockBox Nu 0
  | k + 1, x0 =>
      (clockBox Nu (k + 1)).filter (fun u =>
        (fun s : Fin k => u s.castSucc) ∈ goodClocks hd B Nu req k x0 ∧
        req k (traj hd B Nu k x0 (fun s : Fin k => u s.castSucc)) (u (Fin.last k)))

theorem card_goodClocks_ge {d : ℕ} {hd : 1 ≤ d} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (hdvd : ∀ (i : Fin d), ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu)
    (req : ℕ → (Fin d → ℕ) → ℕ → Prop) [∀ k x w, Decidable (req k x w)]
    (quota : ℕ → ℕ)
    (hstep : ∀ (k : ℕ) {x : Fin d → ℕ}, x ∈ B →
      quota k ≤ ((Finset.range Nu).filter (req k x)).card) :
    ∀ (k : ℕ) {x0 : Fin d → ℕ}, x0 ∈ B →
      (∏ t ∈ Finset.range k, quota t) ≤ (goodClocks hd B Nu req k x0).card := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp [goodClocks, card_clockBox]
  | succ k ih =>
    intro x0 hx0
    let prev := goodClocks hd B Nu req k x0
    have hprev_sub : prev ⊆ clockBox Nu k := by
      cases k with
      | zero => exact Finset.Subset.refl _
      | succ _ => exact Finset.filter_subset _ _
    let fib : (Fin k → ℕ) → Finset (Fin (k + 1) → ℕ) := fun v =>
      ((Finset.range Nu).filter (req k (traj hd B Nu k x0 v))).image
        (Fin.snoc (α := fun _ => ℕ) v)
    have hfib_sub : prev.biUnion fib ⊆ goodClocks hd B Nu req (k + 1) x0 := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
      rcases Finset.mem_image.mp huv with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hw_Nu, hw_req⟩
      have hv_box : v ∈ clockBox Nu k := hprev_sub hv
      have hsnoc_box : Fin.snoc (α := fun _ => ℕ) v w ∈ clockBox Nu (k + 1) := by
        rw [clockBox, Fintype.mem_piFinset] at hv_box ⊢
        intro s
        refine Fin.lastCases ?_ ?_ s
        · simpa using hw_Nu
        · intro j; simpa using hv_box j
      have hinit : (fun s : Fin k => Fin.snoc (α := fun _ => ℕ) v w s.castSucc) = v := by
        funext s; simp
      have hlast : Fin.snoc (α := fun _ => ℕ) v w (Fin.last k) = w := by simp
      dsimp only [goodClocks]
      refine Finset.mem_filter.mpr ⟨hsnoc_box, ?_, ?_⟩
      · rwa [hinit]
      · rwa [hinit, hlast]
    have hfib_disj : Set.PairwiseDisjoint (prev : Set (Fin k → ℕ)) fib := by
      intro v1 _ v2 _ hne
      change Disjoint (fib v1) (fib v2)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨w2, _, heq⟩
      apply hne
      funext j
      have := congrFun heq.symm j.castSucc
      simpa using this
    have hfib_card : ∀ v ∈ prev, quota k ≤ (fib v).card := by
      intro v hv
      have hinj : Set.InjOn (Fin.snoc (α := fun _ => ℕ) v)
          ((Finset.range Nu).filter (req k (traj hd B Nu k x0 v))) := by
        intro w1 _ w2 _ heq
        have := congrFun heq (Fin.last k)
        simpa using this
      rw [Finset.card_image_of_injOn hinj]
      exact hstep k (traj_mem hB hNu_pos hdvd k hx0 (hprev_sub hv))
    calc ∏ t ∈ Finset.range (k + 1), quota t
        = (∏ t ∈ Finset.range k, quota t) * quota k := Finset.prod_range_succ _ _
      _ ≤ prev.card * quota k := Nat.mul_le_mul_right _ (ih hx0)
      _ = ∑ _v ∈ prev, quota k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ prev, (fib v).card := Finset.sum_le_sum hfib_card
      _ = (prev.biUnion fib).card := (Finset.card_biUnion hfib_disj).symm
      _ ≤ (goodClocks hd B Nu req (k + 1) x0).card := Finset.card_le_card hfib_sub

/-- **Sub-lemma 4.2** (Every lattice point in `t_d Δ` belongs to the downset `B`):
Under `d ≥ 2`, `|B| = m > 0`, `∀ i, 0 < λ_i < γ_d`, `w_λ ≤ 1` on `B`, and
`η = H_1 / m < δ_d`, every `y : Fin d → ℕ` with `w_λ(y) ≤ t_d` belongs to `B`. -/
theorem mesh_simplex_subset_downset {d m : ℕ} (hd : 2 ≤ d)
    {B : Finset (Fin d → ℕ)} (hB : IsDownset B) (hcard : B.card = m) (hm_pos : 0 < m)
    {lam : Fin d → ℝ} (hlam_pos : ∀ i : Fin d, 0 < lam i)
    (hlam_lt : ∀ i : Fin d, lam i < (wilfGamma d : ℝ))
    (hB_ub : ∀ x ∈ B, weightR lam x ≤ 1)
    (heta_lt : unnormDefectR B lam 1 / (m : ℝ) < (wilfDelta d : ℝ))
    {y : Fin d → ℕ} (hy_t : weightR lam y ≤ (wilfT d : ℝ)) :
    y ∈ B := by
  have hd1 : 1 ≤ d := by omega
  set γ : ℝ := (wilfGamma d : ℝ)
  set t : ℝ := (wilfT d : ℝ)
  have hγ_pos : 0 < γ := Rat.cast_pos.mpr (wilfGamma_pos hd1)
  have hγ_eq : γ = 1 / (128 * (d : ℝ) * ((d : ℝ) + 1)) := by
    dsimp only [γ, wilfGamma]; push_cast; rfl
  have ht_eq : t = 1 - 1 / (16 * (d : ℝ)) := by
    dsimp only [t, wilfT]; push_cast; rfl
  have hγ_lt1 : γ < 1 := by
    rw [hγ_eq, div_lt_one (by positivity)]
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith only [hdR]
  let z : Fin d → ℝ := fun i => lam i * (y i : ℝ)
  have hz_nn : ∀ i : Fin d, 0 ≤ z i :=
    fun i => mul_nonneg (le_of_lt (hlam_pos i)) (Nat.cast_nonneg _)
  have hz_sum : ∑ i : Fin d, z i ≤ t := hy_t
  -- Discrete clock space Nu = (1024 * d^2 * (d + 1)) * m!
  let M : ℕ := Nat.factorial m
  have hM_pos : 0 < M := Nat.factorial_pos m
  let Q : ℕ := 1024 * d * d * (d + 1)
  let Nu : ℕ := Q * M
  have hNu_pos : 0 < Nu := by dsimp only [Nu, Q]; positivity
  have hNuR_pos : (0 : ℝ) < (Nu : ℝ) := Nat.cast_pos.mpr hNu_pos
  have hdvd : ∀ (i : Fin d), ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu := by
    intro i x hx
    have h1 : (fiberLen B i x + 1) ∣ M := by
      dsimp only [M]; rw [← hcard]; exact fiberLen_succ_dvd_factorial hB i hx
    exact dvd_mul_of_dvd_right h1 Q
  let K1 : ℕ := 4 * d * M
  let K2 : ℕ := 8 * d * M
  have hK1_lt_Nu : K1 ≤ Nu := by
    have h1 : 1 ≤ d * (d + 1) := by nlinarith only [hd]
    have h4 : 4 * d ≤ Q := by
      dsimp only [Q]
      calc 4 * d ≤ 1024 * d * 1 := by omega
        _ ≤ 1024 * d * (d * (d + 1)) := Nat.mul_le_mul_left _ h1
        _ = 1024 * d * d * (d + 1) := by ring
    exact Nat.mul_le_mul_right M h4
  have hK2_lt_Nu : K2 ≤ Nu := by
    have h1 : 1 ≤ d * (d + 1) := by nlinarith only [hd]
    have h8 : 8 * d ≤ Q := by
      dsimp only [Q]
      calc 8 * d ≤ 1024 * d * 1 := by omega
        _ ≤ 1024 * d * (d * (d + 1)) := Nat.mul_le_mul_left _ h1
        _ = 1024 * d * d * (d + 1) := by ring
    exact Nat.mul_le_mul_right M h8
  have hK2_eq : (K2 : ℝ) = (Nu : ℝ) * γ := by
    dsimp only [K2, Nu, Q]; rw [hγ_eq]; push_cast
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hK1_eq : (K1 : ℝ) = (Nu : ℝ) * (γ / 2) := by
    have : (K2 : ℝ) = 2 * (K1 : ℝ) := by dsimp only [K1, K2]; push_cast; ring
    linarith only [hK2_eq, this]
  -- Step-request predicate for step k < 2 * d at current state x ∈ B and clock w < Nu
  let stepReq : ℕ → (Fin d → ℕ) → ℕ → Prop := fun k x w =>
    if k < d then
      w < K1
    else
      if z (sweepCoord hd1 k) + 5 * γ ≤ normCap lam (sweepCoord hd1 k) x then
        (z (sweepCoord hd1 k) + 2 * γ) / normCap lam (sweepCoord hd1 k) x ≤ (w : ℝ) / (Nu : ℝ) ∧
        (w : ℝ) / (Nu : ℝ) ≤ (z (sweepCoord hd1 k) + 3 * γ) / normCap lam (sweepCoord hd1 k) x
      else
        w < K2
  let stepQuota : ℕ → ℕ := fun k => if k < d then K1 else K2
  have hstep_count : ∀ (k : ℕ) {x : Fin d → ℕ}, x ∈ B →
      stepQuota k ≤ ((Finset.range Nu).filter (stepReq k x)).card := by
    intro k x _
    by_cases hkd : k < d
    · dsimp only [stepQuota, stepReq]
      simp only [hkd, ↓reduceIte]
      have hfilt : (Finset.range Nu).filter (· < K1) = Finset.range K1 := by
        ext w; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    · dsimp only [stepQuota, stepReq]
      simp only [hkd, ↓reduceIte]
      by_cases hcap : z (sweepCoord hd1 k) + 5 * γ ≤ normCap lam (sweepCoord hd1 k) x
      · simp only [hcap, ↓reduceIte]
        have hC_le1 : normCap lam (sweepCoord hd1 k) x ≤ 1 :=
          normCap_le_one hlam_pos (sweepCoord hd1 k) x
        have hzi_nn : 0 ≤ z (sweepCoord hd1 k) := hz_nn (sweepCoord hd1 k)
        have hC_pos : 0 < normCap lam (sweepCoord hd1 k) x := by linarith only [hcap, hzi_nn, hγ_pos]
        apply interval_clock_count_ge hNu_pos
        · exact div_nonneg (by linarith only [hzi_nn, hγ_pos]) (le_of_lt hC_pos)
        · rw [div_lt_one hC_pos]; linarith only [hcap, hγ_pos]
        · have hdiff :
              (z (sweepCoord hd1 k) + 3 * γ) / normCap lam (sweepCoord hd1 k) x -
              (z (sweepCoord hd1 k) + 2 * γ) / normCap lam (sweepCoord hd1 k) x =
              γ / normCap lam (sweepCoord hd1 k) x := by field_simp [ne_of_gt hC_pos]; ring
          rw [hdiff]
          have hγ_le : γ ≤ γ / normCap lam (sweepCoord hd1 k) x := by
            rw [le_div_iff₀ hC_pos]
            nlinarith only [hC_le1, hγ_pos]
          have := mul_le_mul_of_nonneg_right hγ_le (le_of_lt hNuR_pos)
          linarith only [this, hK2_eq]
      · simp only [hcap, ↓reduceIte]
        have hfilt : (Finset.range Nu).filter (· < K2) = Finset.range K2 := by
          ext w; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]
  have hgood_sub : ∀ (k : ℕ) (x0 : Fin d → ℕ),
      goodClocks hd1 B Nu stepReq k x0 ⊆ clockBox Nu k := by
    intro k x0
    cases k with
    | zero => exact Finset.Subset.refl _
    | succ _ => exact Finset.filter_subset _ _
  have hgood_card : ∀ (k : ℕ) {x0 : Fin d → ℕ}, x0 ∈ B →
      (∏ t ∈ Finset.range k, stepQuota t) ≤ (goodClocks hd1 B Nu stepReq k x0).card :=
    card_goodClocks_ge hB hNu_pos hdvd stepReq stepQuota hstep_count
  -- Full probability space Ω = B ×ˢ clockBox Nu (2 * d)
  let Om := B ×ˢ clockBox Nu (2 * d)
  let GoodReq := B.biUnion (fun x0 =>
    (goodClocks hd1 B Nu stepReq (2 * d) x0).image (fun u => (x0, u)))
  have hGoodReq_sub : GoodReq ⊆ Om := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x0, hx0, hpu⟩
    rcases Finset.mem_image.mp hpu with ⟨u, hu, rfl⟩
    exact Finset.mem_product.mpr ⟨hx0, hgood_sub (2 * d) x0 hu⟩
  have hquota_prod : ∏ t ∈ Finset.range (2 * d), stepQuota t = K1 ^ d * K2 ^ d := by
    have hsplit : 2 * d = d + d := by ring
    rw [hsplit, Finset.prod_range_add]
    have hp1 : ∏ t ∈ Finset.range d, stepQuota t = K1 ^ d := by
      calc ∏ t ∈ Finset.range d, stepQuota t
          = ∏ _t ∈ Finset.range d, K1 := by
              refine Finset.prod_congr rfl (fun t ht => ?_)
              dsimp only [stepQuota]; simp only [Finset.mem_range.mp ht, ↓reduceIte]
        _ = K1 ^ d := by rw [Finset.prod_const, Finset.card_range]
    have hp2 : ∏ t ∈ Finset.range d, stepQuota (d + t) = K2 ^ d := by
      calc ∏ t ∈ Finset.range d, stepQuota (d + t)
          = ∏ _t ∈ Finset.range d, K2 := by
              refine Finset.prod_congr rfl (fun t _ => ?_)
              have hnt : ¬ d + t < d := by omega
              dsimp only [stepQuota]; simp only [hnt, ↓reduceIte]
        _ = K2 ^ d := by rw [Finset.prod_const, Finset.card_range]
    rw [hp1, hp2]
  have hGoodReq_card : (m : ℝ) * ((Nu : ℝ) ^ (2 * d)) * ((γ ^ 2 / 2) ^ d) ≤
      (GoodReq.card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (B : Set (Fin d → ℕ))
        (fun x0 => (goodClocks hd1 B Nu stepReq (2 * d) x0).image (fun u => (x0, u))) := by
      intro x1 _ x2 _ hne
      change Disjoint ((goodClocks hd1 B Nu stepReq (2 * d) x1).image (fun u => (x1, u)))
        ((goodClocks hd1 B Nu stepReq (2 * d) x2).image (fun u => (x2, u)))
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨u2, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    have hnat : m * (K1 ^ d * K2 ^ d) ≤ GoodReq.card := by
      rw [← hcard]
      calc B.card * (K1 ^ d * K2 ^ d)
          = ∑ _x0 ∈ B, (∏ t ∈ Finset.range (2 * d), stepQuota t) := by
              rw [hquota_prod, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x0 ∈ B, ((goodClocks hd1 B Nu stepReq (2 * d) x0).image (fun u => (x0, u))).card := by
              refine Finset.sum_le_sum (fun x0 hx0 => ?_)
              have hinj : Set.InjOn (fun u : Fin (2 * d) → ℕ => (x0, u))
                  (goodClocks hd1 B Nu stepReq (2 * d) x0) := fun _ _ _ _ h => congrArg Prod.snd h
              rw [Finset.card_image_of_injOn hinj]
              exact hgood_card (2 * d) hx0
        _ = GoodReq.card := (Finset.card_biUnion hdisj).symm
    have hcast : (m : ℝ) * ((K1 : ℝ) ^ d * (K2 : ℝ) ^ d) ≤ (GoodReq.card : ℝ) := by
      exact_mod_cast hnat
    have halg : (m : ℝ) * ((K1 : ℝ) ^ d * (K2 : ℝ) ^ d) =
        (m : ℝ) * ((Nu : ℝ) ^ (2 * d)) * ((γ ^ 2 / 2) ^ d) := by
      have hpow2 : (Nu : ℝ) ^ (2 * d) = (Nu : ℝ) ^ d * (Nu : ℝ) ^ d := by
        rw [← pow_add, two_mul]
      have hγp : (γ / 2) ^ d * γ ^ d = (γ ^ 2 / 2) ^ d := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hK1_eq, hK2_eq, mul_pow, mul_pow, hpow2]
      calc (m : ℝ) * ((Nu : ℝ) ^ d * (γ / 2) ^ d * ((Nu : ℝ) ^ d * γ ^ d))
          = (m : ℝ) * ((Nu : ℝ) ^ d * (Nu : ℝ) ^ d) * ((γ / 2) ^ d * γ ^ d) := by ring
        _ = (m : ℝ) * ((Nu : ℝ) ^ d * (Nu : ℝ) ^ d) * (γ ^ 2 / 2) ^ d := by rw [hγp]
    linarith only [hcast, halg]
  -- Bad second-sweep slack set and Markov bound
  let hle_2d : ∀ r : Fin d, d + r.1 ≤ 2 * d := fun r => by omega
  let BadR : Fin d → Finset ((Fin d → ℕ) × (Fin (2 * d) → ℕ)) := fun r =>
    Om.filter (fun p =>
      γ < normSlack B lam r (traj hd1 B Nu (d + r.1) p.1 (prefixClock (hle_2d r) p.2)))
  let BadSlack := Finset.univ.biUnion BadR
  have hBadR_bound : ∀ r : Fin d,
      γ * ((BadR r).card : ℝ) ≤
        ((Nu : ℝ) ^ (2 * d)) * ∑ x ∈ B, normSlack B lam r x := by
    intro r
    let F : ((Fin d → ℕ) × (Fin (2 * d) → ℕ)) → ℝ := fun p =>
      normSlack B lam r (traj hd1 B Nu (d + r.1) p.1 (prefixClock (hle_2d r) p.2))
    have hF_nn : ∀ p ∈ Om, 0 ≤ F p := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hx0, hu⟩
      exact normSlack_nonneg hB hB_ub r
        (traj_mem hB hNu_pos hdvd (d + r.1) hx0 (prefixClock_mem (hle_2d r) hu))
    have hmark : γ * ((BadR r).card : ℝ) ≤ ∑ p ∈ Om, F p := by
      calc γ * ((BadR r).card : ℝ)
          = ∑ _p ∈ BadR r, γ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ BadR r, F p := by
              refine Finset.sum_le_sum (fun p hp => le_of_lt (Finset.mem_filter.mp hp).2)
        _ ≤ ∑ p ∈ Om, F p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun p hp _ => hF_nn p hp)
    have hsum_Om : ∑ p ∈ Om, F p = ((Nu : ℝ) ^ (2 * d)) * ∑ x ∈ B, normSlack B lam r x := by
      dsimp only [Om, F]
      rw [Finset.sum_product]
      have hpref_sum : ∀ x0 ∈ B,
          ∑ u ∈ clockBox Nu (2 * d),
            normSlack B lam r (traj hd1 B Nu (d + r.1) x0 (prefixClock (hle_2d r) u)) =
          ((Nu : ℝ) ^ (2 * d - (d + r.1))) *
            ∑ v ∈ clockBox Nu (d + r.1), normSlack B lam r (traj hd1 B Nu (d + r.1) x0 v) :=
        fun x0 _ => @sum_clockBox_prefix Nu _ _ (hle_2d r)
          (fun v => normSlack B lam r (traj hd1 B Nu (d + r.1) x0 v))
      rw [Finset.sum_congr rfl hpref_sum, ← Finset.mul_sum,
        traj_sum_eq hB hNu_pos hdvd (d + r.1)]
      rw [← mul_assoc, ← pow_add]
      have hexp : 2 * d - (d + r.1) + (d + r.1) = 2 * d := by omega
      rw [hexp]
    linarith only [hmark, hsum_Om]
  have hBad_lt_Good : BadSlack.card < GoodReq.card := by
    have hnat_bi : (BadSlack.card : ℝ) ≤ ∑ r : Fin d, ((BadR r).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : BadSlack.card ≤ ∑ r ∈ Finset.univ, (BadR r).card)
    have hγ_Bad : γ * (BadSlack.card : ℝ) ≤
        ((Nu : ℝ) ^ (2 * d)) * unnormDefectR B lam 1 := by
      calc γ * (BadSlack.card : ℝ)
          ≤ γ * ∑ r : Fin d, ((BadR r).card : ℝ) :=
              mul_le_mul_of_nonneg_left hnat_bi (le_of_lt hγ_pos)
        _ = ∑ r : Fin d, γ * ((BadR r).card : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ r : Fin d, ((Nu : ℝ) ^ (2 * d)) * ∑ x ∈ B, normSlack B lam r x :=
              Finset.sum_le_sum (fun r _ => hBadR_bound r)
        _ = ((Nu : ℝ) ^ (2 * d)) * unnormDefectR B lam 1 := by
              rw [← Finset.mul_sum]; rfl
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hH_lt : unnormDefectR B lam 1 < (m : ℝ) * (wilfDelta d : ℝ) := by
      have := (div_lt_iff₀ hmR_pos).mp heta_lt; linarith only [this]
    have hdelta_mk : (wilfDelta d : ℝ) ≤ (γ / (d : ℝ)) * ((γ ^ 2 / 2) ^ d) := by
      have hq := Rat.cast_le (K := ℝ).mpr (wilfDelta_le_markov d)
      dsimp only [γ]; push_cast at hq; exact hq
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [this]
    have hp_pos : 0 < (γ ^ 2 / 2) ^ d := by positivity
    have hstrict_d : (γ / (d : ℝ)) * ((γ ^ 2 / 2) ^ d) < γ * ((γ ^ 2 / 2) ^ d) := by
      apply mul_lt_mul_of_pos_right _ hp_pos
      rw [div_lt_iff₀ (by linarith only [hd_gt1])]
      nlinarith only [hγ_pos, hd_gt1]
    have hNu2d_pos : 0 < (Nu : ℝ) ^ (2 * d) := by positivity
    have hγ_strict : γ * (BadSlack.card : ℝ) < γ * (GoodReq.card : ℝ) := by
      have h1 : ((Nu : ℝ) ^ (2 * d)) * unnormDefectR B lam 1 <
          ((Nu : ℝ) ^ (2 * d)) * ((m : ℝ) * (γ * ((γ ^ 2 / 2) ^ d))) := by
        apply mul_lt_mul_of_pos_left _ hNu2d_pos
        calc unnormDefectR B lam 1
            < (m : ℝ) * (wilfDelta d : ℝ) := hH_lt
          _ ≤ (m : ℝ) * ((γ / (d : ℝ)) * ((γ ^ 2 / 2) ^ d)) :=
                mul_le_mul_of_nonneg_left hdelta_mk (le_of_lt hmR_pos)
          _ < (m : ℝ) * (γ * ((γ ^ 2 / 2) ^ d)) :=
                mul_lt_mul_of_pos_left hstrict_d hmR_pos
      have h2 : ((Nu : ℝ) ^ (2 * d)) * ((m : ℝ) * (γ * ((γ ^ 2 / 2) ^ d))) =
          γ * ((m : ℝ) * ((Nu : ℝ) ^ (2 * d)) * ((γ ^ 2 / 2) ^ d)) := by ring
      have h3 := mul_le_mul_of_nonneg_left hGoodReq_card (le_of_lt hγ_pos)
      linarith only [hγ_Bad, h1, h2, h3]
    have hltR : (BadSlack.card : ℝ) < (GoodReq.card : ℝ) := by
      nlinarith only [hγ_strict, hγ_pos]
    exact_mod_cast hltR
  -- Pick a winning trajectory (x0, u) ∈ GoodReq \ BadSlack
  have hdiff_ne : (GoodReq \ BadSlack).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact not_le_of_gt hBad_lt_Good (Finset.card_le_card hempty)
  rcases hdiff_ne with ⟨⟨x0, u⟩, hwin⟩
  have hwin_good : (x0, u) ∈ GoodReq := (Finset.mem_sdiff.mp hwin).1
  have hwin_notbad : (x0, u) ∉ BadSlack := (Finset.mem_sdiff.mp hwin).2
  have hwin_Om : (x0, u) ∈ Om := hGoodReq_sub hwin_good
  have hx0_B : x0 ∈ B := (Finset.mem_product.mp hwin_Om).1
  have hu_box : u ∈ clockBox Nu (2 * d) := (Finset.mem_product.mp hwin_Om).2
  have hu_good2d : u ∈ goodClocks hd1 B Nu stepReq (2 * d) x0 := by
    rcases Finset.mem_biUnion.mp hwin_good with ⟨x0', _, hpu⟩
    rcases Finset.mem_image.mp hpu with ⟨u', hu', heq⟩
    have hx_eq : x0' = x0 := congrArg Prod.fst heq
    have hu_eq : u' = u := congrArg Prod.snd heq
    subst hx_eq hu_eq; exact hu'
  -- Unpack step-by-step prefix membership in goodClocks
  have hprefix_good : ∀ (k : ℕ) (hk : k ≤ 2 * d),
      prefixClock hk u ∈ goodClocks hd1 B Nu stepReq k x0 := by
    intro k hk
    let P : (n : ℕ) → n ≤ 2 * d → Prop := fun n hn =>
      prefixClock hn u ∈ goodClocks hd1 B Nu stepReq n x0
    suffices hdesc : ∀ m_rem : ℕ, ∀ (n : ℕ) (hn : n ≤ 2 * d), 2 * d - n = m_rem → P n hn from
      hdesc (2 * d - k) k hk rfl
    intro m_rem
    induction m_rem with
    | zero =>
      intro n hn hrem
      have hn_eq : n = 2 * d := by omega
      subst hn_eq
      have hpref_id : prefixClock hn u = u := by funext s; rfl
      dsimp only [P]; rwa [hpref_id]
    | succ m_rem ih =>
      intro n hn hrem
      have hn1 : n + 1 ≤ 2 * d := by omega
      have hnext : prefixClock hn1 u ∈ goodClocks hd1 B Nu stepReq (n + 1) x0 :=
        ih (n + 1) hn1 (by omega)
      dsimp only [goodClocks] at hnext
      have hinit := (Finset.mem_filter.mp hnext).2.1
      have heq_pref : (fun s : Fin n => prefixClock hn1 u s.castSucc) = prefixClock hn u := by
        funext s; rfl
      rw [heq_pref] at hinit
      exact hinit
  let st : (k : ℕ) → k ≤ 2 * d → (Fin d → ℕ) :=
    fun k hk => traj hd1 B Nu k x0 (prefixClock hk u)
  have hst_B : ∀ (k : ℕ) (hk : k ≤ 2 * d), st k hk ∈ B :=
    fun k hk => traj_mem hB hNu_pos hdvd k hx0_B (prefixClock_mem hk hu_box)
  have hst_step : ∀ (k : ℕ) (hk1 : k + 1 ≤ 2 * d),
      st (k + 1) hk1 =
        refreshStep B Nu (sweepCoord hd1 k) (st k (by omega)) (u ⟨k, hk1⟩) ∧
      stepReq k (st k (by omega)) (u ⟨k, hk1⟩) ∧
      u ⟨k, hk1⟩ < Nu := by
    intro k hk1
    have hg1 := hprefix_good (k + 1) hk1
    dsimp only [goodClocks] at hg1
    have hreq := (Finset.mem_filter.mp hg1).2.2
    have hinit : (fun s : Fin k => prefixClock hk1 u s.castSucc) =
        prefixClock (by omega : k ≤ 2 * d) u := by funext s; rfl
    have hlast : prefixClock hk1 u (Fin.last k) = u ⟨k, hk1⟩ := rfl
    rw [hinit, hlast] at hreq
    have hu_lt : u ⟨k, hk1⟩ < Nu :=
      Finset.mem_range.mp ((Fintype.mem_piFinset.mp hu_box) ⟨k, hk1⟩)
    refine ⟨?_, hreq, hu_lt⟩
    dsimp only [st, traj]
    rw [hinit, hlast]
  -- Sweep 1 invariant: after k ≤ d steps, coordinates j < k have lam j * st_k j < γ
  have hsweep1 : ∀ (k : ℕ) (hkd : k ≤ d) (j : Fin d), j.1 < k →
      lam j * (st k (by omega) j : ℝ) < γ := by
    intro k
    induction k with
    | zero => intro _ _ hj; omega
    | succ k ih =>
      intro hkd j hj
      have hk1 : k + 1 ≤ 2 * d := by omega
      rcases hst_step k hk1 with ⟨heq_st, hreq, hu_lt⟩
      have hkd_lt : k < d := by omega
      have hsc_val : (sweepCoord hd1 k).1 = k := Nat.mod_eq_of_lt hkd_lt
      by_cases hjk : j.1 = k
      · have hj_eq : j = sweepCoord hd1 k := Fin.ext (by omega)
        subst hj_eq
        dsimp only [stepReq] at hreq
        simp only [hkd_lt, ↓reduceIte] at hreq
        have hU_lt : ((u ⟨k, hk1⟩ : ℝ) / (Nu : ℝ)) < γ / 2 := by
          rw [div_lt_iff₀ hNuR_pos]
          have h1 : (u ⟨k, hk1⟩ : ℝ) < (K1 : ℝ) := by exact_mod_cast hreq
          linarith only [h1, hK1_eq]
        have hC_le1 : normCap lam (sweepCoord hd1 k) (st k (by omega)) ≤ 1 :=
          normCap_le_one hlam_pos _ _
        have hli_lt : lam (sweepCoord hd1 k) < γ := hlam_lt _
        have hU_nn : 0 ≤ ((u ⟨k, hk1⟩ : ℝ) / (Nu : ℝ)) := by positivity
        have hrnd1 := (refreshStep_rounding hB hlam_pos hB_ub hNu_pos (sweepCoord hd1 k)
          (hdvd (sweepCoord hd1 k)) (hst_B k (by omega)) hu_lt).1
        have hS_nn := normSlack_nonneg hB hB_ub (sweepCoord hd1 k) (hst_B k (by omega))
        rw [heq_st]
        nlinarith only [hrnd1, hC_le1, hS_nn, hli_lt, hU_nn, hU_lt, hγ_pos, hγ_lt1]
      · have hj_ne : j ≠ sweepCoord hd1 k := fun h => hjk (by rw [h, hsc_val])
        have hcoord : st (k + 1) hk1 j = st k (by omega) j := by
          rw [heq_st]; unfold refreshStep; rw [Function.update_of_ne hj_ne]
        rw [hcoord]
        exact ih (by omega) j (by omega)
  -- Key arithmetic margin: 5 * d * γ ≤ 1 - t
  have h5dγ_le : 5 * (d : ℝ) * γ ≤ 1 - t := by
    rw [hγ_eq, ht_eq]
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith only [hdR]
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith only [hdR]
    have h1 : 1 - (1 - 1 / (16 * (d : ℝ))) = 1 / (16 * (d : ℝ)) := by ring
    rw [h1]
    have h2 : 5 * (d : ℝ) * (1 / (128 * (d : ℝ) * ((d : ℝ) + 1))) =
        5 / (128 * ((d : ℝ) + 1)) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hdR]
  -- Sweep 2 invariant: for 0 ≤ r ≤ d, at step d + r:
  -- j < r has z_j ≤ lam_j * st j ≤ z_j + 5 γ, and j ≥ r has lam_j * st j < γ
  have hsweep2 : ∀ (r : ℕ) (hrd : r ≤ d),
      (∀ j : Fin d, j.1 < r →
        z j ≤ lam j * (st (d + r) (by omega) j : ℝ) ∧
        lam j * (st (d + r) (by omega) j : ℝ) ≤ z j + 5 * γ) ∧
      (∀ j : Fin d, r ≤ j.1 →
        lam j * (st (d + r) (by omega) j : ℝ) < γ) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ hj => by omega, fun j _ => ?_⟩
      simpa using hsweep1 d (le_refl d) j j.2
    | succ r ih =>
      intro hrd
      have hrd_lt : r < d := by omega
      rcases ih (by omega) with ⟨hdone, hrem⟩
      have hk1 : (d + r) + 1 ≤ 2 * d := by omega
      rcases hst_step (d + r) hk1 with ⟨heq_st, hreq, hu_lt⟩
      let ir : Fin d := ⟨r, hrd_lt⟩
      have hsc_ir : sweepCoord hd1 (d + r) = ir := by
        apply Fin.ext
        dsimp only [sweepCoord, ir]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrd_lt]
      -- Bound capacity C_{ir}(st (d + r)) ≥ z ir + 5 * γ
      have hcap_ge : z ir + 5 * γ ≤ normCap lam ir (st (d + r) (by omega)) := by
        have hpt : ∀ j ∈ Finset.univ.erase ir,
            lam j * ((Function.update (st (d + r) (by omega)) ir 0 j : ℕ) : ℝ) ≤ z j + 5 * γ := by
          intro j hj
          have hj_ne : j ≠ ir := Finset.ne_of_mem_erase hj
          rw [Function.update_of_ne hj_ne]
          by_cases hjlt : j.1 < r
          · exact (hdone j hjlt).2
          · have hjge : r ≤ j.1 := by omega
            have hltγ := hrem j hjge
            have hzj := hz_nn j
            linarith only [hltγ, hzj, hγ_pos]
        have hsum_er : weightR lam (Function.update (st (d + r) (by omega)) ir 0) ≤
            (∑ j : Fin d, z j) - z ir + ((d : ℝ) - 1) * (5 * γ) := by
          unfold weightR
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ir)]
          simp only [Function.update_self, Nat.cast_zero, mul_zero, zero_add]
          calc ∑ j ∈ Finset.univ.erase ir,
                lam j * ((Function.update (st (d + r) (by omega)) ir 0 j : ℕ) : ℝ)
              ≤ ∑ j ∈ Finset.univ.erase ir, (z j + 5 * γ) := Finset.sum_le_sum hpt
            _ = (∑ j ∈ Finset.univ.erase ir, z j) + ((d : ℝ) - 1) * (5 * γ) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_erase_of_mem (Finset.mem_univ ir), Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
            _ = (∑ j : Fin d, z j) - z ir + ((d : ℝ) - 1) * (5 * γ) := by
                  have := Finset.add_sum_erase Finset.univ z (Finset.mem_univ ir)
                  linarith only [this]
        unfold normCap
        nlinarith only [hsum_er, hz_sum, h5dγ_le]
      -- Slack at step d + r is ≤ γ because (x0, u) ∉ BadSlack
      have hslk_le_γ : normSlack B lam ir (st (d + r) (by omega)) ≤ γ := by
        by_contra hgt
        push Not at hgt
        apply hwin_notbad
        refine Finset.mem_biUnion.mpr ⟨ir, Finset.mem_univ ir, ?_⟩
        refine Finset.mem_filter.mpr ⟨hwin_Om, ?_⟩
        exact hgt
      -- Apply rounding + interval request on coordinate ir
      have hnot_lt_d : ¬ d + r < d := by omega
      dsimp only [stepReq] at hreq
      simp only [hnot_lt_d, ↓reduceIte, hsc_ir, hcap_ge] at hreq
      have hC_pos : 0 < normCap lam ir (st (d + r) (by omega)) := by
        have := hz_nn ir; linarith only [hcap_ge, this, hγ_pos]
      have hUC_lb : z ir + 2 * γ ≤
          ((u ⟨d + r, hk1⟩ : ℝ) / (Nu : ℝ)) * normCap lam ir (st (d + r) (by omega)) :=
        (div_le_iff₀ hC_pos).mp hreq.1
      have hUC_ub : ((u ⟨d + r, hk1⟩ : ℝ) / (Nu : ℝ)) *
          normCap lam ir (st (d + r) (by omega)) ≤ z ir + 3 * γ :=
        (le_div_iff₀ hC_pos).mp hreq.2
      rcases refreshStep_rounding hB hlam_pos hB_ub hNu_pos ir (hdvd ir)
        (hst_B (d + r) (by omega)) hu_lt with ⟨_, hrnd_lb, hrnd_ub⟩
      have hhir_lt : lam ir < γ := hlam_lt ir
      have hst_congr : ∀ {k1 k2 : ℕ} (h1 : k1 ≤ 2 * d) (h2 : k2 ≤ 2 * d),
          k1 = k2 → st k1 h1 = st k2 h2 := by
        intro k1 k2 h1 h2 hk; subst hk; rfl
      have hst_eq' : st (d + (r + 1)) (by omega) =
          refreshStep B Nu ir (st (d + r) (by omega)) (u ⟨d + r, hk1⟩) := by
        rw [hst_congr (by omega) hk1 (by omega : d + (r + 1) = (d + r) + 1), heq_st, hsc_ir]
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · by_cases hjr : j.1 = r
        · have hj_eq : j = ir := Fin.ext hjr
          subst hj_eq
          rw [hst_eq']
          exact ⟨by linarith only [hrnd_lb, hUC_lb, hhir_lt, hslk_le_γ],
                 by linarith only [hrnd_ub, hUC_ub, hhir_lt, hγ_pos]⟩
        · have hj_ne : j ≠ ir := fun h => hjr (congrArg Fin.val h)
          have hcoord : st (d + (r + 1)) (by omega) j = st (d + r) (by omega) j := by
            rw [hst_eq']; unfold refreshStep; rw [Function.update_of_ne hj_ne]
          rw [hcoord]
          exact hdone j (by omega)
      · have hj_ne : j ≠ ir := by
          intro h
          have hval : j.1 = r := congrArg Fin.val h
          omega
        have hcoord : st (d + (r + 1)) (by omega) j = st (d + r) (by omega) j := by
          rw [hst_eq']; unfold refreshStep; rw [Function.update_of_ne hj_ne]
        rw [hcoord]
        exact hrem j (by omega)
  -- Conclude at r = d: x* = st (d + d) ∈ B dominates y coordinatewise
  have hfinal := (hsweep2 d (le_refl d)).1
  let xstar := st (d + d) (by omega)
  have hxstar_B : xstar ∈ B := hst_B (d + d) (by omega)
  refine hB.2 xstar hxstar_B y (fun j => ?_)
  have hdom := (hfinal j j.2).1
  dsimp only [z] at hdom
  have hlj : 0 < lam j := hlam_pos j
  have hleR : (y j : ℝ) ≤ (xstar j : ℝ) := by
    change lam j * (y j : ℝ) ≤ lam j * (xstar j : ℝ) at hdom
    nlinarith only [hdom, hlj]
  exact_mod_cast hleR

/-
## Section 4.3: Signed-Bipyramid Binomial Packing Contradiction and `η ≥ δ_d`
-/

theorem pow_le_factorial_mul_choose_sub {n k c : ℕ} (hkc : k ≤ c) :
    (n - c) ^ k ≤ k.factorial * n.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.descFactorial_succ]
    refine Nat.mul_le_mul (by omega) (ih (by omega))

theorem factorial_mul_choose_add_le_pow (u d : ℕ) :
    d.factorial * (u + d).choose d ≤ (u + d) ^ d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have hgen : ∀ k : ℕ, (u + d).descFactorial k ≤ (u + d) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih
  exact hgen d

theorem sum_choose_card_eq_centralBinom (d : ℕ) :
    ∑ S : Finset (Fin d), d.choose S.card = (2 * d).choose d := by
  have huniv : (Finset.range (d + 1)).biUnion
      (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin d))) = Finset.univ := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_univ, iff_true]
    have hle : S.card ≤ d := by
      simpa using Finset.card_le_univ S
    exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
      (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin d))) := by
    intro j1 _ j2 _ hne
    change Disjoint (Finset.powersetCard j1 (Finset.univ : Finset (Fin d)))
      (Finset.powersetCard j2 (Finset.univ : Finset (Fin d)))
    rw [Finset.disjoint_left]
    intro S h1 h2
    have hc1 := (Finset.mem_powersetCard.mp h1).2
    have hc2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (hc1.symm.trans hc2)
  rw [← huniv, Finset.sum_biUnion hdisj]
  have hinner : ∀ j ∈ Finset.range (d + 1),
      ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin d)), d.choose S.card =
        d.choose j * d.choose j := by
    intro j _
    have hcongr : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin d)),
        d.choose S.card = d.choose j :=
      fun S hS => congrArg d.choose (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner]
  have h2d : 2 * d = d + d := by ring
  rw [h2d, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.choose_symm hj_le]

/-- Discrete signed bipyramid `K^ℤ_H = {k : Fin d → ℤ | ∑ k_i^+ ≤ H ∧ ∑ k_i^- ≤ H}`. -/
def signedBipyramid (d H : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(H : ℤ)) (H : ℤ))).filter
    (fun k => (∑ i : Fin d, (k i).toNat ≤ H) ∧ (∑ i : Fin d, (-k i).toNat ≤ H))

theorem mem_signedBipyramid {d H : ℕ} {k : Fin d → ℤ} :
    k ∈ signedBipyramid d H ↔
      (∑ i : Fin d, (k i).toNat ≤ H) ∧ (∑ i : Fin d, (-k i).toNat ≤ H) := by
  unfold signedBipyramid
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hpos, hneg⟩
    refine ⟨fun i => ?_, hpos, hneg⟩
    have hi_pos : (k i).toNat ≤ H :=
      le_trans (Finset.single_le_sum (f := fun j : Fin d => (k j).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hpos
    have hi_neg : (-k i).toNat ≤ H :=
      le_trans (Finset.single_le_sum (f := fun j : Fin d => (-k j).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hneg
    omega

/-- Signed-bipyramid binomial lower bound:
`binom(2 d, d) * (H - d)^d ≤ d! * |signedBipyramid d H|` whenever `d ≤ H`. -/
theorem centralBinom_mul_pow_le_factorial_mul_card_signedBipyramid {d H : ℕ} (hdH : d ≤ H) :
    (2 * d).choose d * (H - d) ^ d ≤ d.factorial * (signedBipyramid d H).card := by
  let mkVec : ∀ (S : Finset (Fin d)),
      ((Fin S.card → ℕ) × (Fin Sᶜ.card → ℕ)) → (Fin d → ℤ) :=
    fun S p i =>
      if hi : i ∈ S then
        -(((p.1 (S.equivFin ⟨i, hi⟩) : ℕ) : ℤ) + 1)
      else
        ((p.2 (Sᶜ.equivFin ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ) : ℤ)
  let fib : Finset (Fin d) → Finset (Fin d → ℤ) := fun S =>
    (simplex S.card (H - S.card) ×ˢ simplex Sᶜ.card H).image (mkVec S)
  have hnegSupp : ∀ (S : Finset (Fin d)) (p : (Fin S.card → ℕ) × (Fin Sᶜ.card → ℕ)),
      Finset.univ.filter (fun i : Fin d => mkVec S p i < 0) = S := by
    intro S p
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkVec]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact iff_of_true (by omega) trivial
    · simp only [hi, ↓reduceDIte]
      exact iff_of_false (by omega) not_false
  have hfib_sub : (Finset.univ : Finset (Finset (Fin d))).biUnion fib ⊆ signedBipyramid d H := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨S, _, hkS⟩
    rcases Finset.mem_image.mp hkS with ⟨⟨u, w⟩, huw, rfl⟩
    rcases Finset.mem_product.mp huw with ⟨hu, hw⟩
    have hu_sum : ∑ t : Fin S.card, u t ≤ H - S.card := mem_simplex_iff.mp hu
    have hw_sum : ∑ t : Fin Sᶜ.card, w t ≤ H := mem_simplex_iff.mp hw
    have hS_le_d : S.card ≤ d := by simpa using Finset.card_le_univ S
    rw [mem_signedBipyramid]
    constructor
    · rw [← Finset.sum_add_sum_compl S]
      have hS0 : ∑ i ∈ S, (mkVec S (u, w) i).toNat = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        dsimp only [mkVec]; simp only [hi, ↓reduceDIte]; omega
      have hSc : ∑ i ∈ Sᶜ, (mkVec S (u, w) i).toNat = ∑ t : Fin Sᶜ.card, w t := by
        rw [← Finset.sum_coe_sort Sᶜ]
        refine Fintype.sum_equiv Sᶜ.equivFin _ _ (fun x => ?_)
        have hx_not : x.1 ∉ S := Finset.mem_compl.mp x.2
        dsimp only [mkVec]
        simp only [hx_not, ↓reduceDIte]
        have hsub : (⟨x.1, Finset.mem_compl.mpr hx_not⟩ : {i // i ∈ Sᶜ}) = x := Subtype.ext rfl
        rw [hsub]
        omega
      rw [hS0, zero_add, hSc]
      exact hw_sum
    · rw [← Finset.sum_add_sum_compl S]
      have hSc0 : ∑ i ∈ Sᶜ, (-mkVec S (u, w) i).toNat = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hi_not : i ∉ S := Finset.mem_compl.mp hi
        dsimp only [mkVec]; simp only [hi_not, ↓reduceDIte]; omega
      have hS1 : ∑ i ∈ S, (-mkVec S (u, w) i).toNat = (∑ t : Fin S.card, u t) + S.card := by
        have h1 : ∑ i ∈ S, (-mkVec S (u, w) i).toNat =
            ∑ t : Fin S.card, (u t + 1) := by
          rw [← Finset.sum_coe_sort S]
          refine Fintype.sum_equiv S.equivFin _ _ (fun x => ?_)
          have hx_in : x.1 ∈ S := x.2
          dsimp only [mkVec]
          simp only [hx_in, ↓reduceDIte]
          have hsub : (⟨x.1, hx_in⟩ : {i // i ∈ S}) = x := Subtype.ext rfl
          rw [hsub]
          omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hS1, hSc0, add_zero]
      omega
  have hfib_disj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Finset (Fin d))) : Set (Finset (Fin d))) fib := by
    intro S1 _ S2 _ hne
    change Disjoint (fib S1) (fib S2)
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨p1, _, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨p2, _, heq⟩
    apply hne
    rw [← hnegSupp S1 p1, ← heq, hnegSupp S2 p2]
  have hfib_inj : ∀ S : Finset (Fin d),
      Set.InjOn (mkVec S)
        ((simplex S.card (H - S.card) ×ˢ simplex Sᶜ.card H : Finset _) : Set _) := by
    intro S ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ heq
    have hu_eq : u1 = u2 := by
      funext t
      let x := S.equivFin.symm t
      have hx : x.1 ∈ S := x.2
      have hval := congrFun heq x.1
      dsimp only [mkVec] at hval
      simp only [hx, ↓reduceDIte] at hval
      have hsub : (⟨x.1, hx⟩ : {i // i ∈ S}) = x := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply] at hval
      omega
    have hw_eq : w1 = w2 := by
      funext t
      let x := Sᶜ.equivFin.symm t
      have hx_not : x.1 ∉ S := Finset.mem_compl.mp x.2
      have hval := congrFun heq x.1
      dsimp only [mkVec] at hval
      simp only [hx_not, ↓reduceDIte] at hval
      have hsub : (⟨x.1, Finset.mem_compl.mpr hx_not⟩ : {i // i ∈ Sᶜ}) = x := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply] at hval
      omega
    exact Prod.ext hu_eq hw_eq
  have hterm_le : ∀ S : Finset (Fin d),
      d.choose S.card * (H - d) ^ d ≤ d.factorial * (fib S).card := by
    intro S
    set j := S.card
    have hj_le : j ≤ d := by simpa [j] using Finset.card_le_univ S
    have hSc_card : Sᶜ.card = d - j := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hfib_c : (fib S).card = H.choose j * (H + (d - j)).choose (d - j) := by
      dsimp only [fib]
      rw [Finset.card_image_of_injOn (hfib_inj S), Finset.card_product,
        card_simplex, card_simplex, hSc_card]
      have hHj : H - j + j = H := by omega
      rw [hHj]
    have hfact_split : d.factorial = d.choose j * j.factorial * (d - j).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hj_le).symm
    have h1 : (H - d) ^ j ≤ j.factorial * H.choose j :=
      pow_le_factorial_mul_choose_sub hj_le
    have h2 : (H - d) ^ (d - j) ≤ (d - j).factorial * (H + (d - j)).choose (d - j) := by
      have hsub_eq : (H + (d - j)) - (2 * d - j) = H - d := by omega
      rw [← hsub_eq]
      exact pow_le_factorial_mul_choose_sub (by omega)
    have hpow_split : (H - d) ^ d = (H - d) ^ j * (H - d) ^ (d - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    calc d.choose j * (H - d) ^ d
        = d.choose j * ((H - d) ^ j * (H - d) ^ (d - j)) := by rw [hpow_split]
      _ ≤ d.choose j * ((j.factorial * H.choose j) *
            ((d - j).factorial * (H + (d - j)).choose (d - j))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = (d.choose j * j.factorial * (d - j).factorial) *
            (H.choose j * (H + (d - j)).choose (d - j)) := by ring
      _ = d.factorial * (fib S).card := by rw [← hfact_split, ← hfib_c]
  calc (2 * d).choose d * (H - d) ^ d
      = (∑ S : Finset (Fin d), d.choose S.card) * (H - d) ^ d := by
          rw [sum_choose_card_eq_centralBinom]
    _ = ∑ S : Finset (Fin d), d.choose S.card * (H - d) ^ d := Finset.sum_mul _ _ _
    _ ≤ ∑ S : Finset (Fin d), d.factorial * (fib S).card :=
          Finset.sum_le_sum (fun S _ => hterm_le S)
    _ = d.factorial * ∑ S : Finset (Fin d), (fib S).card := (Finset.mul_sum _ _ _).symm
    _ = d.factorial * ((Finset.univ : Finset (Finset (Fin d))).biUnion fib).card := by
          rw [Finset.card_biUnion hfib_disj]
    _ ≤ d.factorial * (signedBipyramid d H).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hfib_sub)

theorem centralBinom_div_two_pow_ge {d : ℕ} (hd : 2 ≤ d) :
    (3 : ℚ) / 2 ≤ ((2 * d).choose d : ℚ) / (2 : ℚ) ^ d := by
  have hnat : ∀ n : ℕ, 2 ≤ n → 3 * 2 ^ (n - 1) ≤ (2 * n).choose n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    clear hn
    induction m with
    | zero => decide
    | succ m ih =>
      have hstep : 2 * (2 * (m + 2)).choose (m + 2) ≤ (2 * (m + 3)).choose (m + 3) := by
        have htop : 2 * (m + 3) = (2 * (m + 2) + 1) + 1 := by omega
        have hbot : m + 3 = (m + 2) + 1 := by omega
        have hm2 : m + 2 = (m + 1) + 1 := by omega
        rw [htop, hbot, Nat.choose_succ_succ]
        have hL : (2 * (m + 2) + 1).choose (m + 2) =
            (2 * (m + 2)).choose (m + 1) + (2 * (m + 2)).choose (m + 2) := by
          conv_lhs => rw [hm2, Nat.choose_succ_succ, ← hm2]
        have hR : (2 * (m + 2) + 1).choose ((m + 2) + 1) =
            (2 * (m + 2)).choose (m + 2) + (2 * (m + 2)).choose ((m + 2) + 1) :=
          Nat.choose_succ_succ _ _
        rw [hL, hR]
        omega
      have hexp : m + 3 - 1 = (m + 2 - 1) + 1 := by omega
      rw [hexp, pow_succ]
      calc 3 * (2 ^ (m + 2 - 1) * 2)
          = 2 * (3 * 2 ^ (m + 2 - 1)) := by ring
        _ ≤ 2 * (2 * (m + 2)).choose (m + 2) := Nat.mul_le_mul_left 2 ih
        _ ≤ (2 * (m + 3)).choose (m + 3) := hstep
  have hcast : (3 : ℚ) * (2 : ℚ) ^ (d - 1) ≤ ((2 * d).choose d : ℚ) := by
    exact_mod_cast hnat d hd
  have hpow : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, pow_succ']
  rw [div_le_div_iff₀ (by norm_num) (by positivity), hpow]
  linarith only [hcast]

theorem one_sub_pow_ge_one_sub_mul {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℚ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := one_sub_pow_ge_one_sub_mul hx0 hx1 k
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hprod : (1 - (k : ℚ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith only [hx1])
      have hkx : 0 ≤ (k : ℚ) * (x * x) := by positivity
      nlinarith only [hprod, hkx]

theorem telescoping_upper_pow {d : ℕ} (hd : 2 ≤ d) :
    (1 + 1 / (128 * ((d : ℚ) + 1))) ^ d ≤ 128 / 127 := by
  set Mq : ℚ := 128 * ((d : ℚ) + 1)
  have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hMq_pos : 0 < Mq := by dsimp only [Mq]; linarith only [hdQ]
  have hgen : ∀ k : ℕ, k ≤ d → (1 + 1 / Mq) ^ k ≤ Mq / (Mq - (k : ℚ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [ne_of_gt hMq_pos]
    | succ k ih =>
      intro hkd
      have hkQ : (k : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : k < d)
      have hden1 : 0 < Mq - (k : ℚ) := by dsimp only [Mq]; linarith only [hdQ, hkQ]
      have hden2 : 0 < Mq - ((k : ℚ) + 1) := by dsimp only [Mq]; linarith only [hdQ, hkQ]
      have hstep1 : 1 + 1 / Mq ≤ (Mq - (k : ℚ)) / (Mq - ((k : ℚ) + 1)) := by
        have h1 : 1 + 1 / Mq = (Mq + 1) / Mq := by field_simp [ne_of_gt hMq_pos]
        rw [h1, div_le_div_iff₀ hMq_pos hden2]
        have hnn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        nlinarith only [hnn]
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      calc (1 + 1 / Mq) ^ k * (1 + 1 / Mq)
          ≤ (Mq / (Mq - (k : ℚ))) * ((Mq - (k : ℚ)) / (Mq - ((k : ℚ) + 1))) :=
              mul_le_mul (ih (by omega)) hstep1 (by positivity) (by positivity)
        _ = Mq / (Mq - ((k : ℚ) + 1)) := by
              field_simp [ne_of_gt hden1, ne_of_gt hden2]
  have h_at_d := hgen d (le_refl d)
  refine le_trans h_at_d ?_
  have hden_d : 0 < Mq - (d : ℚ) := by dsimp only [Mq]; linarith only [hdQ]
  rw [div_le_div_iff₀ hden_d (by norm_num)]
  dsimp only [Mq]
  linarith only [hdQ]

/-- **Sub-lemma 4.3** (Residue injectivity contradicts the inner mesh simplex `t_d Δ`):
If `d ≥ 2`, `|B| = m > 0`, `g : Fin d → ℕ_{>0}`, `β > 0`, `w_g ≤ β` on `B`,
`λ_i = g_i / β < γ_d` for all `i`, `x ↦ w_g(x) mod m` is injective on `B`, and every
`y : Fin d → ℕ` with `w_λ(y) ≤ t_d` belongs to `B`, we obtain a contradiction. -/
theorem no_mesh_simplex_residue_sdr {d m β : ℕ} (hd : 2 ≤ d) (hm_pos : 0 < m) (hβ_pos : 0 < β)
    {B : Finset (Fin d → ℕ)} (hcard : B.card = m)
    {g : Fin d → ℕ} (hg_pos : ∀ i : Fin d, 0 < g i)
    (hB_ub : ∀ x ∈ B, weightN g x ≤ β)
    (hres_inj : Set.InjOn (fun x => weightN g x % m) (B : Set (Fin d → ℕ)))
    (hlam_lt : ∀ i : Fin d, ((g i : ℝ) / (β : ℝ)) < (wilfGamma d : ℝ))
    (hmesh_in : ∀ y : Fin d → ℕ,
      weightR (fun i => (g i : ℝ) / (β : ℝ)) y ≤ (wilfT d : ℝ) → y ∈ B) :
    False := by
  -- Integer scaling parameters:
  -- N = 131072 * d * (d + 1) * β, A_i = 131072 * d * (d + 1) * g_i
  let S0 : ℕ := 131072 * d * (d + 1)
  have hS0_pos : 0 < S0 := by dsimp only [S0]; positivity
  let N : ℕ := S0 * β
  have hN_pos : 0 < N := Nat.mul_pos hS0_pos hβ_pos
  let A : Fin d → ℕ := fun i => S0 * g i
  have hA_pos : ∀ i : Fin d, 0 < A i := fun i => Nat.mul_pos hS0_pos (hg_pos i)
  have hA_lt : ∀ i : Fin d, A i < 1024 * β := by
    intro i
    have hli := hlam_lt i
    have hγ_eq : (wilfGamma d : ℝ) = 1 / (128 * (d : ℝ) * ((d : ℝ) + 1)) := by
      dsimp only [wilfGamma]; push_cast; rfl
    rw [hγ_eq, div_lt_div_iff₀ (Nat.cast_pos.mpr hβ_pos) (by positivity)] at hli
    have hnat1 : 128 * d * (d + 1) * g i < β := by
      have hR : ((128 * d * (d + 1) * g i : ℕ) : ℝ) < (β : ℝ) := by
        push_cast; linarith only [hli]
      exact_mod_cast hR
    have hmul := Nat.mul_lt_mul_of_pos_left hnat1 (by decide : 0 < 1024)
    have hAi_eq : 1024 * (128 * d * (d + 1) * g i) = A i := by dsimp only [A, S0]; ring
    omega
  -- Signed bipyramid integer half-height H_s = N * (t_d - 2 d γ_d) / 2
  have hsub_ok : 4096 * (d + 1) + 1024 * d ≤ 65536 * d * (d + 1) := by
    nlinarith only [hd]
  let Hs : ℕ := (65536 * d * (d + 1) - (4096 * (d + 1) + 1024 * d)) * β
  have hd_le_Hs : d ≤ Hs := by
    have h0 : d + (4096 * (d + 1) + 1024 * d) ≤ 65536 * d * (d + 1) := by
      nlinarith only [hd]
    have h1 : d ≤ 65536 * d * (d + 1) - (4096 * (d + 1) + 1024 * d) := by omega
    calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ (65536 * d * (d + 1) - (4096 * (d + 1) + 1024 * d)) * β :=
          Nat.mul_le_mul h1 hβ_pos
  have hNt_eq : 2 * (Hs + 1024 * d * β) = (131072 * d * (d + 1) - 8192 * (d + 1)) * β := by
    dsimp only [Hs]
    have hP : 4096 * (d + 1) + 1024 * d ≤ 65536 * (d * (d + 1)) := by nlinarith only [hd]
    have h1 : 2 * ((65536 * (d * (d + 1)) - (4096 * (d + 1) + 1024 * d)) + 1024 * d) =
        131072 * (d * (d + 1)) - 8192 * (d + 1) := by omega
    have h2 : 65536 * d * (d + 1) = 65536 * (d * (d + 1)) := by ring
    have h3 : 131072 * d * (d + 1) = 131072 * (d * (d + 1)) := by ring
    rw [h2, h3]
    calc 2 * ((65536 * (d * (d + 1)) - (4096 * (d + 1) + 1024 * d)) * β + 1024 * d * β)
        = 2 * ((65536 * (d * (d + 1)) - (4096 * (d + 1) + 1024 * d)) + 1024 * d) * β := by ring
      _ = (131072 * (d * (d + 1)) - 8192 * (d + 1)) * β := by rw [h1]
  have hmesh_nat : ∀ y : Fin d → ℕ,
      ∑ i : Fin d, A i * y i ≤ 2 * (Hs + 1024 * d * β) → y ∈ B := by
    intro y hy
    apply hmesh_in y
    have hyR : ((∑ i : Fin d, A i * y i : ℕ) : ℝ) ≤
        (((131072 * d * (d + 1) - 8192 * (d + 1)) * β : ℕ) : ℝ) := by
      rw [← hNt_eq]; exact_mod_cast hy
    have hsub2 : 8192 * (d + 1) ≤ 131072 * d * (d + 1) := by nlinarith only [hd]
    have hLHS : ((∑ i : Fin d, A i * y i : ℕ) : ℝ) =
        (N : ℝ) * weightR (fun i => (g i : ℝ) / (β : ℝ)) y := by
      unfold weightR
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [A, N, S0]
      have hβ_ne : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hβ_ne]
    have hRHS : (((131072 * d * (d + 1) - 8192 * (d + 1)) * β : ℕ) : ℝ) =
        (N : ℝ) * (wilfT d : ℝ) := by
      dsimp only [N, S0, wilfT]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast [Nat.cast_sub hsub2]
      field_simp [hd_ne]
      ring
    rw [hLHS, hRHS] at hyR
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    nlinarith only [hyR, hNR_pos]
  -- Euclidean quotient/remainder decomposition of k ∈ signedBipyramid d Hs
  let KZ := signedBipyramid d Hs
  let quotVec : (Fin d → ℤ) → (Fin d → ℤ) := fun k i => k i / (A i : ℤ)
  have hquot_bounds : ∀ k ∈ KZ,
      (∑ i : Fin d, A i * (quotVec k i).toNat ≤ Hs + 1024 * d * β) ∧
      (∑ i : Fin d, A i * (-quotVec k i).toNat ≤ Hs + 1024 * d * β) := by
    intro k hk
    rcases mem_signedBipyramid.mp hk with ⟨hk_pos, hk_neg⟩
    have hpt : ∀ i : Fin d,
        A i * (quotVec k i).toNat ≤ (k i).toNat ∧
        A i * (-quotVec k i).toNat ≤ (-k i).toNat + 1024 * β := by
      intro i
      have hAiZ_pos : (0 : ℤ) < (A i : ℤ) := Int.natCast_pos.mpr (hA_pos i)
      have hdivmod : (A i : ℤ) * (k i / (A i : ℤ)) + k i % (A i : ℤ) = k i :=
        Int.mul_ediv_add_emod (k i) (A i : ℤ)
      have hrem0 : 0 ≤ k i % (A i : ℤ) := Int.emod_nonneg (k i) (ne_of_gt hAiZ_pos)
      have hrem1 : k i % (A i : ℤ) < (A i : ℤ) := Int.emod_lt_of_pos (k i) hAiZ_pos
      have hAlt := hA_lt i
      dsimp only [quotVec]
      set qi : ℤ := k i / (A i : ℤ)
      set ri : ℤ := k i % (A i : ℤ)
      constructor
      · by_cases hq0 : 0 ≤ qi
        · have hqi_eq : ((qi.toNat : ℕ) : ℤ) = qi := Int.toNat_of_nonneg hq0
          have hki0 : 0 ≤ k i := by
            have : 0 ≤ (A i : ℤ) * qi := mul_nonneg (le_of_lt hAiZ_pos) hq0
            omega
          have hki_eq : (((k i).toNat : ℕ) : ℤ) = k i := Int.toNat_of_nonneg hki0
          have hZ : ((A i * qi.toNat : ℕ) : ℤ) ≤ ((k i).toNat : ℤ) := by
            push_cast; rw [hqi_eq, hki_eq]; omega
          exact_mod_cast hZ
        · have hqi_zero : qi.toNat = 0 := by omega
          rw [hqi_zero, mul_zero]; exact Nat.zero_le _
      · by_cases hq0 : qi < 0
        · have hmqi : (((-qi).toNat : ℕ) : ℤ) = -qi := Int.toNat_of_nonneg (by omega)
          have hmk_le : -k i ≤ (((-k i).toNat : ℕ) : ℤ) := by omega
          have hZ : ((A i * (-qi).toNat : ℕ) : ℤ) ≤ (((-k i).toNat + 1024 * β : ℕ) : ℤ) := by
            push_cast
            rw [hmqi]
            have h1 : (A i : ℤ) * (-qi) = -k i + ri := by linarith only [hdivmod]
            have hAltZ : (A i : ℤ) < 1024 * (β : ℤ) := by exact_mod_cast hAlt
            linarith only [h1, hmk_le, hrem1, hAltZ]
          exact_mod_cast hZ
        · have hmqi_zero : (-qi).toNat = 0 := by omega
          rw [hmqi_zero, mul_zero]; exact Nat.zero_le _
    constructor
    · calc ∑ i : Fin d, A i * (quotVec k i).toNat
          ≤ ∑ i : Fin d, (k i).toNat := Finset.sum_le_sum (fun i _ => (hpt i).1)
        _ ≤ Hs := hk_pos
        _ ≤ Hs + 1024 * d * β := Nat.le_add_right _ _
    · calc ∑ i : Fin d, A i * (-quotVec k i).toNat
          ≤ ∑ i : Fin d, ((-k i).toNat + 1024 * β) := Finset.sum_le_sum (fun i _ => (hpt i).2)
        _ = (∑ i : Fin d, (-k i).toNat) + 1024 * d * β := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
              ring
        _ ≤ Hs + 1024 * d * β := Nat.add_le_add_right hk_neg _
  -- Quotient vectors inject into ZMod m (`|Qset| ≤ m`)
  have : NeZero m := ⟨ne_of_gt hm_pos⟩
  let Qset : Finset (Fin d → ℤ) := KZ.image quotVec
  let phiZ : (Fin d → ℤ) → ZMod m :=
    fun q => ∑ i : Fin d, (g i : ZMod m) * (q i : ZMod m)
  have hphi_inj : Set.InjOn phiZ (Qset : Set (Fin d → ℤ)) := by
    intro q1 hq1 q2 hq2 hphi
    rcases Finset.mem_image.mp hq1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨k2, hk2, rfl⟩
    let yPos : Fin d → ℕ := fun i => (quotVec k1 i - quotVec k2 i).toNat
    let yNeg : Fin d → ℕ := fun i => (quotVec k2 i - quotVec k1 i).toNat
    have hyPos_B : yPos ∈ B := by
      apply hmesh_nat yPos
      calc ∑ i : Fin d, A i * yPos i
          ≤ ∑ i : Fin d, (A i * (quotVec k1 i).toNat + A i * (-quotVec k2 i).toNat) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hle : yPos i ≤ (quotVec k1 i).toNat + (-quotVec k2 i).toNat := by
                dsimp only [yPos]; omega
              calc A i * yPos i ≤ A i * ((quotVec k1 i).toNat + (-quotVec k2 i).toNat) :=
                    Nat.mul_le_mul_left _ hle
                _ = A i * (quotVec k1 i).toNat + A i * (-quotVec k2 i).toNat := Nat.mul_add _ _ _
        _ = (∑ i : Fin d, A i * (quotVec k1 i).toNat) +
              (∑ i : Fin d, A i * (-quotVec k2 i).toNat) := Finset.sum_add_distrib
        _ ≤ (Hs + 1024 * d * β) + (Hs + 1024 * d * β) :=
              Nat.add_le_add (hquot_bounds k1 hk1).1 (hquot_bounds k2 hk2).2
        _ = 2 * (Hs + 1024 * d * β) := by ring
    have hyNeg_B : yNeg ∈ B := by
      apply hmesh_nat yNeg
      calc ∑ i : Fin d, A i * yNeg i
          ≤ ∑ i : Fin d, (A i * (quotVec k2 i).toNat + A i * (-quotVec k1 i).toNat) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hle : yNeg i ≤ (quotVec k2 i).toNat + (-quotVec k1 i).toNat := by
                dsimp only [yNeg]; omega
              calc A i * yNeg i ≤ A i * ((quotVec k2 i).toNat + (-quotVec k1 i).toNat) :=
                    Nat.mul_le_mul_left _ hle
                _ = A i * (quotVec k2 i).toNat + A i * (-quotVec k1 i).toNat := Nat.mul_add _ _ _
        _ = (∑ i : Fin d, A i * (quotVec k2 i).toNat) +
              (∑ i : Fin d, A i * (-quotVec k1 i).toNat) := Finset.sum_add_distrib
        _ ≤ (Hs + 1024 * d * β) + (Hs + 1024 * d * β) :=
              Nat.add_le_add (hquot_bounds k2 hk2).1 (hquot_bounds k1 hk1).2
        _ = 2 * (Hs + 1024 * d * β) := by ring
    have hdiff_ZMod : (weightN g yPos : ZMod m) = (weightN g yNeg : ZMod m) := by
      have h0 : phiZ (quotVec k1) - phiZ (quotVec k2) = 0 := sub_eq_zero.mpr hphi
      have h1 : phiZ (quotVec k1) - phiZ (quotVec k2) =
          (weightN g yPos : ZMod m) - (weightN g yNeg : ZMod m) := by
        dsimp only [phiZ, weightN]
        push_cast
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsplit : quotVec k1 i - quotVec k2 i = (yPos i : ℤ) - (yNeg i : ℤ) := by
          dsimp only [yPos, yNeg]; omega
        have hcastZ : (quotVec k1 i : ZMod m) - (quotVec k2 i : ZMod m) =
            (yPos i : ZMod m) - (yNeg i : ZMod m) := by
          have := congrArg (Int.cast : ℤ → ZMod m) hsplit
          push_cast at this
          exact this
        rw [← mul_sub, hcastZ]
        ring
      rw [h1] at h0
      exact sub_eq_zero.mp h0
    have hmod_eq : weightN g yPos % m = weightN g yNeg % m :=
      (ZMod.natCast_eq_natCast_iff' _ _ m).mp hdiff_ZMod
    have hy_eq : yPos = yNeg := hres_inj hyPos_B hyNeg_B hmod_eq
    funext i
    have hi_eq : yPos i = yNeg i := congrFun hy_eq i
    dsimp only [yPos, yNeg] at hi_eq
    omega
  have hQset_le_m : Qset.card ≤ m := by
    calc Qset.card
        = (Qset.image phiZ).card := (Finset.card_image_of_injOn hphi_inj).symm
      _ ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_le_univ _
      _ = m := by rw [Finset.card_univ, ZMod.card]
  -- Bound |KZ| ≤ m * ∏ i, A i
  let RemBox : Finset (Fin d → ℕ) := Fintype.piFinset (fun i : Fin d => Finset.range (A i))
  have hRemBox_card : RemBox.card = ∏ i : Fin d, A i := by
    dsimp only [RemBox]; rw [Fintype.card_piFinset]; simp
  let qrMap : (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℕ) :=
    fun k => (quotVec k, fun i => (k i % (A i : ℤ)).toNat)
  have hqr_mem : ∀ k ∈ KZ, qrMap k ∈ Qset ×ˢ RemBox := by
    intro k hk
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem quotVec hk, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    dsimp only [qrMap]
    have hAiZ_pos : (0 : ℤ) < (A i : ℤ) := Int.natCast_pos.mpr (hA_pos i)
    have h0 : 0 ≤ k i % (A i : ℤ) := Int.emod_nonneg (k i) (ne_of_gt hAiZ_pos)
    have h1 : k i % (A i : ℤ) < (A i : ℤ) := Int.emod_lt_of_pos (k i) hAiZ_pos
    omega
  have hqr_inj : Set.InjOn qrMap (KZ : Set (Fin d → ℤ)) := by
    intro k1 _ k2 _ heq
    have hq : quotVec k1 = quotVec k2 := congrArg Prod.fst heq
    have hr : (fun i => (k1 i % (A i : ℤ)).toNat) =
        (fun i => (k2 i % (A i : ℤ)).toNat) := congrArg Prod.snd heq
    funext i
    have hAiZ_pos : (0 : ℤ) < (A i : ℤ) := Int.natCast_pos.mpr (hA_pos i)
    have h1 := Int.mul_ediv_add_emod (k1 i) (A i : ℤ)
    have h2 := Int.mul_ediv_add_emod (k2 i) (A i : ℤ)
    have hqi : k1 i / (A i : ℤ) = k2 i / (A i : ℤ) := congrFun hq i
    have hri_nat : (k1 i % (A i : ℤ)).toNat = (k2 i % (A i : ℤ)).toNat := congrFun hr i
    have hr1_nn : 0 ≤ k1 i % (A i : ℤ) := Int.emod_nonneg (k1 i) (ne_of_gt hAiZ_pos)
    have hr2_nn : 0 ≤ k2 i % (A i : ℤ) := Int.emod_nonneg (k2 i) (ne_of_gt hAiZ_pos)
    have hri : k1 i % (A i : ℤ) = k2 i % (A i : ℤ) := by omega
    rw [← h1, ← h2, hqi, hri]
  have hKZ_le_mProd : KZ.card ≤ m * ∏ i : Fin d, A i := by
    calc KZ.card
        = (KZ.image qrMap).card := (Finset.card_image_of_injOn hqr_inj).symm
      _ ≤ (Qset ×ˢ RemBox).card := Finset.card_le_card (Finset.image_subset_iff.mpr hqr_mem)
      _ = Qset.card * RemBox.card := Finset.card_product _ _
      _ = Qset.card * ∏ i : Fin d, A i := by rw [hRemBox_card]
      _ ≤ m * ∏ i : Fin d, A i := Nat.mul_le_mul_right _ hQset_le_m
  -- Inject B ×ˢ RemBox into simplex d Us' where Us' + d = N + 1024 * d * β
  have hd_le_Nadd : d ≤ N + 1024 * d * β := by
    have : d ≤ 1024 * d * β := by
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ 1024 * d * β := by
            have h1 : d ≤ 1024 * d := by omega
            exact Nat.mul_le_mul h1 hβ_pos
    omega
  let Us' : ℕ := N + 1024 * d * β - d
  have hUs'_add : Us' + d = N + 1024 * d * β := Nat.sub_add_cancel hd_le_Nadd
  let packMap : (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ) :=
    fun p i => A i * p.1 i + p.2 i
  have hpack_mem : ∀ p ∈ B ×ˢ RemBox, packMap p ∈ simplex d Us' := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hb, hr⟩
    rw [mem_simplex_iff]
    have hAb : ∑ i : Fin d, A i * p.1 i ≤ N := by
      have h1 : ∑ i : Fin d, A i * p.1 i = S0 * weightN g p.1 := by
        unfold weightN
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [A]; ring
      rw [h1]
      exact Nat.mul_le_mul_left S0 (hB_ub p.1 hb)
    have hr_sum : (∑ i : Fin d, p.2 i) + d ≤ 1024 * d * β := by
      have h1 : (∑ i : Fin d, p.2 i) + d = ∑ i : Fin d, (p.2 i + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [h1]
      calc ∑ i : Fin d, (p.2 i + 1)
          ≤ ∑ _i : Fin d, (1024 * β) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hri_lt : p.2 i < A i :=
                Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) i)
              have hAi_lt := hA_lt i
              omega
        _ = 1024 * d * β := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hsum_add : (∑ i : Fin d, packMap p i) + d ≤ N + 1024 * d * β := by
      dsimp only [packMap]
      rw [Finset.sum_add_distrib]
      omega
    omega
  have hpack_inj : Set.InjOn packMap ((B ×ˢ RemBox : Finset _) : Set _) := by
    intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨_, hr1⟩
    rcases Finset.mem_product.mp hp2 with ⟨_, hr2⟩
    have hb_eq : p1.1 = p2.1 := by
      funext i
      have hi := congrFun heq i
      dsimp only [packMap] at hi
      have hr1_lt : p1.2 i < A i := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr1) i)
      have hr2_lt : p2.2 i < A i := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr2) i)
      rcases lt_trichotomy (p1.1 i) (p2.1 i) with hlt | h_eq | hgt
      · have hle1 : p1.1 i + 1 ≤ p2.1 i := hlt
        have hmul : A i * (p1.1 i + 1) ≤ A i * p2.1 i := Nat.mul_le_mul_left _ hle1
        linarith only [hi, hmul, hr1_lt]
      · exact h_eq
      · have hle1 : p2.1 i + 1 ≤ p1.1 i := hgt
        have hmul : A i * (p2.1 i + 1) ≤ A i * p1.1 i := Nat.mul_le_mul_left _ hle1
        linarith only [hi, hmul, hr2_lt]
    have hr_eq : p1.2 = p2.2 := by
      funext i
      have hi := congrFun heq i
      have hbi : p1.1 i = p2.1 i := congrFun hb_eq i
      dsimp only [packMap] at hi
      rw [hbi] at hi
      omega
    exact Prod.ext hb_eq hr_eq
  have hmProd_le_simplex : m * ∏ i : Fin d, A i ≤ (Us' + d).choose d := by
    rw [← hcard, ← hRemBox_card, ← Finset.card_product, ← card_simplex d Us',
      ← Finset.card_image_of_injOn hpack_inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hpack_mem)
  -- Combine lower and upper bounds on d! * |KZ|
  have hcomb_nat : (2 * d).choose d * (Hs - d) ^ d ≤ (N + 1024 * d * β) ^ d := by
    calc (2 * d).choose d * (Hs - d) ^ d
        ≤ d.factorial * KZ.card :=
            centralBinom_mul_pow_le_factorial_mul_card_signedBipyramid hd_le_Hs
      _ ≤ d.factorial * (m * ∏ i : Fin d, A i) := Nat.mul_le_mul_left _ hKZ_le_mProd
      _ ≤ d.factorial * (Us' + d).choose d := Nat.mul_le_mul_left _ hmProd_le_simplex
      _ ≤ (Us' + d) ^ d := factorial_mul_choose_add_le_pow Us' d
      _ = (N + 1024 * d * β) ^ d := by rw [hUs'_add]
  -- Rational contradiction: (3/2) * (117/128) = 351/256 ≤ 128/127
  have hNQ_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
  have hNd_pos : (0 : ℚ) < (N : ℚ) ^ d := pow_pos hNQ_pos d
  have hcomb_Q : (((2 * d).choose d : ℚ) / (2 : ℚ) ^ d) *
      ((2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d) ≤
      (((N : ℚ) + 1024 * (d : ℚ) * (β : ℚ)) / (N : ℚ)) ^ d := by
    have hcast : (((2 * d).choose d : ℚ) * ((Hs : ℚ) - (d : ℚ)) ^ d) ≤
        ((N : ℚ) + 1024 * (d : ℚ) * (β : ℚ)) ^ d := by
      have h1 : (((2 * d).choose d * (Hs - d) ^ d : ℕ) : ℚ) ≤
          (((N + 1024 * d * β) ^ d : ℕ) : ℚ) := by exact_mod_cast hcomb_nat
      push_cast [Nat.cast_sub hd_le_Hs] at h1
      exact h1
    have hLHS_eq : (((2 * d).choose d : ℚ) / (2 : ℚ) ^ d) *
        ((2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d) =
        (((2 * d).choose d : ℚ) * ((Hs : ℚ) - (d : ℚ)) ^ d) / (N : ℚ) ^ d := by
      rw [div_pow, mul_pow]
      have h2_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
      field_simp [h2_ne, ne_of_gt hNd_pos]
    rw [hLHS_eq, div_pow]
    exact div_le_div_of_nonneg_right hcast (le_of_lt hNd_pos)
  have hub_Q : (((N : ℚ) + 1024 * (d : ℚ) * (β : ℚ)) / (N : ℚ)) ^ d ≤ 128 / 127 := by
    have hratio : ((N : ℚ) + 1024 * (d : ℚ) * (β : ℚ)) / (N : ℚ) =
        1 + 1 / (128 * ((d : ℚ) + 1)) := by
      dsimp only [N, S0]
      push_cast
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd1_ne : (d : ℚ) + 1 ≠ 0 := by positivity
      have hβ_ne : (β : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd_ne, hd1_ne, hβ_ne]
      ring
    rw [hratio]
    exact telescoping_upper_pow hd
  have hbase_lb : 1 - 11 / (128 * (d : ℚ)) ≤ 2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ) := by
    have hd_posQ : (0 : ℚ) < 128 * (d : ℚ) := by positivity
    have h1 : 1 - 11 / (128 * (d : ℚ)) = (128 * (d : ℚ) - 11) / (128 * (d : ℚ)) := by
      field_simp [ne_of_gt hd_posQ]
    rw [h1, div_le_div_iff₀ hd_posQ hNQ_pos]
    have hHsQ : (Hs : ℚ) =
        (65536 * (d : ℚ) * ((d : ℚ) + 1) - (4096 * ((d : ℚ) + 1) + 1024 * (d : ℚ))) * (β : ℚ) := by
      dsimp only [Hs]
      push_cast [Nat.cast_sub hsub_ok]
      ring
    have hNQ_eq : (N : ℚ) = 131072 * (d : ℚ) * ((d : ℚ) + 1) * (β : ℚ) := by
      dsimp only [N, S0]; push_cast; ring
    rw [hHsQ, hNQ_eq]
    have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hβQ : (1 : ℚ) ≤ (β : ℚ) := by exact_mod_cast hβ_pos
    have hdiff_id :
        2 * ((65536 * (d : ℚ) * ((d : ℚ) + 1) -
              (4096 * ((d : ℚ) + 1) + 1024 * (d : ℚ))) * (β : ℚ) - (d : ℚ)) *
          (128 * (d : ℚ)) -
        (128 * (d : ℚ) - 11) * (131072 * (d : ℚ) * ((d : ℚ) + 1) * (β : ℚ)) =
        (128 * (d : ℚ)) * ((1024 * (d : ℚ) + 3072) * ((β : ℚ) - 1) +
          (1022 * (d : ℚ) + 3072)) := by ring
    have hpos_rhs : (0 : ℚ) ≤
        (128 * (d : ℚ)) * ((1024 * (d : ℚ) + 3072) * ((β : ℚ) - 1) +
          (1022 * (d : ℚ) + 3072)) := by
      refine mul_nonneg (le_of_lt hd_posQ) ?_
      have hβ1 : 0 ≤ (β : ℚ) - 1 := by linarith only [hβQ]
      have hcoeff : 0 ≤ 1024 * (d : ℚ) + 3072 := by linarith only [hdQ]
      have hconst : 0 ≤ 1022 * (d : ℚ) + 3072 := by linarith only [hdQ]
      nlinarith only [hβ1, hcoeff, hconst]
    linarith only [hdiff_id, hpos_rhs]
  have hpow_lb : (117 : ℚ) / 128 ≤ (2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d := by
    have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hx0 : (0 : ℚ) ≤ 11 / (128 * (d : ℚ)) := by positivity
    have hx1 : (11 : ℚ) / (128 * (d : ℚ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hdQ]
    have hbern := one_sub_pow_ge_one_sub_mul hx0 hx1 d
    have hd_cancel : 1 - (d : ℚ) * (11 / (128 * (d : ℚ))) = 117 / 128 := by
      have hd_ne : (d : ℚ) ≠ 0 := by linarith only [hdQ]
      field_simp [hd_ne]
      norm_num
    rw [hd_cancel] at hbern
    have hbase_nn : (0 : ℚ) ≤ 1 - 11 / (128 * (d : ℚ)) := by linarith only [hx1]
    exact le_trans hbern (pow_le_pow_left₀ hbase_nn hbase_lb d)
  have hcb_lb := centralBinom_div_two_pow_ge hd
  have hprod_lb : (351 : ℚ) / 256 ≤
      (((2 * d).choose d : ℚ) / (2 : ℚ) ^ d) *
      ((2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d) := by
    calc (351 : ℚ) / 256
        = ((3 : ℚ) / 2) * ((117 : ℚ) / 128) := by norm_num
      _ ≤ (((2 * d).choose d : ℚ) / (2 : ℚ) ^ d) *
            ((2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d) :=
          mul_le_mul hcb_lb hpow_lb (by norm_num) (by positivity)
  have habsurd : (351 : ℚ) / 256 ≤ 128 / 127 := le_trans hprod_lb (le_trans hcomb_Q hub_Q)
  norm_num at habsurd

/-- **Uniform Relative Deficit Theorem** on the Apéry lexicographic downset:
For every numerical semigroup `S` with `e(S) = d + 1 ≥ 3` (`d ≥ 2`) and `m(S) > e(S)`,
its relative Apéry downset defect `η(S) = H / (m(S) * β(S))` satisfies `δ_d ≤ η(S)`. -/
theorem apery_eta_ge_wilfDelta (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (hd : 2 ≤ d) (hm_gt : d + 1 < multiplicity S hS)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_min : ∀ j : Fin d, g j ∈ (minGens S hS).erase (multiplicity S hS))
    (hg_inj : Function.Injective g) :
    have hg_pos : ∀ j : Fin d, 0 < g j :=
      fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
    let m := multiplicity S hS
    let β := maxApery S hS
    let B := aperyDownset S hS g hg_closure hg_pos
    let H := unnormDefectR B (fun i => (g i : ℝ)) (β : ℝ)
    (wilfDelta d : ℝ) ≤ H / ((m : ℝ) * (β : ℝ)) := by
  intro hg_pos m β B H
  have hm_pos : 0 < m := by omega
  have hc_pos : 0 < conductor S hS := by
    by_contra hc0
    have hc0' : conductor S hS = 0 := by omega
    have hm1 := (multiplicity_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hβ_eq : β = conductor S hS + m - 1 := maxApery_eq S hS hc_pos
  have hβ_pos : 0 < β := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hβR_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ_pos
  -- Case 1: m ≤ M_0(d)
  by_cases hm_le_M0 : (m : ℝ) ≤ (wilfM0 d : ℝ)
  · have heta_1 := apery_eta_ge_one_div_two_mul_multiplicity S hS hd hm_gt
      g hg_closure hg_min hg_inj
    have hdelta_le : (wilfDelta d : ℝ) ≤ 1 / (2 * (wilfM0 d : ℝ)) := by
      have hq := Rat.cast_le (K := ℝ).mpr (wilfDelta_le_inv_two_M0 d)
      push_cast at hq; exact hq
    have h1 : 1 / (2 * (wilfM0 d : ℝ)) ≤ 1 / (2 * (m : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hm_le_M0])
    exact le_trans hdelta_le (le_trans h1 heta_1)
  · -- Case 2: m > M_0(d)
    push Not at hm_le_M0
    by_contra heta_lt
    push Not at heta_lt
    let lam : Fin d → ℝ := fun i => (g i : ℝ) / (β : ℝ)
    have hlam_pos : ∀ i : Fin d, 0 < lam i :=
      fun i => div_pos (Nat.cast_pos.mpr (hg_pos i)) hβR_pos
    have hB_isDownset : IsDownset B := aperyDownset_isDownset S hS g hg_closure hg_pos
    have hB_card : B.card = m := card_aperyDownset S hS g hg_closure hg_pos
    have hB_ubN : ∀ x ∈ B, weightN g x ≤ β := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      rw [weightN_aperyLexVec]
      exact apery_le_maxApery S hS (Finset.mem_range.mp hr)
    have hB_ubR : ∀ x ∈ B, weightR lam x ≤ 1 := by
      intro x hx
      have hN := hB_ubN x hx
      have hNR : (weightN g x : ℝ) ≤ (β : ℝ) := by exact_mod_cast hN
      have hw : weightR lam x = (weightN g x : ℝ) / (β : ℝ) := by
        unfold weightR weightN
        dsimp only [lam]
        push_cast
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [hw, div_le_one hβR_pos]
      exact hNR
    have hH_scale : H = (β : ℝ) * unnormDefectR B lam 1 := by
      dsimp only [H]
      unfold unnormDefectR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold weightR
      dsimp only [lam]
      have hsum : ∑ j : Fin d, ((g j : ℝ) / (β : ℝ)) *
            ((Function.update x i (fiberLen B i x) j : ℕ) : ℝ) =
          (∑ j : Fin d, (g j : ℝ) *
            ((Function.update x i (fiberLen B i x) j : ℕ) : ℝ)) / (β : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      rw [hsum]
      field_simp [ne_of_gt hβR_pos]
    have heta1_eq : H / ((m : ℝ) * (β : ℝ)) = unnormDefectR B lam 1 / (m : ℝ) := by
      rw [hH_scale]
      field_simp [ne_of_gt hmR_pos, ne_of_gt hβR_pos]
    have heta1_lt : unnormDefectR B lam 1 / (m : ℝ) < (wilfDelta d : ℝ) := by
      rwa [← heta1_eq]
    have hlam_lt : ∀ i : Fin d, lam i < (wilfGamma d : ℝ) :=
      all_mesh_lt_gamma hd hB_isDownset hB_card hlam_pos hB_ubR hm_le_M0 heta1_lt
    have hmesh_in : ∀ y : Fin d → ℕ, weightR lam y ≤ (wilfT d : ℝ) → y ∈ B :=
      fun y hy => mesh_simplex_subset_downset hd hB_isDownset hB_card hm_pos
        hlam_pos hlam_lt hB_ubR heta1_lt hy
    have hres_inj := aperyDownset_residue_injOn S hS g hg_closure hg_pos
    exact no_mesh_simplex_residue_sdr hd hm_pos hβ_pos hB_card hg_pos hB_ubN
      hres_inj hlam_lt hmesh_in

/-
# Section 5: Conductor Cutoff, Strict Asymptotic Wilf Density Gap, Finiteness of Counterexamples, and Zhai's Limit Question
-/

theorem exists_linear_comb_of_mem_closure_range {e : ℕ} (gen : Fin e → ℕ)
    {t : ℕ} (ht : t ∈ AddSubmonoid.closure (Set.range gen)) :
    ∃ coeff : Fin e → ℕ, ∑ i : Fin e, gen i * coeff i = t := by
  refine AddSubmonoid.closure_induction
    (fun a ha => ?_)
    ⟨fun _ => 0, by simp⟩
    (fun a b _ _ iha ihb => ?_) ht
  · rcases ha with ⟨i0, rfl⟩
    refine ⟨unitVec i0, ?_⟩
    rw [Finset.sum_eq_single i0]
    · simp [unitVec]
    · intro j _ hne; simp [unitVec, hne]
    · intro h; exact (h (Finset.mem_univ i0)).elim
  · rcases iha with ⟨ca, rfl⟩
    rcases ihb with ⟨cb, rfl⟩
    refine ⟨fun i => ca i + cb i, ?_⟩
    simp only [Nat.mul_add, Finset.sum_add_distrib]

/-- Zhai's Lemma 4 factorization bound:
every integer in `[c(S), 2 c(S)]` has a representation in the `e(S)` minimal generators with
each coefficient at most `(2 c(S)) / m(S)`, giving `c(S) + 1 ≤ ((2 c(S)) / m(S) + 1)^{e(S)}`. -/
theorem conductor_succ_le_pow_factorizations (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    conductor S hS + 1 ≤
      ((2 * conductor S hS) / multiplicity S hS + 1) ^ embeddingDim S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  set e := embeddingDim S hS
  have hm_pos : 0 < m := multiplicity_pos S hS
  let eqv : Fin e ≃ {x // x ∈ minGens S hS} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let gen : Fin e → ℕ := fun i => (eqv i).1
  have hgen_ge_m : ∀ i : Fin e, m ≤ gen i := by
    intro i
    have hmin : IsMinimalGen S (gen i) := (mem_minGens_iff S hS).mp (eqv i).2
    exact multiplicity_le_of_pos_mem S hS hmin.1 hmin.2.1
  have hrange_eq : Set.range gen = (minGens S hS : Set ℕ) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact (eqv i).2
    · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by dsimp only [gen]; simp⟩
  have hcl : AddSubmonoid.closure (Set.range gen) = S := by
    rw [hrange_eq]; exact closure_minGens S hS
  let Qmax : ℕ := (2 * c) / m
  let Box : Finset (Fin e → ℕ) := Fintype.piFinset (fun _ : Fin e => Finset.range (Qmax + 1))
  have hBox_card : Box.card = (Qmax + 1) ^ e := by
    dsimp only [Box]; rw [Fintype.card_piFinset]; simp
  have hex_rep : ∀ t ∈ Finset.Icc c (2 * c),
      ∃ coeff : Fin e → ℕ, coeff ∈ Box ∧ ∑ i : Fin e, gen i * coeff i = t := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨hct, ht2c⟩
    have htS : t ∈ S := mem_of_conductor_le S hS hct
    rcases exists_linear_comb_of_mem_closure_range gen (hcl.symm ▸ htS) with ⟨coeff, hsum⟩
    refine ⟨coeff, Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_), hsum⟩
    have hsingle : gen i * coeff i ≤ t := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j => gen j * coeff j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hm_mul : coeff i * m ≤ 2 * c := by
      calc coeff i * m = m * coeff i := mul_comm _ _
        _ ≤ gen i * coeff i := Nat.mul_le_mul_right _ (hgen_ge_m i)
        _ ≤ t := hsingle
        _ ≤ 2 * c := ht2c
    have hdiv : coeff i ≤ (2 * c) / m := (Nat.le_div_iff_mul_le hm_pos).mpr hm_mul
    omega
  let chooseRep : ℕ → (Fin e → ℕ) := fun t =>
    if ht : t ∈ Finset.Icc c (2 * c) then Classical.choose (hex_rep t ht) else fun _ => 0
  have hrep_mem : ∀ t ∈ Finset.Icc c (2 * c), chooseRep t ∈ Box := by
    intro t ht; dsimp only [chooseRep]; simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (hex_rep t ht)).1
  have hrep_sum : ∀ t ∈ Finset.Icc c (2 * c), ∑ i : Fin e, gen i * chooseRep t i = t := by
    intro t ht; dsimp only [chooseRep]; simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (hex_rep t ht)).2
  have hrep_inj : Set.InjOn chooseRep (Finset.Icc c (2 * c) : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    rw [← hrep_sum t1 ht1, ← hrep_sum t2 ht2, heq]
  have hIcc_card : (Finset.Icc c (2 * c)).card = c + 1 := by
    rw [Nat.card_Icc]; omega
  calc c + 1
      = (Finset.Icc c (2 * c)).card := hIcc_card.symm
    _ = ((Finset.Icc c (2 * c)).image chooseRep).card :=
          (Finset.card_image_of_injOn hrep_inj).symm
    _ ≤ Box.card := Finset.card_le_card (Finset.image_subset_iff.mpr hrep_mem)
    _ = (Qmax + 1) ^ e := hBox_card

theorem conductor_succ_le_pow_rat (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    (conductor S hS : ℚ) + 1 ≤
      (1 + 2 * (conductor S hS : ℚ) / (multiplicity S hS : ℚ)) ^ embeddingDim S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  set e := embeddingDim S hS
  have hm_pos : 0 < m := multiplicity_pos S hS
  have hmQ_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hnat := conductor_succ_le_pow_factorizations S hS
  have hcast : (c : ℚ) + 1 ≤ (((2 * c) / m : ℕ) + 1 : ℚ) ^ e := by
    exact_mod_cast hnat
  have hdiv_le : (((2 * c) / m : ℕ) : ℚ) ≤ 2 * (c : ℚ) / (m : ℚ) := by
    rw [le_div_iff₀ hmQ_pos]
    have h1 : ((2 * c) / m) * m ≤ 2 * c := Nat.div_mul_le_self (2 * c) m
    have h2 : ((((2 * c) / m) * m : ℕ) : ℚ) ≤ ((2 * c : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    exact h2
  have hbase_le : (((2 * c) / m : ℕ) + 1 : ℚ) ≤ 1 + 2 * (c : ℚ) / (m : ℚ) := by
    linarith only [hdiv_le]
  exact le_trans hcast (pow_le_pow_left₀ (by positivity) hbase_le e)

/-- **Main Theorem 1** (Strict Asymptotic Wilf Density Gap in `ℚ`):
For every `e ≥ 3`, there are explicit rational constants `b_e = wilfGap e > 0` and
`C_e = conductorCutoff e` such that every numerical semigroup `S` of embedding dimension `e`
with `m(S) > e` and `c(S) > C_e` satisfies
`1 / e + b_e < n(S) / c(S)`. -/
theorem strict_wilf_density_gap (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (he : 3 ≤ embeddingDim S hS)
    (hm_gt : embeddingDim S hS < multiplicity S hS)
    (hc_gt : conductorCutoff (embeddingDim S hS) < (conductor S hS : ℚ)) :
    1 / (embeddingDim S hS : ℚ) + wilfGap (embeddingDim S hS) <
      (leftCount S hS : ℚ) / (conductor S hS : ℚ) := by
  set e := embeddingDim S hS
  set m := multiplicity S hS
  set c := conductor S hS
  set n := leftCount S hS
  let d := e - 1
  have hd : 2 ≤ d := by omega
  have he_eq : e = d + 1 := by omega
  have hm_pos : 0 < m := by omega
  have hdelta_pos : 0 < wilfDelta d := wilfDelta_pos (by omega)
  have hcutoff_pos : 0 < conductorCutoff e := by
    unfold conductorCutoff
    have heQ_pos : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr (by omega)
    set Bq : ℚ := 1 + 2 * (e : ℚ) / wilfDelta (e - 1)
    have hbase_gt1 : (1 : ℚ) < Bq := by
      dsimp only [Bq]
      have : (0 : ℚ) < 2 * (e : ℚ) / wilfDelta (e - 1) := by
        change 0 < 2 * (e : ℚ) / wilfDelta d
        positivity
      linarith only [this]
    have hpow_gt1 : (1 : ℚ) < Bq ^ e := by
      have hexp : e = 1 + (e - 1) := by omega
      have hge1 : 1 ≤ Bq ^ (e - 1) := one_le_pow₀ (le_of_lt hbase_gt1)
      have h1 : Bq ≤ Bq ^ e := by
        conv_rhs => rw [hexp, pow_add, pow_one]
        nlinarith only [hbase_gt1, hge1]
      linarith only [hbase_gt1, h1]
    linarith only [hpow_gt1]
  have hcQ_pos : (0 : ℚ) < (c : ℚ) := lt_trans hcutoff_pos hc_gt
  have hc_pos : 0 < c := Nat.cast_pos.mp hcQ_pos
  -- Deduce m / c < δ_d / e from c > C_e and conductor_succ_le_pow_rat
  have hpow_lt : (1 + 2 * (e : ℚ) / wilfDelta d) ^ e <
      (1 + 2 * (c : ℚ) / (m : ℚ)) ^ e := by
    have h1 : (1 + 2 * (e : ℚ) / wilfDelta d) ^ e = conductorCutoff e + 1 := by
      unfold conductorCutoff; change (1 + 2 * (e : ℚ) / wilfDelta d) ^ e =
        (1 + 2 * (e : ℚ) / wilfDelta d) ^ e - 1 + 1; ring
    have h2 := conductor_succ_le_pow_rat S hS
    linarith only [h1, hc_gt, h2]
  have hbase_lt : 1 + 2 * (e : ℚ) / wilfDelta d < 1 + 2 * (c : ℚ) / (m : ℚ) := by
    by_contra hge
    push Not at hge
    have hmQ_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
    have hnn : (0 : ℚ) ≤ 1 + 2 * (c : ℚ) / (m : ℚ) := by positivity
    have hpow_ge := pow_le_pow_left₀ hnn hge e
    linarith only [hpow_lt, hpow_ge]
  have hmc_lt : (m : ℚ) / (c : ℚ) < wilfDelta d / (e : ℚ) := by
    have hmQ_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
    have heQ_pos : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr (by omega)
    have h1 : 2 * (e : ℚ) / wilfDelta d < 2 * (c : ℚ) / (m : ℚ) := by linarith only [hbase_lt]
    rw [div_lt_div_iff₀ hdelta_pos hmQ_pos] at h1
    rw [div_lt_div_iff₀ hcQ_pos heQ_pos]
    linarith only [h1]
  -- Combine with Eq. (2) and apery_eta_ge_wilfDelta in ℝ
  rcases exists_nonMultiplicity_gen_enum S hS he_eq with ⟨g, hg_inj, hg_min, hg_cl⟩
  have hg_pos : ∀ i : Fin d, 0 < g i :=
    fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
  have heta := apery_eta_ge_wilfDelta S hS hd (by omega) g hg_cl hg_min hg_inj
  have hid2 := (wilf_surplus_and_leftCount_identities S hS hc_pos he_eq g hg_cl hg_pos).2
  set β := maxApery S hS
  have hβ_eq : β = c + m - 1 := maxApery_eq S hS hc_pos
  have hβ_ge_c : (c : ℝ) ≤ (β : ℝ) := by
    have : c ≤ β := by omega
    exact_mod_cast this
  have hcR_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have heR_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeltaR_pos : (0 : ℝ) < (wilfDelta d : ℝ) := Rat.cast_pos.mpr hdelta_pos
  set ηR : ℝ := unnormDefectR (aperyDownset S hS g hg_cl hg_pos)
    (fun i => (g i : ℝ)) (β : ℝ) / ((m : ℝ) * (β : ℝ))
  have hβ_prod : (c : ℝ) * (1 + (wilfDelta d : ℝ)) ≤ (β : ℝ) * (1 + ηR) :=
    mul_le_mul hβ_ge_c (by linarith only [heta]) (by positivity) (by positivity)
  have hn_lb : (c : ℝ) * (1 + (wilfDelta d : ℝ)) / (e : ℝ) - ((m : ℝ) - 1) / 2 ≤ (n : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hβ_prod (le_of_lt heR_pos)
    linarith only [hid2, hdiv]
  have hmcR_lt : (m : ℝ) / (c : ℝ) < (wilfDelta d : ℝ) / (e : ℝ) := by
    have hq := Rat.cast_lt (K := ℝ).mpr hmc_lt
    push_cast at hq; exact hq
  have hgapR : 1 / (e : ℝ) + (wilfGap e : ℝ) < (n : ℝ) / (c : ℝ) := by
    have hgap_eq : (wilfGap e : ℝ) = (wilfDelta d : ℝ) / (2 * (e : ℝ)) := by
      unfold wilfGap; change (((wilfDelta d / (2 * (e : ℚ))) : ℚ) : ℝ) = _; push_cast; rfl
    rw [hgap_eq]
    have hdiv_n : ((c : ℝ) * (1 + (wilfDelta d : ℝ)) / (e : ℝ) - ((m : ℝ) - 1) / 2) / (c : ℝ) ≤
        (n : ℝ) / (c : ℝ) :=
      div_le_div_of_nonneg_right hn_lb (le_of_lt hcR_pos)
    have halg : ((c : ℝ) * (1 + (wilfDelta d : ℝ)) / (e : ℝ) - ((m : ℝ) - 1) / 2) / (c : ℝ) =
        (1 + (wilfDelta d : ℝ)) / (e : ℝ) - (1 / 2) * ((m : ℝ) / (c : ℝ)) +
          1 / (2 * (c : ℝ)) := by
      field_simp [ne_of_gt hcR_pos, ne_of_gt heR_pos]
      ring
    have hpos_2c : (0 : ℝ) < 1 / (2 * (c : ℝ)) := by positivity
    have halg2 : 1 / (e : ℝ) + (wilfDelta d : ℝ) / (2 * (e : ℝ)) =
        (1 + (wilfDelta d : ℝ)) / (e : ℝ) - (1 / 2) * ((wilfDelta d : ℝ) / (e : ℝ)) := by
      field_simp [ne_of_gt heR_pos]
      ring
    linarith only [hdiv_n, halg, hpos_2c, halg2, hmcR_lt]
  have hcastQ : (((1 / (e : ℚ) + wilfGap e : ℚ)) : ℝ) < (((n : ℚ) / (c : ℚ) : ℚ) : ℝ) := by
    push_cast; exact hgapR
  exact Rat.cast_lt.mp hcastQ


/-
# Bridge to `FormalConjecturesForMathlib.NumberTheory.NumericalSemigroup` and `OMA.solution`
-/

theorem isNumericalSemigroup_of_addSubmonoid (S : AddSubmonoid ℕ)
    (hS : AddSubmonoid.IsNumericalSemigroup S) : IsNumericalSemigroup S := by
  simpa [IsNumericalSemigroup, AddSubmonoid.IsNumericalSemigroup, Set.compl_eq_univ_sdiff] using hS

theorem conductor_eq_addSubmonoid (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    conductor S hS = S.conductor := by
  apply le_antisymm
  · have hne : {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S}.Nonempty :=
      ⟨conductor S hS, fun x hx => mem_of_conductor_le S hS hx⟩
    have hmem : ∀ x : ℕ, S.conductor ≤ x → x ∈ S := Nat.sInf_mem hne
    exact conductor_le_of_forall_mem S hS hmem
  · exact Nat.sInf_le (fun x hx => mem_of_conductor_le S hS hx)

theorem leftCount_eq_sporadicCount (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    leftCount S hS = WilfNumericalSemigroupConjecture.sporadicCount S := by
  unfold leftCount leftElements WilfNumericalSemigroupConjecture.sporadicCount
  rw [conductor_eq_addSubmonoid S hS]

theorem multiplicity_eq_sInf (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    multiplicity S hS = sInf {x : ℕ | 0 < x ∧ x ∈ S} := by
  apply le_antisymm
  · have hne : {x : ℕ | 0 < x ∧ x ∈ S}.Nonempty :=
      ⟨multiplicity S hS, multiplicity_pos S hS, multiplicity_mem S hS⟩
    have hmem : 0 < sInf {x : ℕ | 0 < x ∧ x ∈ S} ∧ sInf {x : ℕ | 0 < x ∧ x ∈ S} ∈ S :=
      Nat.sInf_mem hne
    exact multiplicity_le_of_pos_mem S hS hmem.1 hmem.2
  · exact Nat.sInf_le ⟨multiplicity_pos S hS, multiplicity_mem S hS⟩

theorem embeddingDim_eq_addSubmonoid (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    embeddingDim S hS = S.embeddingDim := by
  have hset : (minGens S hS : Set ℕ) =
      {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b} := by
    ext x
    simp only [Finset.mem_coe, mem_minGens_iff, IsMinimalGen, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx0, hxS, hmin⟩
      refine ⟨hx0, hxS, ?_⟩
      rintro ⟨a, b, ha0, hb0, haS, hbS, hsum⟩
      exact hmin a b haS hbS ha0 hb0 hsum
    · rintro ⟨hx0, hxS, hmin⟩
      refine ⟨hx0, hxS, ?_⟩
      intro a b haS hbS ha0 hb0 hsum
      exact hmin ⟨a, b, ha0, hb0, haS, hbS, hsum⟩
  unfold embeddingDim AddSubmonoid.embeddingDim
  rw [← hset, Set.ncard_coe_finset]

theorem wilfDelta_eq_markov {d : ℕ} (hd : 1 ≤ d) :
    wilfDelta d =
      1 / (128 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) *
        (32768 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) ^ 2) ^ d) := by
  have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by linarith
  have hd1_pos : (0 : ℚ) < (d : ℚ) + 1 := by linarith
  set B : ℚ := 32768 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) ^ 2
  set D : ℚ := 128 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) * B ^ d
  have hB_ge1 : (1 : ℚ) ≤ B := by
    dsimp only [B]; nlinarith
  have hB_pos : (0 : ℚ) < B := by linarith
  have hBd_ge1 : (1 : ℚ) ≤ B ^ d := one_le_pow₀ hB_ge1
  have hD_pos : (0 : ℚ) < D := by dsimp only [D]; positivity
  have hT4 : wilfGamma d / (d : ℚ) * (wilfGamma d ^ 2 / 2) ^ d = 1 / D := by
    have h1 : wilfGamma d / (d : ℚ) = 1 / (128 * (d : ℚ) ^ 2 * ((d : ℚ) + 1)) := by
      unfold wilfGamma; field_simp
    have h2 : wilfGamma d ^ 2 / 2 = 1 / B := by
      unfold wilfGamma; dsimp only [B]; field_simp; ring
    rw [h1, h2, one_div_pow]
    dsimp only [D]
    field_simp
  have hle1 : 1 / D ≤ 1 / (2 * wilfM0 d) := by
    have hM0_pos : (0 : ℚ) < 2 * wilfM0 d := by
      have := wilfM0_pos hd; positivity
    apply one_div_le_one_div_of_le hM0_pos
    have hinvR : 1 + 1 / wilfR d = 1 + 16384 * (d : ℚ) * ((d : ℚ) + 1) ^ 2 := by
      unfold wilfR wilfV wilfGamma; field_simp; ring
    have hbase : 1 + 1 / wilfR d ≤ B := by
      rw [hinvR]; dsimp only [B]
      have hsq : (d : ℚ) ≤ (d : ℚ) ^ 2 := by nlinarith
      have hpos_p : (0 : ℚ) < ((d : ℚ) + 1) ^ 2 := by positivity
      have h1 : 16384 * (d : ℚ) * ((d : ℚ) + 1) ^ 2 ≤
          16384 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) ^ 2 := by nlinarith
      have h2 : (1 : ℚ) ≤ 16384 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) ^ 2 := by nlinarith
      linarith
    have hpow : wilfM0 d ≤ B ^ d := by
      unfold wilfM0
      have hnn : (0 : ℚ) ≤ 1 + 1 / wilfR d := by
        have := wilfR_pos hd; positivity
      exact pow_le_pow_left₀ hnn hbase d
    have hcoeff : (2 : ℚ) ≤ 128 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) := by nlinarith
    dsimp only [D]
    exact mul_le_mul hcoeff hpow (le_of_lt (wilfM0_pos hd)) (by positivity)
  have hle2 : 1 / D ≤ wilfV d := by
    unfold wilfV
    apply one_div_le_one_div_of_le (by positivity)
    have hcoeff : 4 * ((d : ℚ) + 1) ≤ 128 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) := by nlinarith
    dsimp only [D]
    calc 4 * ((d : ℚ) + 1) = (4 * ((d : ℚ) + 1)) * 1 := by ring
      _ ≤ (128 * (d : ℚ) ^ 2 * ((d : ℚ) + 1)) * B ^ d :=
        mul_le_mul hcoeff hBd_ge1 (by norm_num) (by positivity)
  have hle3 : 1 / D ≤ 2 * wilfV d * wilfR d := by
    have hT3 : 2 * wilfV d * wilfR d = 1 / (32768 * (d : ℚ) * ((d : ℚ) + 1) ^ 3) := by
      unfold wilfR wilfV wilfGamma; field_simp; ring
    rw [hT3]
    apply one_div_le_one_div_of_le (by positivity)
    have hB_le_Bd : B ≤ B ^ d := by
      simpa only [pow_one] using pow_le_pow_right₀ hB_ge1 hd
    have hcoeff : (d : ℚ) + 1 ≤ 128 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) := by nlinarith
    have hprod : ((d : ℚ) + 1) * B ≤ D := by
      dsimp only [D]
      exact mul_le_mul hcoeff hB_le_Bd (le_of_lt hB_pos) (by positivity)
    have hmul : 32768 * (d : ℚ) * ((d : ℚ) + 1) ^ 3 ≤ ((d : ℚ) + 1) * B := by
      dsimp only [B]
      have hsq : (d : ℚ) ≤ (d : ℚ) ^ 2 := by nlinarith
      have hcube : (0 : ℚ) < ((d : ℚ) + 1) ^ 3 := by positivity
      have h1 : 32768 * (d : ℚ) * ((d : ℚ) + 1) ^ 3 ≤
          32768 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) ^ 3 := by nlinarith
      linarith
    exact le_trans hmul hprod
  unfold wilfDelta
  rw [hT4, min_eq_right hle3, min_eq_right hle2, min_eq_right hle1]

theorem conductorCutoff_lt_of_nat_cutoff {e c : ℕ} (he : 2 ≤ e)
    (hc : (1 + 256 * (e - 1) ^ 2 * e ^ 2 *
      (32768 * (e - 1) ^ 2 * e ^ 2) ^ (e - 1)) ^ e ≤ c) :
    conductorCutoff e < (c : ℚ) := by
  have hd : 1 ≤ e - 1 := by omega
  have he_cast : (((e - 1 : ℕ) : ℚ) + 1) = (e : ℚ) := by
    have : e - 1 + 1 = e := by omega
    exact_mod_cast this
  have hdelta := wilfDelta_eq_markov hd
  rw [he_cast] at hdelta
  have hcutoff : conductorCutoff e =
      (((1 + 256 * (e - 1) ^ 2 * e ^ 2 *
        (32768 * (e - 1) ^ 2 * e ^ 2) ^ (e - 1)) ^ e : ℕ) : ℚ) - 1 := by
    unfold conductorCutoff
    rw [hdelta, div_div_eq_mul_div, div_one]
    push_cast
    ring
  rw [hcutoff]
  have hcQ : (((1 + 256 * (e - 1) ^ 2 * e ^ 2 *
      (32768 * (e - 1) ^ 2 * e ^ 2) ^ (e - 1)) ^ e : ℕ) : ℚ) ≤ (c : ℚ) := by
    exact_mod_cast hc
  linarith

theorem wilf_of_nat_cutoff (S : AddSubmonoid ℕ)
    (hS : AddSubmonoid.IsNumericalSemigroup S)
    (hm : 3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S})
    (he : 4 ≤ S.embeddingDim)
    (hc : (1 + 256 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2 *
      (32768 * (S.embeddingDim - 1) ^ 2 * S.embeddingDim ^ 2) ^ (S.embeddingDim - 1)) ^ S.embeddingDim ≤
      S.conductor) :
    S.conductor ≤ S.embeddingDim * WilfNumericalSemigroupConjecture.sporadicCount S := by
  have hS' : IsNumericalSemigroup S := isNumericalSemigroup_of_addSubmonoid S hS
  have he_eq : embeddingDim S hS' = S.embeddingDim := embeddingDim_eq_addSubmonoid S hS'
  have hm_eq : multiplicity S hS' = sInf {x : ℕ | 0 < x ∧ x ∈ S} := multiplicity_eq_sInf S hS'
  have hc_eq : conductor S hS' = S.conductor := conductor_eq_addSubmonoid S hS'
  have hn_eq : leftCount S hS' = WilfNumericalSemigroupConjecture.sporadicCount S :=
    leftCount_eq_sporadicCount S hS'
  rw [← hc_eq, ← he_eq, ← hn_eq]
  rw [← he_eq] at he hc hm
  rw [← hm_eq] at hm
  rw [← hc_eq] at hc
  have he3 : 3 ≤ embeddingDim S hS' := by omega
  have hm_gt : embeddingDim S hS' < multiplicity S hS' := by omega
  have hc_gt : conductorCutoff (embeddingDim S hS') < (conductor S hS' : ℚ) :=
    conductorCutoff_lt_of_nat_cutoff (by omega) hc
  have hgap := strict_wilf_density_gap S hS' he3 hm_gt hc_gt
  have hgap_pos : 0 < wilfGap (embeddingDim S hS') := wilfGap_pos he3
  have hinv_lt : 1 / (embeddingDim S hS' : ℚ) < (leftCount S hS' : ℚ) / (conductor S hS' : ℚ) := by
    linarith
  have hc_pos : 0 < conductor S hS' := by
    have h1 : 1 ≤ (1 + 256 * (embeddingDim S hS' - 1) ^ 2 * embeddingDim S hS' ^ 2 *
        (32768 * (embeddingDim S hS' - 1) ^ 2 * embeddingDim S hS' ^ 2) ^ (embeddingDim S hS' - 1)) ^
        embeddingDim S hS' := one_le_pow₀ (by omega)
    omega
  have hcQ_pos : (0 : ℚ) < (conductor S hS' : ℚ) := Nat.cast_pos.mpr hc_pos
  have heQ_pos : (0 : ℚ) < (embeddingDim S hS' : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ heQ_pos hcQ_pos] at hinv_lt
  have hmul : (conductor S hS' : ℚ) < (embeddingDim S hS' : ℚ) * (leftCount S hS' : ℚ) := by
    linarith
  have hmulN : conductor S hS' < embeddingDim S hS' * leftCount S hS' := by
    exact_mod_cast hmul
  omega

end WilfKunzTail

theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2_H4_R1.H1 := by
  intro S hS _ hm he hc
  exact WilfKunzTail.wilf_of_nat_cutoff S hS hm he hc
