import OMAReductions.R_mo_323537_R1
import Mathlib

/-! Fix a scale `r > 0` and let `D(x, y)` be the infimum of the lengths of chains from `x` to `y`
whose steps are shorter than `r`. The hypothesis (with `ε = r`) makes every pair chain-connected,
so `D` is a finite metric with `d ≤ D` and `D = d` below `r`. Hence the identity is a uniform
equivalence, every isometry of `d` is an isometry of `D`, and the orbit hypothesis transfers.
Local compactness at one point and the almost transitive isometries give a radius `2r` at which
every closed `d`-ball is compact. A chain of length `S` can be thinned to at most `4S/r + 1`
steps shorter than `r`, and the points reached in `k` such steps lie in a compact set built
from finitely many closed `2r`-balls. So the closed `D`-balls are compact. -/

namespace MO323537

variable {X : Type} [MetricSpace X]

/-- Chains with steps shorter than `r`, recorded with their total length. -/
inductive Ch (r : ℝ) : X → X → ℝ → Prop
  | refl (x : X) : Ch r x x 0
  | step {x y z : X} {S : ℝ} : Ch r x y S → dist y z < r → Ch r x z (S + dist y z)

theorem Ch.dist_le {r : ℝ} {x y : X} {S : ℝ} (h : Ch r x y S) : dist x y ≤ S := by
  induction h with
  | refl => simp
  | step _ _ ih => exact (dist_triangle _ _ _).trans (by linarith)

theorem Ch.nonneg {r : ℝ} {x y : X} {S : ℝ} (h : Ch r x y S) : 0 ≤ S :=
  dist_nonneg.trans h.dist_le

theorem Ch.single {r : ℝ} {x y : X} (h : dist x y < r) : Ch r x y (dist x y) := by
  have := Ch.step (Ch.refl x) h
  simpa using this

theorem Ch.trans {r : ℝ} {x y z : X} {S T : ℝ} (h1 : Ch r x y S) (h2 : Ch r y z T) :
    Ch r x z (S + T) := by
  induction h2 with
  | refl => simpa using h1
  | step _ hs ih =>
    have := Ch.step ih hs
    rwa [add_assoc] at this

theorem Ch.symm {r : ℝ} {x y : X} {S : ℝ} (h : Ch r x y S) : Ch r y x S := by
  induction h with
  | refl => exact Ch.refl _
  | @step y z S _ hs ih =>
    have h1 : Ch r z y (dist z y) := Ch.single (by rwa [dist_comm])
    have := h1.trans ih
    rwa [dist_comm, add_comm] at this

theorem Ch.map {r : ℝ} (f : X ≃ᵢ X) {x y : X} {S : ℝ} (h : Ch r x y S) :
    Ch r (f x) (f y) S := by
  induction h with
  | refl => exact Ch.refl _
  | step _ hs ih =>
    have := Ch.step ih (by rwa [f.dist_eq])
    rwa [f.dist_eq] at this

/-- Every pair is joined by an `r`-chain. -/
def Conn (X : Type) [MetricSpace X] (r : ℝ) : Prop := ∀ x y : X, ∃ S, Ch r x y S

/-- The chain distance. -/
noncomputable def cd (r : ℝ) (x y : X) : ℝ := sInf {S | Ch r x y S}

theorem bdd (r : ℝ) (x y : X) : BddBelow {S | Ch r x y S} := ⟨0, fun _ h => Ch.nonneg h⟩

theorem cd_le {r : ℝ} {x y : X} {S : ℝ} (h : Ch r x y S) : cd r x y ≤ S :=
  csInf_le (bdd r x y) h

theorem le_cd {r : ℝ} (hc : Conn X r) (x y : X) : dist x y ≤ cd r x y :=
  le_csInf (hc x y) fun _ h => Ch.dist_le h

theorem cd_eq_of_lt {r : ℝ} (hc : Conn X r) {x y : X} (h : dist x y < r) :
    cd r x y = dist x y :=
  le_antisymm (cd_le (Ch.single h)) (le_cd hc x y)

theorem cd_comm (r : ℝ) (x y : X) : cd r x y = cd r y x := by
  unfold cd
  congr 1
  ext S
  exact ⟨Ch.symm, Ch.symm⟩

theorem cd_triangle {r : ℝ} (hc : Conn X r) (x y z : X) : cd r x z ≤ cd r x y + cd r y z := by
  have key : ∀ S, Ch r x y S → ∀ T, Ch r y z T → cd r x z ≤ S + T :=
    fun S hS T hT => cd_le (hS.trans hT)
  have h1 : ∀ T, Ch r y z T → cd r x z - T ≤ cd r x y := by
    intro T hT
    apply le_csInf (hc x y)
    intro S hS
    have := key S hS T hT
    linarith
  have h2 : cd r x z - cd r x y ≤ cd r y z := by
    apply le_csInf (hc y z)
    intro T hT
    have := h1 T hT
    linarith
  linarith

theorem cd_map {r : ℝ} (f : X ≃ᵢ X) (x y : X) : cd r (f x) (f y) = cd r x y := by
  unfold cd
  congr 1
  ext S
  constructor
  · intro h
    have := h.map f.symm
    simpa using this
  · intro h
    exact h.map f

/-- The type with the chain metric. -/
def Re (X : Type) (_r : ℝ) : Type := X

def toRe (r : ℝ) (x : X) : Re X r := x

def ofRe {r : ℝ} (x : Re X r) : X := x

noncomputable instance instMetric (r : ℝ) [hr : Fact (Conn X r)] : MetricSpace (Re X r) where
  dist x y := cd r (ofRe x) (ofRe y)
  dist_self x := le_antisymm (cd_le (Ch.refl _)) (dist_nonneg.trans (le_cd hr.out _ _))
  dist_comm x y := cd_comm r _ _
  dist_triangle x y z := cd_triangle hr.out _ _ _
  eq_of_dist_eq_zero {x y} h := by
    have h1 := le_cd hr.out (ofRe x) (ofRe y)
    have h2 : dist (ofRe x) (ofRe y) = 0 := le_antisymm (h1.trans (le_of_eq h)) dist_nonneg
    have h3 : ofRe x = ofRe y := dist_eq_zero.mp h2
    exact h3

theorem dist_re (r : ℝ) [Fact (Conn X r)] (x y : Re X r) :
    dist x y = cd r (ofRe x) (ofRe y) := rfl

/-- Isometries of the original metric are isometries of the chain metric. -/
noncomputable def liftIso (r : ℝ) [Fact (Conn X r)] (f : X ≃ᵢ X) : Re X r ≃ᵢ Re X r where
  toEquiv := f.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_re, dist_re]
    exact cd_map f (ofRe x) (ofRe y)

noncomputable def liftHom (r : ℝ) [Fact (Conn X r)] : (X ≃ᵢ X) →* (Re X r ≃ᵢ Re X r) where
  toFun := liftIso r
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

theorem liftHom_apply (r : ℝ) [Fact (Conn X r)] (f : X ≃ᵢ X) (x : Re X r) :
    ofRe (liftHom r f x) = f (ofRe x) := rfl

/-- The steps-reachable sets. -/
def B (r : ℝ) (w : X) : ℕ → Set X
  | 0 => {w}
  | k + 1 => {z | ∃ y ∈ B r w k, dist y z < r}

theorem mem_B_zero (r : ℝ) (w : X) : w ∈ B r w 0 :=
  show w ∈ ({w} : Set X) from Set.mem_singleton w

theorem mem_B_succ {r : ℝ} {w y z : X} {k : ℕ} (hy : y ∈ B r w k) (h : dist y z < r) :
    z ∈ B r w (k + 1) :=
  show ∃ y' ∈ B r w k, dist y' z < r from ⟨y, hy, h⟩

theorem walk {r : ℝ} (hr : 0 < r) {w z : X} {S : ℝ} (h : Ch r w z S) :
    ∃ k : ℕ, ∃ y ∈ B r w k, dist y z < r / 2 ∧ (k : ℝ) * (r / 4) + dist y z ≤ S := by
  induction h with
  | refl => exact ⟨0, w, mem_B_zero r w, by rw [dist_self]; linarith, by simp⟩
  | @step z' z S _ hs ih =>
    obtain ⟨k, y, hy, hyz, hk⟩ := ih
    by_cases hc : dist y z < r / 2
    · refine ⟨k, y, hy, hc, ?_⟩
      have := dist_triangle y z' z
      linarith
    · push Not at hc
      have hz' : z' ∈ B r w (k + 1) := mem_B_succ hy (by linarith)
      have hz : z ∈ B r w (k + 1 + 1) := mem_B_succ hz' hs
      refine ⟨k + 1 + 1, z, hz, by rw [dist_self]; linarith, ?_⟩
      have := dist_triangle y z' z
      push_cast
      simp only [dist_self, add_zero]
      linarith

theorem B_compact {r : ℝ} (hr : 0 < r) (hcpt : ∀ y : X, IsCompact (Metric.closedBall y (2 * r)))
    (w : X) : ∀ k, ∃ C : Set X, IsCompact C ∧ B r w k ⊆ C := by
  intro k
  induction k with
  | zero => exact ⟨{w}, isCompact_singleton, fun z hz => hz⟩
  | succ k ih =>
    obtain ⟨C, hC, hBC⟩ := ih
    obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact hC hr
    refine ⟨⋃ p ∈ t, Metric.closedBall p (2 * r), htf.isCompact_biUnion fun p _ => hcpt p, ?_⟩
    rintro z ⟨y, hy, hyz⟩
    have hyC := hcov (hBC hy)
    simp only [Set.mem_iUnion] at hyC ⊢
    obtain ⟨p, hp, hyp⟩ := hyC
    refine ⟨p, hp, ?_⟩
    rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hyp
    have := dist_triangle z y p
    rw [dist_comm z y] at this
    linarith

end MO323537

open MO323537 in
theorem OMA.solution : OMA.R_mo_323537_R1.H1 := by
  intro X _ _ hyp
  -- uniform local compactness
  obtain ⟨ρ, hρ, hcpt⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : X, IsCompact (Metric.closedBall y ρ) := by
    by_cases hX : Nonempty X
    · obtain ⟨x0⟩ := hX
      obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds x0
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hKn
      have hc0 : IsCompact (Metric.closedBall x0 (ε / 2)) :=
        hK.of_isClosed_subset Metric.isClosed_closedBall
          ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
      refine ⟨ε / 4, by positivity, fun y => ?_⟩
      obtain ⟨f, -, hf⟩ := hyp 1 (ε / 4) one_pos (by positivity) x0 y
      have himg : IsCompact (f '' Metric.closedBall x0 (ε / 2)) := hc0.image f.continuous
      rw [f.image_closedBall] at himg
      apply himg.of_isClosed_subset Metric.isClosed_closedBall
      intro z hz
      rw [Metric.mem_closedBall] at hz ⊢
      have := dist_triangle z y (f x0)
      rw [dist_comm y (f x0)] at this
      linarith
    · exact ⟨1, one_pos, fun y => (hX ⟨y⟩).elim⟩
  set r : ℝ := ρ / 2 with hr_def
  have hr : 0 < r := by positivity
  have h2r : 2 * r = ρ := by rw [hr_def]; ring
  -- chain connectivity
  have hconn : Conn X r := by
    intro x y
    obtain ⟨f, hf, hfd⟩ := hyp r r hr hr x y
    have hmove : ∀ g ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < r},
        ∀ z, ∃ S, Ch r z (g z) S := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hg => exact fun z => ⟨_, Ch.single (hg z)⟩
      | one => exact fun z => ⟨0, Ch.refl z⟩
      | mul g h _ _ ihg ihh =>
        intro z
        obtain ⟨S, hS⟩ := ihh z
        obtain ⟨T, hT⟩ := ihg (h z)
        exact ⟨S + T, by rw [IsometryEquiv.mul_apply]; exact hS.trans hT⟩
      | inv g _ ihg =>
        intro z
        obtain ⟨S, hS⟩ := ihg (g⁻¹ z)
        rw [IsometryEquiv.apply_inv_self] at hS
        exact ⟨S, hS.symm⟩
    obtain ⟨S, hS⟩ := hmove f hf x
    exact ⟨_, Ch.step hS hfd⟩
  haveI : Fact (Conn X r) := ⟨hconn⟩
  have hdr : ∀ a b : Re X r, dist a b = cd r (ofRe a) (ofRe b) := dist_re r
  -- the identity is uniformly continuous both ways
  have huc1 : UniformContinuous (toRe r : X → Re X r) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨min ε r, lt_min hε hr, fun {a b} hab => ?_⟩
    rw [hdr]
    change cd r a b < ε
    rw [cd_eq_of_lt hconn (lt_of_lt_of_le hab (min_le_right _ _))]
    exact lt_of_lt_of_le hab (min_le_left _ _)
  have huc2 : UniformContinuous (ofRe : Re X r → X) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun {a b} hab => ?_⟩
    rw [hdr] at hab
    exact lt_of_le_of_lt (le_cd hconn _ _) hab
  refine ⟨Re X r, inferInstance, ?_, ?_, ?_⟩
  · -- properness
    refine ⟨fun w R => ?_⟩
    have hBc := fun k => B_compact hr (fun y => by rw [h2r]; exact hcpt y) (ofRe w) k
    choose C hCc hBC using hBc
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * (R + 1) / r)
    have hK : IsCompact (⋃ k ∈ Finset.range (N + 2), C k) :=
      (Finset.range (N + 2)).isCompact_biUnion fun k _ => hCc k
    have hK' : IsCompact (toRe r '' ⋃ k ∈ Finset.range (N + 2), C k) := hK.image huc1.continuous
    apply hK'.of_isClosed_subset Metric.isClosed_closedBall
    intro z hz
    rw [Metric.mem_closedBall, hdr, cd_comm] at hz
    have hlt : sInf {S | Ch r (ofRe w) (ofRe z) S} < R + 1 := by
      change cd r (ofRe w) (ofRe z) < R + 1
      linarith
    obtain ⟨S, hS, hSlt⟩ := exists_lt_of_csInf_lt (hconn (ofRe w) (ofRe z)) hlt
    obtain ⟨k, y, hy, hyz, hk⟩ := walk hr hS
    have hyz0 := dist_nonneg (x := y) (y := ofRe z)
    have hkN : (k : ℝ) < N := by
      rw [div_lt_iff₀ hr] at hN
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_right hcon hr.le
      nlinarith
    have hkN' : k < N := by exact_mod_cast hkN
    refine ⟨ofRe z, ?_, rfl⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨k + 1, by omega, hBC (k + 1) (mem_B_succ hy (by linarith))⟩
  · -- the orbit hypothesis
    intro ε δ hε hδ a b
    obtain ⟨f, hf, hfd⟩ := hyp (min ε r) (min δ r) (lt_min hε hr) (lt_min hδ hr) (ofRe a) (ofRe b)
    refine ⟨liftHom r f, ?_, ?_⟩
    · have hmem := Subgroup.mem_map_of_mem (liftHom r) hf
      rw [MonoidHom.map_closure] at hmem
      refine Subgroup.closure_mono ?_ hmem
      rintro _ ⟨g, hg, rfl⟩ z
      rw [hdr, liftHom_apply]
      have hgz := hg (ofRe z)
      rw [cd_eq_of_lt hconn (lt_of_lt_of_le hgz (min_le_right _ _))]
      exact lt_of_lt_of_le hgz (min_le_left _ _)
    · rw [hdr, liftHom_apply, cd_eq_of_lt hconn (lt_of_lt_of_le hfd (min_le_right _ _))]
      exact lt_of_lt_of_le hfd (min_le_left _ _)
  · exact ⟨{ toEquiv := Equiv.refl X
             uniformContinuous_toFun := huc1
             uniformContinuous_invFun := huc2 }⟩
