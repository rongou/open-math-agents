import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1
import Mathlib

namespace Erdos99Local

open Set Equiv

/-- Sorting distinct real angles and rotating their indices gives
one cyclic orbit. Consecutive indices bound a gap, and the wrap
goes directly from the largest to the smallest angle. -/
theorem angle_order_rotation {D : Type*} [Fintype D]
    (angle : D → ℝ) (distinct : Function.Injective angle) :
    ∃ rotation : Perm D,
      (∀ x y, ∃ n : ℕ, rotation^[n] x = y) ∧
      ∀ x, (angle x < angle (rotation x) ∧
        ∀ y, angle y ∉ Ioo (angle x) (angle (rotation x))) ∨
        (∀ y, angle (rotation x) ≤ angle y ∧ angle y ≤ angle x) := by
  classical
  cases hcard : Fintype.card D with
  | zero =>
    have he := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨1, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | succ n =>
    let angles := Finset.univ.image angle
    have hc : angles.card = n + 1 := by
      rw [show angles.card = Fintype.card D from
        (Finset.card_image_of_injective _ distinct).trans Finset.card_univ, hcard]
    let sorted := angles.orderIsoOfFin hc
    let atAngle : D ≃ angles := Equiv.ofBijective
      (fun x => ⟨angle x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
      ⟨fun _ _ h => distinct (congrArg Subtype.val h), by
        intro z
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp z.property
        exact ⟨x, Subtype.ext hx⟩⟩
    let index := atAngle.trans sorted.symm.toEquiv
    let rot := (index.trans (finRotate (n + 1))).trans index.symm
    have next (x : D) : index (rot x) = finRotate (n + 1) (index x) :=
      index.apply_symm_apply _
    have angleAt (i : Fin (n + 1)) : angle (index.symm i) = (sorted i).val :=
      congrArg Subtype.val (atAngle.apply_symm_apply (sorted i))
    have monotone : StrictMono (fun i => angle (index.symm i)) := by
      intro i j h
      change angle (index.symm i) < angle (index.symm j)
      rw [angleAt, angleAt]
      exact sorted.strictMono h
    refine ⟨rot, ?_, ?_⟩
    · intro x y
      let k := index y - index x
      refine ⟨k.val, index.injective ?_⟩
      have iterate (m : ℕ) : index (rot^[m] x) = (finRotate (n + 1))^[m] (index x) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', next, ih]
      rw [iterate, ← finCycle_eq_finRotate_iterate (k := k), finCycle_apply]
      change index x + (index y - index x) = index y
      exact (add_comm (index x) (index y - index x)).trans (sub_add_cancel _ _)
    · intro x
      by_cases last : index x = Fin.last n
      · right
        have hzero : index (rot x) = 0 := by
          apply Fin.ext
          rw [next, coe_finRotate, if_pos last]
          rfl
        intro y
        have hlo := monotone.monotone (show index (rot x) ≤ index y by rw [hzero]; exact Fin.zero_le _)
        have hhi := monotone.monotone (show index y ≤ index x by rw [last]; exact Fin.le_last _)
        simpa only [Equiv.symm_apply_apply] using And.intro hlo hhi
      · left
        have hidx : (index (rot x)).val = (index x).val + 1 := by
          rw [next, coe_finRotate_of_ne_last last]
        have hlt : index x < index (rot x) := by
          rw [Fin.lt_def, hidx]
          omega
        refine ⟨by simpa only [Equiv.symm_apply_apply] using monotone hlt, ?_⟩
        intro y hy
        have h₁ : index x < index y := by
          apply monotone.lt_iff_lt.mp
          simpa only [Equiv.symm_apply_apply] using hy.1
        have h₂ : index y < index (rot x) := by
          apply monotone.lt_iff_lt.mp
          simpa only [Equiv.symm_apply_apply] using hy.2
        rw [Fin.lt_def] at h₁ h₂
        omega

/-- The principal arguments of distinct unit directions are distinct.
They may therefore be used as the input to the cyclic angle ordering. -/
theorem unit_directions_arg_injective {D : Type*} (direction : D → ℂ)
    (distinct : Function.Injective direction) (unit : ∀ x, ‖direction x‖ = 1) :
    Function.Injective (fun x => (direction x).arg) := by
  intro x y h
  have hx := Complex.norm_mul_exp_arg_mul_I (direction x)
  have hy := Complex.norm_mul_exp_arg_mul_I (direction y)
  rw [unit x, Complex.ofReal_one, one_mul] at hx
  rw [unit y, Complex.ofReal_one, one_mul] at hy
  exact distinct (hx.symm.trans ((congrArg (fun θ : ℝ => Complex.exp (θ * Complex.I)) h).trans hy))

/-- The sorted rotation produces a lifted angular gap between each
unit direction and its successor. At the wrap, the upper endpoint is
lifted by a full turn. This also handles a vertex with one direction. -/
theorem unit_direction_rotation_gaps {D : Type*} [Fintype D]
    (direction : D → ℂ) (distinct : Function.Injective direction)
    (unit : ∀ x, ‖direction x‖ = 1) :
    ∃ rotation : Perm D,
      (∀ x y, ∃ n : ℕ, rotation^[n] x = y) ∧
      ∀ x, ∃ lo hi : ℝ, lo < hi ∧
        Complex.exp (lo * Complex.I) = direction x ∧
        Complex.exp (hi * Complex.I) = direction (rotation x) ∧
        ∀ θ ∈ Ioo lo hi, ∀ y, Complex.exp (θ * Complex.I) ≠ direction y := by
  let angle := fun x => (direction x).arg
  have represents (x : D) : Complex.exp (angle x * Complex.I) = direction x := by
    simpa [angle, unit x] using Complex.norm_mul_exp_arg_mul_I (direction x)
  obtain ⟨rot, orbit, ordered⟩ :=
    angle_order_rotation angle (unit_directions_arg_injective direction distinct unit)
  have periodic (t : ℝ) :
      Complex.exp ((↑(t + 2 * Real.pi) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) := by
    push_cast
    exact Complex.exp_mul_I_periodic (t : ℂ)
  have lifts {θ : ℝ} {y : D} (h : Complex.exp (θ * Complex.I) = direction y) :
      ∃ k : ℤ, θ = angle y + k * (2 * Real.pi) := by
    rw [← represents y] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.intCast_re, Complex.intCast_im] using him
  have hperiod : 0 ≤ 2 * Real.pi := by positivity
  have outsideLow {θ : ℝ} {y : D} {k : ℤ} (hk : k ≤ -1)
      (he : θ = angle y + k * (2 * Real.pi)) : θ ≤ -Real.pi := by
    have hs := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ -1 by exact_mod_cast hk) hperiod
    have hb := Complex.arg_le_pi (direction y)
    change angle y ≤ Real.pi at hb
    linarith
  have outsideHigh {θ : ℝ} {y : D} {k : ℤ} (hk : 1 ≤ k)
      (he : θ = angle y + k * (2 * Real.pi)) : Real.pi < θ := by
    have hs := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ k by exact_mod_cast hk) hperiod
    have hb := Complex.neg_pi_lt_arg (direction y)
    change -Real.pi < angle y at hb
    linarith
  refine ⟨rot, orbit, fun x => ?_⟩
  have hlo : -Real.pi < angle x := Complex.neg_pi_lt_arg (direction x)
  have hhi : angle (rot x) ≤ Real.pi := Complex.arg_le_pi (direction (rot x))
  rcases ordered x with ⟨h, empty⟩ | wrap
  · refine ⟨angle x, angle (rot x), h, represents x, represents (rot x), ?_⟩
    intro θ hθ y hhit
    obtain ⟨k, hk⟩ := lifts hhit
    have kz : k = 0 := by
      by_contra hn
      have cases : k ≤ -1 ∨ 1 ≤ k := by omega
      exact cases.elim (fun h => (hlo.trans hθ.1).not_ge (outsideLow h hk))
        (fun h => ((hθ.2).trans_le hhi).not_ge (outsideHigh h hk).le)
    subst k
    simp at hk
    exact empty y (hk ▸ hθ)
  · refine ⟨angle x, angle (rot x) + 2 * Real.pi, ?_, represents x,
      (periodic _).trans (represents (rot x)), ?_⟩
    · have hlast : angle x ≤ Real.pi := Complex.arg_le_pi (direction x)
      have hfirst : -Real.pi < angle (rot x) := Complex.neg_pi_lt_arg (direction (rot x))
      linarith
    · intro θ hθ y hhit
      obtain ⟨k, hk⟩ := lifts hhit
      have hupper := hθ.2
      have hlower := hθ.1
      have bounds := wrap y
      have cases : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
      rcases cases with h | rfl | rfl | h
      · exact (hlo.trans hlower).not_ge (outsideLow h hk)
      · push_cast at hk
        linarith [bounds.2]
      · push_cast at hk
        linarith [bounds.1]
      · have hb : -Real.pi < angle y := Complex.neg_pi_lt_arg (direction y)
        have hs := mul_le_mul_of_nonneg_right
          (show (2 : ℝ) ≤ k by exact_mod_cast h) hperiod
        linarith

/-- The angular rotations and their gap certificates for all
vertices of a finite unit-contact drawing. -/
theorem contact_graph_angular_rotations {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1) :
    ∃ rotation : ∀ v, Perm (G.neighborSet v),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      ∀ v (x : G.neighborSet v), ∃ lo hi : ℝ, lo < hi ∧
        Complex.exp (lo * Complex.I) = point x.val - point v ∧
        Complex.exp (hi * Complex.I) = point (rotation v x).val - point v ∧
        ∀ θ ∈ Ioo lo hi, ∀ y : G.neighborSet v,
          Complex.exp (θ * Complex.I) ≠ point y.val - point v := by
  classical
  have localOrder (v : V) :=
    unit_direction_rotation_gaps (fun x : G.neighborSet v => point x.val - point v)
      (fun x y h => Subtype.ext (injective (sub_left_inj.mp h)))
      (fun x => by rw [← dist_eq_norm, dist_comm]; exact unit x.property)
  choose rotation orbit gaps using localOrder
  exact ⟨rotation, orbit, gaps⟩


end Erdos99Local


namespace Erdos99Local

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private def dartNeighbors : G.Dart ≃ Σ v, G.neighborSet v where
  toFun d := ⟨d.fst, d.snd, d.adj⟩
  invFun s := G.dartOfNeighborSet s.1 s.2
  left_inv d := by cases d; rfl
  right_inv s := by cases s; rfl

/-- Traverse a dart, then take the successor of its reverse in the local
cyclic order at the arrival vertex. -/
def faceSuccessor (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) : Equiv.Perm G.Dart :=
  ((Dart.symm_involutive.toPerm.trans dartNeighbors).trans
    (Equiv.sigmaCongrRight rotation)).trans dartNeighbors.symm

@[simp]
theorem faceSuccessor_fst (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    (faceSuccessor rotation d).fst = d.snd := rfl

@[simp]
theorem faceSuccessor_snd (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    (faceSuccessor rotation d).snd = (rotation d.snd ⟨d.fst, d.adj.symm⟩).val := rfl

theorem faceSuccessor_ne (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    faceSuccessor rotation d ≠ d := by
  intro h
  exact d.snd_ne_fst ((faceSuccessor_fst rotation d).symm.trans (congrArg (fun e : G.Dart => e.fst) h))

/-- A three-dart face walk exhibits a triangle in the contact graph. -/
theorem triangle_of_faceSuccessor_three (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (d : G.Dart) (h : faceSuccessor rotation (faceSuccessor rotation (faceSuccessor rotation d)) = d) :
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  let e := faceSuccessor rotation d
  let f := faceSuccessor rotation e
  have he : e.fst = d.snd := faceSuccessor_fst rotation d
  have hf : f.fst = e.snd := faceSuccessor_fst rotation e
  have hend : f.snd = d.fst := by
    rw [← faceSuccessor_fst rotation f, h]
  exact ⟨d.fst, d.snd, e.snd, d.adj, he ▸ e.adj, hf ▸ hend ▸ f.adj⟩

/-- A two-dart face walk runs along a single edge twice. When each local
rotation has no fixed point at vertices of degree greater than one,
neither endpoint has any other neighbor. -/
theorem isolated_edge_of_faceSuccessor_two (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (hrotation : ∀ v (x : G.neighborSet v), rotation v x = x → ∀ y, y = x)
    (d : G.Dart) (h : faceSuccessor rotation (faceSuccessor rotation d) = d) :
    (∀ x, G.Adj d.fst x → x = d.snd) ∧ (∀ x, G.Adj d.snd x → x = d.fst) := by
  let e := faceSuccessor rotation d
  have he : e = d.symm := by
    apply Dart.ext
    apply Prod.ext
    · exact faceSuccessor_fst rotation d
    · exact (faceSuccessor_fst rotation e).symm.trans (congrArg (fun e : G.Dart => e.fst) h)
  have he' : faceSuccessor rotation d.symm = d := by
    change faceSuccessor rotation e = d at h
    simpa only [he] using h
  constructor
  · intro x hx
    have fixed : rotation d.fst ⟨d.snd, d.adj⟩ = ⟨d.snd, d.adj⟩ :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) he')
    exact congrArg Subtype.val (hrotation d.fst _ fixed ⟨x, hx⟩)
  · intro x hx
    have fixed : rotation d.snd ⟨d.fst, d.adj.symm⟩ = ⟨d.fst, d.adj.symm⟩ :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) he)
    exact congrArg Subtype.val (hrotation d.snd _ fixed ⟨x, hx⟩)

/-- If a four-dart face walk returns to its first vertex after two
steps, its three vertices form a set closed under adjacency. The local
rotations are assumed to act transitively on each neighbor set. -/
theorem closed_three_of_faceSuccessor_four
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (d₀ d₁ d₂ d₃ : G.Dart)
    (h₀ : faceSuccessor rotation d₀ = d₁) (h₁ : faceSuccessor rotation d₁ = d₂)
    (h₂ : faceSuccessor rotation d₂ = d₃) (h₃ : faceSuccessor rotation d₃ = d₀)
    (hrepeated : d₀.fst = d₂.fst) :
    ∃ S : Finset V, S.card ≤ 3 ∧ d₀.fst ∈ S ∧
      ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
  classical
  have e₀ : d₁.fst = d₀.snd := h₀ ▸ faceSuccessor_fst rotation d₀
  have e₁ : d₂.fst = d₁.snd := h₁ ▸ faceSuccessor_fst rotation d₁
  have e₂ : d₃.fst = d₂.snd := h₂ ▸ faceSuccessor_fst rotation d₂
  have e₃ : d₀.fst = d₃.snd := h₃ ▸ faceSuccessor_fst rotation d₃
  have flip₀ : d₁ = d₀.symm := Dart.ext _ _
    (Prod.ext e₀ (e₁.symm.trans hrepeated.symm))
  have flip₂ : d₃ = d₂.symm := Dart.ext _ _
    (Prod.ext e₂ (e₃.symm.trans hrepeated))
  have leaf (d : G.Dart) (h : faceSuccessor rotation d = d.symm) :
      ∀ y, G.Adj d.snd y → y = d.fst := by
    let x : G.neighborSet d.snd := ⟨d.fst, d.adj.symm⟩
    have fixed : rotation d.snd x = x :=
      Subtype.ext (congrArg (fun e : G.Dart => e.snd) h)
    intro y hy
    obtain ⟨n, hn⟩ := orbit d.snd x ⟨y, hy⟩
    have hnx : (rotation d.snd)^[n] x = x := Function.IsFixedPt.iterate fixed n
    exact (congrArg Subtype.val (hnx.symm.trans hn)).symm
  have leaf₀ := leaf d₀ (h₀.trans flip₀)
  have leaf₂ := leaf d₂ (h₂.trans flip₂)
  let a := d₀.fst
  let b : G.neighborSet a := ⟨d₀.snd, d₀.adj⟩
  let c : G.neighborSet a := ⟨d₂.snd, by
    change G.Adj d₀.fst d₂.snd
    rw [hrepeated]
    exact d₂.adj⟩
  have bc : rotation a b = c := by
    apply Subtype.ext
    have h := flip₀ ▸ h₁
    exact congrArg (fun e : G.Dart => e.snd) h
  have cb : rotation a c = b := by
    have h := flip₂ ▸ h₃
    have hd : faceSuccessor rotation (G.dartOfNeighborSet d₂.snd
        ⟨a, c.property.symm⟩) = d₀ := by
      convert h using 2
      exact Dart.ext _ _ (Prod.ext rfl hrepeated)
    exact Subtype.ext (congrArg (fun e : G.Dart => e.snd) hd)
  have center (y : V) (hy : G.Adj a y) : y = b.val ∨ y = c.val := by
    obtain ⟨n, hn⟩ := orbit a b ⟨y, hy⟩
    have both : ∀ k : ℕ, (rotation a)^[k] b = b ∨ (rotation a)^[k] b = c := by
      intro k
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · exact Or.inr ((congrArg (rotation a) h).trans bc)
        · exact Or.inl ((congrArg (rotation a) h).trans cb)
    rcases both n with h | h
    · exact Or.inl (congrArg Subtype.val (hn.symm.trans h))
    · exact Or.inr (congrArg Subtype.val (hn.symm.trans h))
  refine ⟨{a, b.val, c.val}, ?_, by simp [a], ?_⟩
  · exact Finset.card_le_three
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (center y hy)
    · exact Or.inl (leaf₀ y hy)
    · exact Or.inl ((leaf₂ y hy).trans hrepeated.symm)

/-- Four-edge face walks are simple in a connected graph with at
least four vertices and cyclic local rotations. -/
theorem faceSuccessor_four_distinct_vertices [Fintype V]
    (connected : G.Connected) (hcard : 4 ≤ Fintype.card V)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (d₀ d₁ d₂ d₃ : G.Dart)
    (h₀ : faceSuccessor rotation d₀ = d₁) (h₁ : faceSuccessor rotation d₁ = d₂)
    (h₂ : faceSuccessor rotation d₂ = d₃) (h₃ : faceSuccessor rotation d₃ = d₀) :
    Function.Injective ![d₀.fst, d₁.fst, d₂.fst, d₃.fst] := by
  classical
  have large {S : Finset V} {x : V} (hx : x ∈ S)
      (closed : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ S) : 4 ≤ S.card := by
    have stays {u v : V} (walk : G.Walk u v) : u ∈ S → v ∈ S := by
      induction walk with
      | nil => exact id
      | cons h _ ih => exact fun hm => ih (closed _ hm _ h)
    have full : S = Finset.univ := by
      ext v
      obtain ⟨walk⟩ := connected x v
      simp [stays walk hx]
    simpa [full] using hcard
  have e₀₂ : d₀.fst ≠ d₂.fst := by
    intro he
    obtain ⟨S, hS, hm, hc⟩ :=
      closed_three_of_faceSuccessor_four rotation orbit d₀ d₁ d₂ d₃ h₀ h₁ h₂ h₃ he
    exact (by have := large hm hc; omega : False)
  have e₁₃ : d₁.fst ≠ d₃.fst := by
    intro he
    obtain ⟨S, hS, hm, hc⟩ :=
      closed_three_of_faceSuccessor_four rotation orbit d₁ d₂ d₃ d₀ h₁ h₂ h₃ h₀ he
    exact (by have := large hm hc; omega : False)
  have adjacent {d e : G.Dart} (h : faceSuccessor rotation d = e) : d.fst ≠ e.fst := by
    rw [← h, faceSuccessor_fst]
    exact d.fst_ne_snd
  have e₀₁ := adjacent h₀
  have e₁₂ := adjacent h₁
  have e₂₃ := adjacent h₂
  have e₃₀ := adjacent h₃
  intro i j he
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    first | exact e₀₁ he | exact e₀₁ he.symm
          | exact e₀₂ he | exact e₀₂ he.symm
          | exact e₃₀ he | exact e₃₀ he.symm
          | exact e₁₂ he | exact e₁₂ he.symm
          | exact e₁₃ he | exact e₁₃ he.symm
          | exact e₂₃ he | exact e₂₃ he.symm

/-- The length recorded by a cycle factor really is a return time
for the face walk at each dart in that cycle. -/
theorem faceSuccessor_cycle_returns [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    {c : Equiv.Perm G.Dart} (hc : c ∈ (faceSuccessor rotation).cycleFactorsFinset)
    {d : G.Dart} (hd : d ∈ c.support) :
    (faceSuccessor rotation)^[c.support.card] d = d := by
  classical
  let σ := faceSuccessor rotation
  have hcycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have he := (σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc d).mpr hd
  calc
    _ = (σ ^ c.support.card) d := by rw [Equiv.Perm.coe_pow]
    _ = (c ^ c.support.card) d := by rw [he, Equiv.Perm.cycleOf_pow_apply_self]
    _ = d := by rw [← hcycle.orderOf, pow_orderOf_eq_one, Equiv.Perm.one_apply]


/-- Once an exterior cycle is identified, the sum of all face lengths
counts the two darts of each edge. Euler's relation and the individual
face-length lower bounds then force equality face by face. -/
theorem faceSuccessor_count [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : Equiv.Perm G.Dart) (m : ℕ)
    (houter : outer ∈ (faceSuccessor rotation).cycleFactorsFinset)
    (heuler : G.edgeFinset.card + 1 = Fintype.card V +
      ((faceSuccessor rotation).cycleFactorsFinset.erase outer).card)
    (hends : 2 * m ≤ outer.support.card)
    (hbounded : ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer,
      4 ≤ c.support.card) :
    G.edgeFinset.card + m + 2 ≤ 2 * Fintype.card V ∧
      (G.edgeFinset.card + m + 2 = 2 * Fintype.card V →
        outer.support.card = 2 * m ∧
        ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer, c.support.card = 4) := by
  let σ := faceSuccessor rotation
  let bounded := σ.cycleFactorsFinset.erase outer
  let length (c : Equiv.Perm G.Dart) := c.support.card
  have full : σ.support = Finset.univ := by
    ext d
    simp [σ, faceSuccessor_ne]
  have total : ∑ c ∈ σ.cycleFactorsFinset, length c = 2 * G.edgeFinset.card := by
    calc
      _ = σ.cycleType.sum := rfl
      _ = σ.support.card := σ.sum_cycleType
      _ = _ := by rw [full, Finset.card_univ, G.dart_card_eq_twice_card_edges]
  have split : (∑ c ∈ bounded, length c) + length outer = 2 * G.edgeFinset.card :=
    (Finset.sum_erase_add _ _ houter).trans total
  have floor : (∑ _c ∈ bounded, (4 : ℕ)) = 4 * bounded.card := by
    simp [Nat.mul_comm]
  have hmin : (∑ _c ∈ bounded, (4 : ℕ)) ≤ ∑ c ∈ bounded, length c :=
    Finset.sum_le_sum hbounded
  change G.edgeFinset.card + 1 = Fintype.card V + bounded.card at heuler
  change 2 * m ≤ length outer at hends
  constructor
  · omega
  · intro equality
    have hexact : (∑ _c ∈ bounded, (4 : ℕ)) = ∑ c ∈ bounded, length c := by omega
    refine ⟨?_, ?_⟩
    · change length outer = 2 * m
      omega
    · intro c hc
      exact ((Finset.sum_eq_sum_iff_of_le hbounded).mp hexact c hc).symm

/-- Once the exterior walk visits all endpoints of the diameter
matching, it has at least twice as many slots as diameter pairs.
At equality every slot is a distinct diameter endpoint. -/
theorem exterior_slots_of_matching [Fintype V] [DecidableEq V]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (outer : Finset G.Dart)
    (covers : ∀ d : diameter.Dart, ∃ e ∈ outer, e.fst = d.fst) :
    2 * diameter.edgeFinset.card ≤ outer.card ∧
      (outer.card = 2 * diameter.edgeFinset.card →
        outer.image (fun e => e.fst) =
          Finset.univ.image (fun d : diameter.Dart => d.fst) ∧
        Set.InjOn (fun e : G.Dart => e.fst) outer) := by
  let ends := Finset.univ.image (fun d : diameter.Dart => d.fst)
  let visited := outer.image (fun e => e.fst)
  have injective : Function.Injective (fun d : diameter.Dart => d.fst) := by
    intro d e h
    change d.fst = e.fst at h
    apply Dart.ext
    exact Prod.ext h (matching d.adj (h.symm ▸ e.adj))
  have endsCard : ends.card = 2 * diameter.edgeFinset.card := by
    rw [show ends.card = Fintype.card diameter.Dart by
      exact (Finset.card_image_of_injective _ injective).trans Finset.card_univ]
    exact diameter.dart_card_eq_twice_card_edges
  have subset : ends ⊆ visited := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e, he, heq⟩ := covers d
    exact Finset.mem_image.mpr ⟨e, he, heq⟩
  have h₁ := Finset.card_le_card subset
  have h₂ : visited.card ≤ outer.card := Finset.card_image_le
  constructor
  · omega
  · intro equality
    have eq : visited.card = ends.card := by omega
    exact ⟨(Finset.eq_of_subset_of_card_le subset eq.le).symm,
      Finset.injOn_of_card_image_eq (by
        change visited.card = outer.card
        omega)⟩

/-- The non-strict mixed bound and its equality structure follow
from the Euler relation and the two face-incidence bounds. -/
theorem mixed_count_of_face_cycles [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (outer : Equiv.Perm G.Dart)
    (houter : outer ∈ (faceSuccessor rotation).cycleFactorsFinset)
    (heuler : G.edgeFinset.card + 1 = Fintype.card V +
      ((faceSuccessor rotation).cycleFactorsFinset.erase outer).card)
    (covers : ∀ d : diameter.Dart, ∃ e ∈ outer.support, e.fst = d.fst)
    (hbounded : ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer,
      4 ≤ c.support.card) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
      (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
        outer.support.image (fun e => e.fst) =
          Finset.univ.image (fun d : diameter.Dart => d.fst) ∧
        Set.InjOn (fun e : G.Dart => e.fst) outer.support ∧
        ∀ c ∈ (faceSuccessor rotation).cycleFactorsFinset.erase outer, c.support.card = 4) := by
  obtain ⟨hb, hslots⟩ := exterior_slots_of_matching diameter matching outer.support covers
  obtain ⟨hle, hfaces⟩ := faceSuccessor_count rotation outer diameter.edgeFinset.card
    houter heuler hb hbounded
  refine ⟨hle, fun he => ?_⟩
  obtain ⟨houterEq, hinnerEq⟩ := hfaces he
  obtain ⟨hverts, hinj⟩ := hslots houterEq
  exact ⟨hverts, hinj, hinnerEq⟩


end Erdos99Local


namespace Erdos99Local

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At one endpoint of a diameter pair, the diameter vector strictly
separates that endpoint from every other point. -/
theorem diameter_exposes {p q r : E} (hr : r ≠ p) (h : dist r q ≤ dist p q) :
    ⟪r - p, p - q⟫_ℝ < 0 := by
  have hd : ‖r - q‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    gcongr
  rw [show r - q = (r - p) + (p - q) by abel, norm_add_sq_real] at hd
  have hrp : 0 < ‖r - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  nlinarith only [hd, sq_pos_of_pos hrp]

/-- Two points in the closed half-unit ball can be unit separated
only when they lie on opposite sides of its center. -/
theorem half_unit_collinear {a b o : E}
    (ha : dist a o ≤ 1 / 2) (hb : dist o b ≤ 1 / 2) (hab : 1 ≤ dist a b) :
    ‖o - b‖ • (a - o) = ‖a - o‖ • (o - b) := by
  rw [dist_eq_norm] at ha hb hab
  have hadd : (a - o) + (o - b) = a - b := by abel
  apply norm_add_eq_iff_real.mp
  rw [hadd]
  have htriangle := norm_add_le (a - o) (o - b)
  rw [hadd] at htriangle
  linarith

/-- Distinct contact edges of a unit-separated set have distinct
midpoints. Edges here are represented by their endpoint pairs. -/
theorem contact_midpoint_unique {a b c d : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : a ≠ c → 1 ≤ dist a c)
    (hm : (1 / 2 : ℝ) • (a + b) = (1 / 2 : ℝ) • (c + d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hs : a + b = c + d := (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) hm
  by_cases he : a = c
  · exact Or.inl ⟨he, by rw [he, add_right_inj] at hs; exact hs⟩
  let o := (1 / 2 : ℝ) • (a + b)
  have hc : o = (1 / 2 : ℝ) • (c + d) := hm
  have hnorm (x y : E) (h : dist x y = 1) :
      ‖x - (1 / 2 : ℝ) • (x + y)‖ = 1 / 2 := by
    rw [show x - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (x - y) by module,
      norm_smul, ← dist_eq_norm, h]
    norm_num
  have ha : ‖a - o‖ = 1 / 2 := hnorm a b hab
  have hc' : ‖o - c‖ = 1 / 2 := by
    rw [norm_sub_rev, hc]
    exact hnorm c d hcd
  have h := half_unit_collinear (dist_eq_norm a o ▸ ha.le)
    (dist_eq_norm o c ▸ hc'.le) (hac he)
  rw [ha, hc'] at h
  have heq : a - o = o - c :=
    (smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)) h
  have hsum : a + c = c + d := by
    calc
      a + c = o + o := by
        calc
          a + c = (a - o) + (o + c) := by abel
          _ = o + o := by rw [heq]; abel
      _ = c + d := by rw [hc]; module
  have had : a = d := by
    rw [add_comm c d, add_left_inj] at hsum
    exact hsum
  exact Or.inr ⟨had, by rw [had, add_comm c d, add_right_inj] at hs; exact hs⟩

/-- The drawing of a contact edge contains no other vertex of the
unit-separated set. -/
theorem contact_segment_vertex {a b c : E} (hab : dist a b = 1)
    (hac : c ≠ a → 1 ≤ dist c a) (hc : c ∈ segment ℝ a b) :
    c = a ∨ c = b := by
  obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hc
  rcases ht.2.eq_or_lt with he | hlt
  · subst t
    exact Or.inr (AffineMap.lineMap_apply_one _ _)
  by_cases he : AffineMap.lineMap a b t = a
  · exact Or.inl he
  have hd := hac he
  rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
    norm_smul, ← dist_eq_norm, dist_comm b a, hab, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_one] at hd
  exact (not_lt_of_ge hd hlt).elim


/-- A common interior point of two unit contact edges forces the two
unordered endpoint pairs to coincide. -/
theorem contact_segments_no_crossing {a b c d q : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hsep : ∀ x ∈ ({a, b} : Set E), ∀ y ∈ ({c, d} : Set E),
      x ≠ y → 1 ≤ dist x y)
    (hq₁ : q ∈ openSegment ℝ a b) (hq₂ : q ∈ openSegment ℝ c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let firstHalf (x y : E) := ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ AffineMap.lineMap x y t = q
  have chooseHalf {x y : E} (h : q ∈ openSegment ℝ x y) :
      firstHalf x y ∨ firstHalf y x := by
    obtain ⟨t, ht, he⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset h
    rcases le_or_gt t (1 / 2) with hle | hgt
    · exact Or.inl ⟨t, ht.1, hle, he⟩
    · exact Or.inr ⟨1 - t, by linarith [ht.2], by linarith,
        (AffineMap.lineMap_apply_one_sub y x t).trans he⟩
  have fromStart {x y : E} {t : ℝ} (hxy : dist x y = 1) (ht : 0 ≤ t) :
      dist (AffineMap.lineMap x y t) x = t := by
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
      norm_smul, ← dist_eq_norm, dist_comm y x, hxy, Real.norm_eq_abs,
      abs_of_nonneg ht, mul_one]
  have firstHalves {x y z w : E} (hxy : dist x y = 1) (hzw : dist z w = 1)
      (hs : x ≠ z → 1 ≤ dist x z) (hx : firstHalf x y) (hz : firstHalf z w) :
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
    obtain ⟨t, ht, htmax, het⟩ := hx
    obtain ⟨s, hspos, hsmax, hes⟩ := hz
    have dt : dist q x = t := het ▸ fromStart hxy ht.le
    have ds : dist q z = s := hes ▸ fromStart hzw hspos.le
    by_cases he : x = z
    · subst z
      have hts : t = s := dt.symm.trans ds
      rw [← hts] at hes
      have h := het.trans hes.symm
      simp only [AffineMap.lineMap_apply_module', add_left_inj] at h
      have h := (smul_right_injective E ht.ne') h
      exact Or.inl ⟨rfl, sub_left_inj.mp h⟩
    · have triangle := dist_triangle x q z
      rw [dist_comm x q, dt, ds] at triangle
      have ht' : t = 1 / 2 := by linarith [hs he]
      have hs' : s = 1 / 2 := by linarith [hs he]
      apply contact_midpoint_unique hxy hzw hs
      calc
        (1 / 2 : ℝ) • (x + y) = AffineMap.lineMap x y t := by
          rw [ht', AffineMap.lineMap_apply_module']
          module
        _ = AffineMap.lineMap z w s := het.trans hes.symm
        _ = (1 / 2 : ℝ) • (z + w) := by
          rw [hs', AffineMap.lineMap_apply_module']
          module
  rcases chooseHalf hq₁ with ha | hb <;> rcases chooseHalf hq₂ with hc | hd
  · exact firstHalves hab hcd (hsep a (by simp) c (by simp)) ha hc
  · have h := firstHalves hab (dist_comm d c ▸ hcd) (hsep a (by simp) d (by simp)) ha hd
    exact h.symm
  · have h := firstHalves (dist_comm b a ▸ hab) hcd (hsep b (by simp) c (by simp)) hb hc
    exact h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)
  · have h := firstHalves (dist_comm b a ▸ hab) (dist_comm d c ▸ hcd)
      (hsep b (by simp) d (by simp)) hb hd
    exact h.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩)

/-- Closed contact segments of distinct edges meet only at a shared
endpoint, giving the incidence condition of a straight-line drawing. -/
theorem contact_segments_meet_at_vertex {a b c d q : E}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hsep : ∀ x ∈ ({a, b} : Set E), ∀ y ∈ ({c, d} : Set E),
      x ≠ y → 1 ≤ dist x y)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hq₁ : q ∈ segment ℝ a b) (hq₂ : q ∈ segment ℝ c d) :
    (q = a ∨ q = b) ∧ (q = c ∨ q = d) := by
  have fromFirst (h : q = a ∨ q = b) : q = c ∨ q = d :=
    contact_segment_vertex hcd (hsep q (by simpa using h) c (by simp)) hq₂
  have fromSecond (h : q = c ∨ q = d) : q = a ∨ q = b :=
    contact_segment_vertex hab
      (fun he => dist_comm a q ▸ hsep a (by simp) q (by simpa using h) he.symm) hq₁
  rw [← insert_endpoints_openSegment] at hq₁ hq₂
  simp only [Set.mem_insert_iff] at hq₁ hq₂
  rcases hq₁ with ha | hb | h₁
  · exact ⟨Or.inl ha, fromFirst (Or.inl ha)⟩
  · exact ⟨Or.inr hb, fromFirst (Or.inr hb)⟩
  rcases hq₂ with hc | hd | h₂
  · exact ⟨fromSecond (Or.inl hc), Or.inl hc⟩
  · exact ⟨fromSecond (Or.inr hd), Or.inr hd⟩
  exact (hne (contact_segments_no_crossing hab hcd hsep h₁ h₂)).elim


/-- If both diagonals of a unit rhombus exceed one, its side directions
have inner product strictly between minus one half and one half. -/
theorem rhombus_direction_bound {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hminus : 1 < ‖u - v‖) (hplus : 1 < ‖u + v‖) :
    |⟪u, v⟫_ℝ| < 1 / 2 := by
  rw [abs_lt]
  have hm : 1 < ‖u - v‖ ^ 2 := by nlinarith [sq_nonneg (‖u - v‖ - 1)]
  have hp : 1 < ‖u + v‖ ^ 2 := by nlinarith [sq_nonneg (‖u + v‖ - 1)]
  rw [norm_sub_sq_real, hu, hv] at hm
  rw [norm_add_sq_real, hu, hv] at hp
  constructor <;> linarith

/-- Three unit directions in the plane cannot all meet at angles
strictly between 60 and 120 degrees. -/
theorem three_directions (u v w : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 / 2 ≤ |⟪u, v⟫_ℝ| ∨ 1 / 2 ≤ |⟪u, w⟫_ℝ| ∨ 1 / 2 ≤ |⟪v, w⟫_ℝ| := by
  have hGram :
      ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ * ⟪w, w⟫_ℝ +
        2 * ⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ -
        ⟪u, u⟫_ℝ * ⟪v, w⟫_ℝ ^ 2 - ⟪v, v⟫_ℝ * ⟪u, w⟫_ℝ ^ 2 -
        ⟪w, w⟫_ℝ * ⟪u, v⟫_ℝ ^ 2 = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial]
    ring
  simp only [real_inner_self_eq_norm_sq, hu, hv, hw, one_pow, one_mul] at hGram
  by_contra! h
  obtain ⟨huv, huw, hvw⟩ := h
  have hSquare {a : ℝ} (ha : |a| < 1 / 2) : a ^ 2 < 1 / 4 := by
    rw [← sq_abs]
    nlinarith only [ha, abs_nonneg a, sq_nonneg (|a| - 1 / 2)]
  have hProduct : |⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ| ≤ (1 / 2) * (1 / 2) * (1 / 2) := by
    rw [abs_mul, abs_mul]
    gcongr
  have hLower := neg_abs_le (⟪u, v⟫_ℝ * ⟪u, w⟫_ℝ * ⟪v, w⟫_ℝ)
  nlinarith only [hGram, hSquare huv, hSquare huw, hSquare hvw, hProduct, hLower]

/-- Four unit sides and two nonzero diagonals force the diagonals to
bisect one another in the plane. -/
theorem unit_quadrilateral_parallelogram
    {a b c d : EuclideanSpace ℝ (Fin 2)} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : dist a b = 1) (hbc : dist b c = 1)
    (hcd : dist c d = 1) (hda : dist d a = 1) : a + c = b + d := by
  let u := a - c
  let v := b - d
  let w := a + c - (b + d)
  have coordinates (x y : EuclideanSpace ℝ (Fin 2)) (h : dist x y = 1) :
      (x 0 - y 0)^2 + (x 1 - y 1)^2 = 1 := by
    have hh := real_inner_self_eq_norm_sq (x - y)
    rw [← dist_eq_norm, h, one_pow] at hh
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, PiLp.sub_apply, pow_two]
      using hh
  have e₁ := coordinates a b hab
  have e₂ := coordinates b c hbc
  have e₃ := coordinates c d hcd
  have e₄ := coordinates d a hda
  have uv : ⟪u, v⟫_ℝ = 0 := by
    simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (-e₁ + e₂ - e₃ + e₄) / 2
  have uw : ⟪u, w⟫_ℝ = 0 := by
    simp [u, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (e₁ - e₂ - e₃ + e₄) / 2
  have vw : ⟪v, w⟫_ℝ = 0 := by
    simp [v, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linear_combination (-e₁ - e₂ + e₃ + e₄) / 2
  apply sub_eq_zero.mp
  change w = 0
  by_contra hw
  have independent : LinearIndependent ℝ ![u, v, w] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i
      · exact sub_ne_zero.mpr hac
      · exact sub_ne_zero.mpr hbd
      · exact hw
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          real_inner_comm v u, real_inner_comm w u, real_inner_comm w v]
  have hcard := independent.fintype_card_le_finrank
  simp at hcard

/-- The nonzero diagonals of a planar unit quadrilateral are each
strictly shorter than two. -/
theorem unit_quadrilateral_diagonals_lt_two
    {a b c d : EuclideanSpace ℝ (Fin 2)} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : dist a b = 1) (hbc : dist b c = 1)
    (hcd : dist c d = 1) (hda : dist d a = 1) :
    dist a c < 2 ∧ dist b d < 2 := by
  have hp := unit_quadrilateral_parallelogram hac hbd hab hbc hcd hda
  let u := b - a
  let v := d - a
  have hu : ‖u‖ = 1 := by rw [show u = b - a from rfl, ← dist_eq_norm, dist_comm, hab]
  have hv : ‖v‖ = 1 := by rw [show v = d - a from rfl, ← dist_eq_norm, hda]
  have hplus : u + v = c - a := by
    calc
      u + v = (b + d) - a - a := by dsimp [u, v]; abel
      _ = c - a := by rw [← hp]; abel
  have hminus : u - v = b - d := by dsimp [u, v]; abel
  have hs₁ := norm_add_sq_real u v
  have hs₂ := norm_sub_sq_real u v
  rw [hplus, ← dist_eq_norm, dist_comm c a, hu, hv] at hs₁
  rw [hminus, ← dist_eq_norm, hu, hv] at hs₂
  have h₁ := dist_pos.mpr hac
  have h₂ := dist_pos.mpr hbd
  constructor <;> nlinarith [sq_pos_of_pos h₁, sq_pos_of_pos h₂]


/-- The arithmetic consequence of Euler's formula and the face-length
count. Equality forces all slots on the exterior walk to account for
diameter endpoints, with zero excess length on the bounded faces. -/
theorem mixed_count {v e m b f innerLength : ℕ}
    (he : e + 1 = v + f) (hwalk : b + innerLength = 2 * e)
    (houter : 2 * m ≤ b) (hinner : 4 * f ≤ innerLength) :
    e + m + 2 ≤ 2 * v ∧
      (e + m + 2 = 2 * v → b = 2 * m ∧ innerLength = 4 * f) := by
  omega


open Set Metric
open scoped InnerProductSpace

/-- A supporting point of a drawing inside a ball is in the closure
of the complement component containing the enclosing sphere. -/
theorem supporting_point_in_exterior_closure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : 1 < Module.rank ℝ E) {drawing : Set E} {r : ℝ} {anchor p v : E}
    (hdrawing : drawing ⊆ ball 0 r) (hanchor : anchor ∈ sphere 0 r)
    (hp : p ∈ ball 0 r) (hv : v ≠ 0)
    (hsupport : ∀ z ∈ drawing, ⟪z - p, v⟫_ℝ ≤ 0) :
    p ∈ closure (connectedComponentIn drawingᶜ anchor) := by
  let ray : ℝ → E := fun t => p + t • v
  have hray : Continuous ray := by dsimp [ray]; fun_prop
  have avoids : MapsTo ray (Ioi 0) drawingᶜ := by
    intro t ht hz
    have le := hsupport _ hz
    change ⟪p + t • v - p, v⟫_ℝ ≤ 0 at le
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at le
    exact (not_lt_of_ge le) (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  have hp' : ‖p‖ < r := by simpa [mem_ball, dist_zero_right] using hp
  have hr : 0 < r := (norm_nonneg p).trans_lt hp'
  let tmax := (r + ‖p‖ + 1) / ‖v‖
  have htmax : 0 < tmax := div_pos (by linarith [norm_nonneg p]) (norm_pos_iff.mpr hv)
  have size : ‖tmax • v‖ = r + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htmax]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have big : r ≤ ‖ray tmax‖ := by
    have ht := norm_add_le (ray tmax) (-p)
    rw [show ray tmax + -p = tmax • v by dsimp [ray]; abel, norm_neg, size] at ht
    linarith
  obtain ⟨t, ht, htSphere⟩ :=
    intermediate_value_Icc htmax.le hray.norm.continuousOn
      (show r ∈ Icc ‖ray 0‖ ‖ray tmax‖ from ⟨by simpa [ray] using hp'.le, big⟩)
  have hpos : 0 < t := by
    rcases ht.1.eq_or_lt with he | he
    · subst t
      simp [ray] at htSphere
      exact (hp'.ne htSphere).elim
    · exact he
  have hmeet : ray t ∈ sphere 0 r := by simpa [mem_sphere, dist_zero_right] using htSphere
  have sphereOutside : sphere (0 : E) r ⊆ drawingᶜ := by
    intro x hx hd
    exact ((mem_ball.mp (hdrawing hd)).ne (mem_sphere.mp hx))
  let C := connectedComponentIn drawingᶜ anchor
  have hchain : IsPreconnected (ray '' Ioi 0) :=
    isPreconnected_Ioi.image ray hray.continuousOn
  have hunion : IsPreconnected ((ray '' Ioi 0) ∪ sphere 0 r) :=
    IsPreconnected.union' ⟨ray t, mem_image_of_mem ray hpos, hmeet⟩ hchain
      (isConnected_sphere hdim 0 hr.le).isPreconnected
  have rayIn : MapsTo ray (Ioi 0) C := by
    intro x hx
    apply hunion.subset_connectedComponentIn (mem_union_right _ hanchor)
      (union_subset avoids.image_subset sphereOutside)
    exact mem_union_left _ (mem_image_of_mem ray hx)
  have zero : (0 : ℝ) ∈ closure (Ioi 0) := by simp
  simpa [ray] using map_mem_closure hray zero rayIn


/-- A diameter endpoint lies in the closure of the exterior component
whenever the drawing stays inside the convex hull of its vertices. -/
theorem diameter_endpoint_in_exterior_closure
    (hdim : 1 < Module.rank ℝ E) {vertices drawing : Set E} {r : ℝ} {anchor p q : E}
    (hull : drawing ⊆ convexHull ℝ vertices) (hball : drawing ⊆ ball 0 r)
    (hanchor : anchor ∈ sphere 0 r) (hp : p ∈ drawing) (hpq : p ≠ q)
    (hdiam : ∀ x ∈ vertices, dist x q ≤ dist p q) :
    p ∈ closure (connectedComponentIn drawingᶜ anchor) := by
  apply supporting_point_in_exterior_closure hdim hball hanchor (hball hp)
    (sub_ne_zero.mpr hpq)
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (p - q)).toLinearMap
  have convex : Convex ℝ (f ⁻¹' Iic (f p)) := (convex_Iic _).linear_preimage f
  have covers : vertices ⊆ f ⁻¹' Iic (f p) := by
    intro x hx
    by_cases h : x = p
    · simp [h]
    have exposes := diameter_exposes h (hdiam x hx)
    change ⟪p - q, x⟫_ℝ ≤ ⟪p - q, p⟫_ℝ
    rw [real_inner_comm x (p - q), real_inner_comm p (p - q)]
    rw [inner_sub_left] at exposes
    linarith
  intro z hz
  have le : f z ≤ f p := (convexHull_min covers convex) (hull hz)
  change ⟪p - q, z⟫_ℝ ≤ ⟪p - q, p⟫_ℝ at le
  rw [real_inner_comm z (p - q), real_inner_comm p (p - q)] at le
  rw [inner_sub_left]
  linarith


/-- In a sufficiently small disk around a vertex, the contact
drawing consists of the rays of its incident edges. Nonincident
segments stay away by closedness and finiteness. -/
theorem contact_drawing_local_rays {p : E} (edges : Finset (E × E))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1) :
    ∃ r > 0, ∀ q ∈ ball p r,
      (∃ e ∈ edges, q ∈ segment ℝ e.1 e.2) ↔
      ∃ e ∈ edges, ∃ t : ℝ, 0 ≤ t ∧
        ((e.1 = p ∧ q = p + t • (e.2 - p)) ∨
          (e.2 = p ∧ q = p + t • (e.1 - p))) := by
  classical
  let far := edges.filter (fun e => e.1 ≠ p ∧ e.2 ≠ p)
  let away := ⋃ e ∈ far, segment ℝ e.1 e.2
  have closed : IsClosed away := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have hp : p ∈ awayᶜ := by
    intro h
    obtain ⟨e, he, hp'⟩ := Set.mem_iUnion₂.mp h
    have ⟨he, h₁, h₂⟩ := Finset.mem_filter.mp he
    exact (contact_segment_vertex (unitLength e he) (separated e he) hp').elim
      (fun h => h₁ h.symm) (fun h => h₂ h.symm)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl p hp
  refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
  intro q hq
  have hd := mem_ball.mp hq
  have hnot : q ∉ away := hball (mem_ball.mpr (hd.trans_le (min_le_left _ _)))
  have param (x : E) (h : q ∈ segment ℝ p x) :
      ∃ t : ℝ, 0 ≤ t ∧ q = p + t • (x - p) := by
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset h
    exact ⟨t, ht.1, by rw [AffineMap.lineMap_apply_module', add_comm]⟩
  have inside {x : E} {t : ℝ} (ht : 0 ≤ t) (hx : dist p x = 1)
      (hq' : q = p + t • (x - p)) : q ∈ segment ℝ p x := by
    have hdist : dist q p = t := by
      rw [hq', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht, ← dist_eq_norm, dist_comm x p, hx, mul_one]
    rw [segment_eq_image_lineMap]
    refine ⟨t, ⟨ht, ?_⟩, ?_⟩
    · rw [← hdist]
      exact hd.le.trans (min_le_right _ _)
    · rw [AffineMap.lineMap_apply_module', add_comm, hq']
  constructor
  · rintro ⟨e, he, hs⟩
    by_cases h₁ : e.1 = p
    · obtain ⟨t, ht, eq⟩ := param e.2 (h₁ ▸ hs)
      exact ⟨e, he, t, ht, Or.inl ⟨h₁, eq⟩⟩
    by_cases h₂ : e.2 = p
    · obtain ⟨t, ht, eq⟩ := param e.1 (h₂ ▸ (segment_symm ℝ e.1 e.2 ▸ hs))
      exact ⟨e, he, t, ht, Or.inr ⟨h₂, eq⟩⟩
    exact (hnot (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h₁, h₂⟩, hs⟩)).elim
  · rintro ⟨e, he, t, ht, (⟨h₁, eq⟩ | ⟨h₂, eq⟩)⟩
    · exact ⟨e, he, h₁.symm ▸ inside ht (h₁ ▸ unitLength e he) eq⟩
    · refine ⟨e, he, ?_⟩
      rw [segment_symm]
      exact h₂.symm ▸ inside ht (h₂ ▸ (dist_comm e.1 e.2 ▸ unitLength e he)) eq


/-- A compact subsegment of the interior of a contact edge has a
connected strip of free space on either chosen side. The strip
belongs to one complement component along its full length. -/
theorem contact_edge_side_strip {a b n : E} (edges : Finset (E × E))
    (hab : dist a b = 1) (hn : n ≠ 0) (north : ⟪b - a, n⟫_ℝ = 0)
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (different : ∀ e ∈ edges,
      ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)))
    (separated : ∀ e ∈ edges, ∀ x ∈ ({a, b} : Set E),
      ∀ y ∈ ({e.1, e.2} : Set E), x ≠ y → 1 ≤ dist x y)
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    ∃ ε > 0, let strip := (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • n) ''
        (Icc l r ×ˢ Ioo 0 ε)
      IsConnected strip ∧ strip ⊆ (segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ := by
  let other := ⋃ e ∈ edges, segment ℝ e.1 e.2
  let mid := (AffineMap.lineMap a b) '' Icc l r
  have closed : IsClosed other := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have hc : Continuous (AffineMap.lineMap a b : ℝ → E) := by
    rw [AffineMap.coe_lineMap]
    fun_prop
  have compact : IsCompact mid := isCompact_Icc.image hc
  have hmid : mid ⊆ otherᶜ := by
    rintro q ⟨s, hs, rfl⟩ hother
    obtain ⟨e, he, hseg⟩ := Set.mem_iUnion₂.mp hother
    have hq : AffineMap.lineMap a b s ∈ segment ℝ a b :=
      segment_eq_image_lineMap ℝ a b ▸
        mem_image_of_mem _ ⟨(hl.trans_le hs.1).le, (hs.2.trans_lt hr).le⟩
    have hits := (contact_segments_meet_at_vertex hab (unitLength e he)
      (separated e he) (different e he) hq hseg).1
    have ne : a ≠ b := by intro he; simp [he] at hab
    simp [ne, (hl.trans_le hs.1).ne', (hs.2.trans_lt hr).ne] at hits
  obtain ⟨δ, hδ, hthick⟩ := compact.exists_thickening_subset_open closed.isOpen_compl hmid
  have hnorm := norm_pos_iff.mpr hn
  let ε := δ / ‖n‖
  refine ⟨ε, div_pos hδ hnorm, ?_, ?_⟩
  · apply ((isConnected_Icc hlr).prod (isConnected_Ioo (div_pos hδ hnorm))).image
    exact (hc.comp continuous_fst |>.add (continuous_snd.smul continuous_const)).continuousOn
  · rintro q ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hq
    rcases hq with hq | hq
    · have along (x : ℝ) : ⟪AffineMap.lineMap a b x - a, n⟫_ℝ = 0 := by
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
          real_inner_smul_left, north, mul_zero]
      obtain ⟨x, _, he⟩ := (segment_eq_image_lineMap ℝ a b).subset hq
      have h := along x
      rw [he, show AffineMap.lineMap a b s + t • n - a =
        (AffineMap.lineMap a b s - a) + t • n by abel,
        inner_add_left, along, real_inner_smul_left, real_inner_self_eq_norm_sq,
        zero_add] at h
      exact (mul_pos ht.1 (sq_pos_of_pos hnorm)).ne' h
    · have translated : AffineMap.lineMap a b s + t • n ∈ thickening δ mid := by
        apply Metric.mem_thickening_iff.mpr
        refine ⟨AffineMap.lineMap a b s, mem_image_of_mem _ hs, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (lt_div_iff₀ hnorm).mp ht.2
      exact hthick translated hq


/-- An angular interval containing no incident ray gives a connected
sector in the complement. Both bounding radial segments are in its
closure, including when the angular interval crosses a branch cut. -/
theorem contact_gap_sector {drawing : Set ℂ} {p : ℂ} {ρ lo hi : ℝ}
    (hρ : 0 < ρ) (hangle : lo < hi) (dirs : Set ℂ)
    (unitDir : ∀ v ∈ dirs, ‖v‖ = 1)
    (rays : ∀ z ∈ drawing ∩ ball p ρ, ∃ v ∈ dirs, ∃ t : ℝ, 0 ≤ t ∧ z = p + t • v)
    (gap : ∀ θ ∈ Ioo lo hi, Complex.exp (θ * Complex.I) ∉ dirs) :
    let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
    let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
    IsConnected sector ∧ sector ⊆ drawingᶜ ∧
      ∀ r ∈ Ioo 0 ρ, ∀ θ ∈ Icc lo hi, polar (r, θ) ∈ closure sector := by
  let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
  let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
  have hc : Continuous polar := by dsimp [polar]; fun_prop
  refine ⟨((isConnected_Ioo hρ).prod (isConnected_Ioo hangle)).image polar hc.continuousOn, ?_, ?_⟩
  · rintro z ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩ hz
    let u := Complex.exp (θ * Complex.I)
    have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hray : dist (p + r • u) p = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        hu, mul_one]
    obtain ⟨v, hv, t, ht, he⟩ := rays _ ⟨hz, mem_ball.mpr (hray.trans_lt hr.2)⟩
    change p + r • u = p + t • v at he
    have equality : r • u = t • v := add_left_cancel he
    have lengths := congrArg norm equality
    rw [norm_smul, norm_smul, hu, unitDir v hv, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr.1, abs_of_nonneg ht] at lengths
    rw [← lengths] at equality
    have huv := (smul_right_injective ℂ hr.1.ne') equality
    apply gap θ hθ
    change u ∈ dirs
    rwa [huv]
  · intro r hr θ hθ
    have hcont : Continuous fun x => polar (r, x) := hc.comp (continuous_const.prodMk continuous_id)
    have hcl : θ ∈ closure (Ioo lo hi) := by rwa [closure_Ioo hangle.ne]
    apply map_mem_closure hcont hcl
    intro x hx
    exact mem_image_of_mem polar ⟨hr, hx⟩

/-- The polar sector construction applies directly to a finite
unit-contact drawing at any gap in its incident directions. -/
theorem contact_vertex_sector {p : ℂ} (edges : Finset (ℂ × ℂ))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1)
    {lo hi : ℝ} (hangle : lo < hi)
    (gap : ∀ θ ∈ Ioo lo hi, ∀ e ∈ edges,
      (e.1 = p → Complex.exp (θ * Complex.I) ≠ e.2 - p) ∧
      (e.2 = p → Complex.exp (θ * Complex.I) ≠ e.1 - p)) :
    ∃ ρ > 0, let polar := fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)
      let sector := polar '' (Ioo 0 ρ ×ˢ Ioo lo hi)
      IsConnected sector ∧
        sector ⊆ (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ ∧
        ∀ r ∈ Ioo 0 ρ, ∀ θ ∈ Icc lo hi, polar (r, θ) ∈ closure sector := by
  obtain ⟨ρ, hρ, localRays⟩ := contact_drawing_local_rays edges unitLength separated
  let dirs : Set ℂ := {v | ∃ e ∈ edges,
    (e.1 = p ∧ v = e.2 - p) ∨ (e.2 = p ∧ v = e.1 - p)}
  refine ⟨ρ, hρ, contact_gap_sector hρ hangle dirs ?_ ?_ ?_⟩
  · rintro v ⟨e, he, (⟨h, rfl⟩ | ⟨h, rfl⟩)⟩
    · rw [← dist_eq_norm, ← h, dist_comm]
      exact unitLength e he
    · rw [← dist_eq_norm, ← h]
      exact unitLength e he
  · intro z hz
    obtain ⟨f, hf, hzF⟩ := Set.mem_iUnion₂.mp hz.1
    obtain ⟨e, he, t, ht, (⟨h, eq⟩ | ⟨h, eq⟩)⟩ :=
      (localRays z hz.2).mp ⟨f, hf, hzF⟩
    · exact ⟨e.2 - p, ⟨e, he, Or.inl ⟨h, rfl⟩⟩, t, ht, eq⟩
    · exact ⟨e.1 - p, ⟨e, he, Or.inr ⟨h, rfl⟩⟩, t, ht, eq⟩
  · rintro θ hθ ⟨e, he, (⟨h, eq⟩ | ⟨h, eq⟩)⟩
    · exact (gap θ hθ e he).1 h eq
    · exact (gap θ hθ e he).2 h eq


/-- The component on a fixed side of a contact edge is independent of
the point chosen along its interior and of the sufficiently small offset.
Its closure contains the whole closed edge. -/
theorem contact_edge_side_component {a b n : E} (edges : Finset (E × E))
    (hab : dist a b = 1) (hn : n ≠ 0) (north : ⟪b - a, n⟫_ℝ = 0)
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (different : ∀ e ∈ edges,
      ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)))
    (separated : ∀ e ∈ edges, ∀ x ∈ ({a, b} : Set E),
      ∀ y ∈ ({e.1, e.2} : Set E), x ≠ y → 1 ≤ dist x y) :
    let drawing := segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2
    ∃ anchor ∈ drawingᶜ, let C := connectedComponentIn drawingᶜ anchor
      segment ℝ a b ⊆ closure C ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap a b s + t • n ∈ C := by
  let drawing := segment ℝ a b ∪ ⋃ e ∈ edges, segment ℝ e.1 e.2
  let offset := fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • n
  let mid : ℝ := 1 / 2
  have hm₀ : 0 < mid := by norm_num [mid]
  have hm₁ : mid < 1 := by norm_num [mid]
  have strip (l r : ℝ) := contact_edge_side_strip edges hab hn north unitLength different separated (l := l) (r := r)
  obtain ⟨δ, hδ, connMid, freeMid⟩ := strip mid mid hm₀ (le_refl mid) hm₁
  let anchor := offset (mid, δ / 2)
  have anchorIn : anchor ∈ offset '' (Icc mid mid ×ˢ Ioo 0 δ) :=
    ⟨(mid, δ / 2), ⟨⟨le_rfl, le_rfl⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  let C := connectedComponentIn drawingᶜ anchor
  have midIn : offset '' (Icc mid mid ×ˢ Ioo 0 δ) ⊆ C :=
    connMid.isPreconnected.subset_connectedComponentIn anchorIn freeMid
  have offsets (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ ε > 0, ∀ t ∈ Ioo 0 ε, offset (s, t) ∈ C := by
    obtain ⟨ε, hε, conn, free⟩ :=
      strip (min s mid) (max s mid) (lt_min hs.1 hm₀) (min_le_max) (max_lt hs.2 hm₁)
    let τ := min δ ε / 2
    have hτ : 0 < τ := half_pos (lt_min hδ hε)
    have hτδ : τ < δ := by dsimp [τ]; linarith [min_le_left δ ε]
    have hτε : τ < ε := by dsimp [τ]; linarith [min_le_right δ ε]
    have bridge : offset (mid, τ) ∈ C :=
      midIn ⟨(mid, τ), ⟨⟨le_rfl, le_rfl⟩, ⟨hτ, hτδ⟩⟩, rfl⟩
    have bridgeIn : offset (mid, τ) ∈ offset '' (Icc (min s mid) (max s mid) ×ˢ Ioo 0 ε) :=
      ⟨(mid, τ), ⟨⟨min_le_right _ _, le_max_right _ _⟩, ⟨hτ, hτε⟩⟩, rfl⟩
    have target := conn.isPreconnected.subset_connectedComponentIn bridgeIn free
    rw [← connectedComponentIn_eq bridge] at target
    exact ⟨ε, hε, fun t ht =>
      target ⟨(s, t), ⟨⟨min_le_left _ _, le_max_left _ _⟩, ht⟩, rfl⟩⟩
  refine ⟨anchor, freeMid anchorIn, ?_, offsets⟩
  change segment ℝ a b ⊆ closure C
  refine segment_subset_closure_openSegment.trans (closure_minimal ?_ isClosed_closure)
  rintro q hq
  obtain ⟨s, hs, rfl⟩ := (openSegment_eq_image_lineMap ℝ _ _).subset hq
  obtain ⟨ε, hε, hs'⟩ := offsets s hs
  have cont : Continuous (fun t : ℝ => offset (s, t)) := by dsimp [offset]; fun_prop
  have zero : (0 : ℝ) ∈ closure (Ioo 0 ε) := by
    rw [closure_Ioo hε.ne]
    exact ⟨le_rfl, hε.le⟩
  simpa [offset] using map_mem_closure cont zero hs'

/-- The component certified by small positive offsets is unique:
two such components share an offset point at any fixed parameter. -/
theorem contact_edge_side_component_unique {drawing : Set E} {a b n x y : E}
    {s : ℝ} (hx : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ x)
    (hy : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ y) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ y := by
  obtain ⟨ε, hε, h₁⟩ := hx
  obtain ⟨δ, hδ, h₂⟩ := hy
  let t := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := by dsimp [t]; linarith [min_le_left ε δ]
  have htδ : t < δ := by dsimp [t]; linarith [min_le_right ε δ]
  exact (connectedComponentIn_eq (h₁ t ⟨ht, htε⟩)).trans
    (connectedComponentIn_eq (h₂ t ⟨ht, htδ⟩)).symm


end Erdos99Local


namespace Erdos99Local

open Set Filter
open scoped Topology

private theorem exp_signed_turn (α δ σ : ℝ) (sign : σ = 1 ∨ σ = -1) :
    Complex.exp ((↑(α + σ * δ) : ℂ) * Complex.I) =
      Complex.exp (α * Complex.I) *
        (↑(Real.cos δ) + ↑(σ * Real.sin δ) * Complex.I) := by
  have cosEq : Real.cos (σ * δ) = Real.cos δ := by
    rcases sign with rfl | rfl <;> simp
  have sinEq : Real.sin (σ * δ) = σ * Real.sin δ := by
    rcases sign with rfl | rfl <;> simp
  have turn : Complex.exp ((↑(σ * δ) : ℂ) * Complex.I) =
      (↑(Real.cos δ) : ℂ) + ↑(σ * Real.sin δ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cosEq, sinEq]
  rw [show ((α + σ * δ : ℝ) : ℂ) * Complex.I =
    (α : ℂ) * Complex.I + ((σ * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, turn]

/-- A polar sector overlaps an arbitrarily thin inward-facing strip
along either bounding ray, provided the radial intervals overlap
in their interiors. -/
theorem sector_meets_edge_strip (p : ℂ) {ρ ε l r lo hi α s σ : ℝ}
    (hε : 0 < ε) (hangle : lo < hi) (side : (α = lo ∧ σ = 1) ∨ (α = hi ∧ σ = -1))
    (hs : s ∈ Ioo 0 ρ) (hs' : s ∈ Ioo l r) :
    let sector := (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi)
    let strip := (fun z : ℝ × ℝ => p + z.1 • Complex.exp (α * Complex.I) +
      z.2 • ((σ : ℂ) * Complex.I * Complex.exp (α * Complex.I))) '' (Icc l r ×ˢ Ioo 0 ε)
    (sector ∩ strip).Nonempty := by
  let δmax := min Real.pi (hi - lo)
  have hmax : 0 < δmax := lt_min Real.pi_pos (sub_pos.mpr hangle)
  let A (δ : ℝ) := s * Real.cos δ
  let B (δ : ℝ) := s * Real.sin δ
  have ha : Continuous A := by dsimp [A]; fun_prop
  have hb : Continuous B := by dsimp [B]; fun_prop
  have hA : {δ | A δ ∈ Ioo l r} ∈ 𝓝 (0 : ℝ) :=
    ha.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (by simpa [A] using hs'.1) (by simpa [A] using hs'.2))
  have hB : {δ | B δ ∈ Iio ε} ∈ 𝓝 (0 : ℝ) :=
    hb.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [B] using hε))
  have hzero : (0 : ℝ) ∈ closure (Ioo 0 δmax) := by
    rw [closure_Ioo hmax.ne]
    exact ⟨le_rfl, hmax.le⟩
  obtain ⟨δ, ⟨hδA, hδB⟩, hδ⟩ :=
    mem_closure_iff_nhds.mp hzero _ (inter_mem hA hB)
  have lengths : A δ ∈ Icc l r ∧ B δ ∈ Ioo 0 ε :=
    ⟨⟨hδA.1.le, hδA.2.le⟩,
      ⟨mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hδ.1
        (hδ.2.trans_le (min_le_left _ _))), hδB⟩⟩
  have δgap : δ < hi - lo := hδ.2.trans_le (min_le_right _ _)
  have angle : α + σ * δ ∈ Ioo lo hi := by
    rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> linarith [hδ.1]
  refine ⟨p + s • Complex.exp ((↑(α + σ * δ) : ℂ) * Complex.I),
    ⟨(s, α + σ * δ), ⟨hs, angle⟩, rfl⟩, ⟨(A δ, B δ), lengths, ?_⟩⟩
  dsimp only
  rw [exp_signed_turn α δ σ (side.imp And.right And.right)]
  simp only [A, B, Complex.real_smul]
  push_cast
  ring

/-- A fixed interior point of a bounding ray has arbitrarily
small positive inward normal offsets lying in the sector. -/
theorem sector_meets_normal_offsets (p : ℂ) {ρ ε lo hi α s σ : ℝ}
    (hε : 0 < ε) (hangle : lo < hi)
    (side : (α = lo ∧ σ = 1) ∨ (α = hi ∧ σ = -1)) (hs : s ∈ Ioo 0 ρ) :
    ∃ t ∈ Ioo (0 : ℝ) ε,
      p + s • Complex.exp (α * Complex.I) +
        t • ((σ : ℂ) * Complex.I * Complex.exp (α * Complex.I)) ∈
        (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
          (Ioo 0 ρ ×ˢ Ioo lo hi) := by
  let R (δ : ℝ) := s / Real.cos δ
  let B (δ : ℝ) := R δ * Real.sin δ
  have hr : ContinuousAt R 0 := continuousAt_const.div Real.continuous_cos.continuousAt (by simp)
  have hb : ContinuousAt B 0 := hr.mul Real.continuous_sin.continuousAt
  have hR : {δ | R δ ∈ Ioo 0 ρ} ∈ 𝓝 (0 : ℝ) :=
    hr.preimage_mem_nhds (Ioo_mem_nhds (by simpa [R] using hs.1) (by simpa [R] using hs.2))
  have hB : {δ | B δ ∈ Iio ε} ∈ 𝓝 (0 : ℝ) :=
    hb.preimage_mem_nhds (Iio_mem_nhds (by simpa [B] using hε))
  let δmax := min (Real.pi / 2) (hi - lo)
  have hmax : 0 < δmax := lt_min (half_pos Real.pi_pos) (sub_pos.mpr hangle)
  have hzero : (0 : ℝ) ∈ closure (Ioo 0 δmax) := by
    rw [closure_Ioo hmax.ne]
    exact ⟨le_rfl, hmax.le⟩
  obtain ⟨δ, ⟨hδR, hδB⟩, hδ⟩ :=
    mem_closure_iff_nhds.mp hzero _ (inter_mem hR hB)
  have hδπ := hδ.2.trans_le (min_le_left (Real.pi / 2) (hi - lo))
  have hsin := Real.sin_pos_of_pos_of_lt_pi hδ.1 (by linarith [Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo
    (show δ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hδ.1, Real.pi_pos], hδπ⟩)
  have scale : R δ * Real.cos δ = s := div_mul_cancel₀ _ hcos.ne'
  have δgap := hδ.2.trans_le (min_le_right (Real.pi / 2) (hi - lo))
  have angle : α + σ * δ ∈ Ioo lo hi := by
    rcases side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> linarith [hδ.1]
  refine ⟨B δ, ⟨mul_pos hδR.1 hsin, hδB⟩, ⟨(R δ, α + σ * δ), ⟨hδR, angle⟩, ?_⟩⟩
  dsimp only
  rw [exp_signed_turn α δ σ (side.imp And.right And.right)]
  simp only [B, Complex.real_smul]
  push_cast
  rw [← scale]
  push_cast
  ring

/-- Two inward edge sides belong to the same component whenever
they border one connected sector of the complement. -/
theorem corner_side_components_eq {drawing : Set ℂ} {p x y : ℂ}
    {ρ lo hi s₁ s₂ : ℝ} (hangle : lo < hi) (hr₁ : s₁ ∈ Ioo 0 ρ) (hr₂ : s₂ ∈ Ioo 0 ρ)
    (safe : (fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi) ⊆ drawingᶜ)
    (h₁ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      p + s₁ • Complex.exp (lo * Complex.I) + t • (Complex.I * Complex.exp (lo * Complex.I))
        ∈ connectedComponentIn drawingᶜ x)
    (h₂ : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      p + s₂ • Complex.exp (hi * Complex.I) + t • (-(Complex.I * Complex.exp (hi * Complex.I)))
        ∈ connectedComponentIn drawingᶜ y) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ y := by
  obtain ⟨ε₁, hε₁, near₁⟩ := h₁
  obtain ⟨ε₂, hε₂, near₂⟩ := h₂
  obtain ⟨t₁, ht₁, sect₁⟩ :=
    sector_meets_normal_offsets p hε₁ hangle (Or.inl ⟨rfl, rfl⟩) hr₁
  obtain ⟨t₂, ht₂, sect₂⟩ :=
    sector_meets_normal_offsets p hε₂ hangle (Or.inr ⟨rfl, rfl⟩) hr₂
  simp only [Complex.ofReal_one, one_mul] at sect₁
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at sect₂
  have conn : IsConnected ((fun z : ℝ × ℝ => p + z.1 • Complex.exp (z.2 * Complex.I)) ''
      (Ioo 0 ρ ×ˢ Ioo lo hi)) :=
    ((isConnected_Ioo (hr₁.1.trans hr₁.2)).prod (isConnected_Ioo hangle)).image _
      (by fun_prop)
  have same := conn.isPreconnected.subset_connectedComponentIn sect₁ safe sect₂
  exact (connectedComponentIn_eq (near₁ t₁ ht₁)).trans
    ((connectedComponentIn_eq same).trans (connectedComponentIn_eq (near₂ t₂ ht₂)).symm)


end Erdos99Local


namespace Erdos99Local

open Set Complex Filter
open scoped Topology

/-- Looking from a point off the edge, the ratio of the two endpoint
vectors avoids the branch cut of the principal argument. -/
theorem edge_ratio_mem_slitPlane {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    (b - z) / (a - z) ∈ slitPlane := by
  have ha : a - z ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ left_mem_segment ℝ a b))
  rw [mem_slitPlane_iff_not_le_zero]
  intro bad
  let k := ((b - z) / (a - z)).re
  have hk : k ≤ 0 := bad.1
  have imag : ((b - z) / (a - z)).im = 0 := bad.2
  have eq : (b - z) / (a - z) = (k : ℂ) := by
    have h := re_add_im ((b - z) / (a - z))
    rw [imag, ofReal_zero, zero_mul, add_zero] at h
    exact h.symm
  have he := (div_eq_iff ha).mp eq
  have hp : 0 < 1 - k := by linarith
  let t := 1 / (1 - k)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg zero_le_one hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩
  apply hz
  rw [segment_eq_image_lineMap]
  refine ⟨t, ht, ?_⟩
  rw [AffineMap.lineMap_apply_module', Complex.real_smul]
  dsimp [t]
  push_cast
  have hc : (1 : ℂ) - k ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [hc]
  linear_combination he

/-- Total change of principal argument along the directed segments
of a finite permutation of vertices. For a polygon the permutation
is its cyclic successor. -/
noncomputable def polygonArgument {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (z : ℂ) : ℝ :=
  ∑ v, Complex.arg ((point (next v) - z) / (point v - z))

private theorem continuousAt_edgeArgumentSum {V : Type*}
    (point : V → ℂ) (next : Equiv.Perm V) (S : Finset V) {z : ℂ}
    (miss : ∀ v ∈ S, z ∉ segment ℝ (point v) (point (next v))) :
    ContinuousAt (fun w : ℂ => ∑ v ∈ S, Complex.arg ((point (next v) - w) / (point v - w))) z := by
  have each (v : V) (hv : v ∈ S) :
      ContinuousAt (fun w : ℂ => Complex.arg ((point (next v) - w) / (point v - w))) z := by
    have hn : point v - z ≠ 0 := sub_ne_zero.mpr (fun h =>
      miss v hv (h ▸ left_mem_segment ℝ (point v) (point (next v))))
    have num : ContinuousAt (fun w : ℂ => point (next v) - w) z := by fun_prop
    have den : ContinuousAt (fun w : ℂ => point v - w) z := by fun_prop
    have ratio : ContinuousAt (fun w : ℂ => (point (next v) - w) / (point v - w)) z :=
      num.div den hn
    exact (Complex.continuousAt_arg (edge_ratio_mem_slitPlane (miss v hv))).comp
      (f := fun w : ℂ => (point (next v) - w) / (point v - w)) ratio
  clear miss
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const (x := z) (y := (0 : ℝ)))
  | insert v S hv ih =>
    simp only [Finset.sum_insert hv]
    exact (each v (Finset.mem_insert_self _ _)).add
      (ih fun w hw => each w (Finset.mem_insert_of_mem hw))

theorem continuousOn_polygonArgument {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) :
    ContinuousOn (polygonArgument point next) (⋃ v, segment ℝ (point v) (point (next v)))ᶜ := by
  intro z hz
  exact (continuousAt_edgeArgumentSum point next Finset.univ
    (fun v _ h => hz (mem_iUnion.mpr ⟨v, h⟩))).continuousWithinAt

theorem polygonArgument_multiple_two_pi {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) {z : ℂ}
    (hz : ∀ v, point v ≠ z) :
    ∃ k : ℤ, k • (2 * Real.pi) = polygonArgument point next z := by
  apply Real.Angle.coe_eq_zero_iff.mp
  change Real.Angle.coeHom (∑ v, Complex.arg ((point (next v) - z) / (point v - z))) = 0
  rw [map_sum]
  calc
    _ = ∑ v, ((Complex.arg (point (next v) - z) : Real.Angle) -
        (Complex.arg (point v - z) : Real.Angle)) := by
      apply Finset.sum_congr rfl
      intro v _
      exact Complex.arg_div_coe_angle (sub_ne_zero.mpr (hz (next v))) (sub_ne_zero.mpr (hz v))
    _ = 0 := by
      have reorder := Equiv.sum_comp next (fun v : V => (Complex.arg (point v - z) : Real.Angle))
      rw [Finset.sum_sub_distrib, reorder, sub_self]

/-- The total argument is constant on every preconnected subset
of the complement of the polygon segments. -/
theorem polygonArgument_eq_on_component {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) {S : Set ℂ}
    (hconn : IsPreconnected S)
    (miss : S ⊆ (⋃ v, segment ℝ (point v) (point (next v)))ᶜ)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    polygonArgument point next x = polygonArgument point next y := by
  have multiples (z : ℂ) (hz : z ∈ S) :
      ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = polygonArgument point next z := by
    obtain ⟨k, hk⟩ := polygonArgument_multiple_two_pi point next (z := z) (fun v he =>
      miss hz (mem_iUnion.mpr ⟨v, he ▸ left_mem_segment ℝ (point v) (point (next v))⟩))
    exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
  have order (a b : ℂ) (ha : a ∈ S) (hb : b ∈ S) :
      ¬ polygonArgument point next a < polygonArgument point next b := by
    intro lt
    obtain ⟨k, hk⟩ := multiples a ha
    obtain ⟨j, hj⟩ := multiples b hb
    have period : 0 < 2 * Real.pi := Real.two_pi_pos
    have hkj : k < j := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hk ▸ hj ▸ lt) period.le)
    let middle : ℝ := ((k : ℝ) + 1 / 2) * (2 * Real.pi)
    have hmid : middle ∈ Icc (polygonArgument point next a) (polygonArgument point next b) := by
      rw [← hk, ← hj]
      have hnext : (k : ℝ) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) period.le,
        mul_le_mul_of_nonneg_right (by linarith) period.le⟩
    obtain ⟨w, hw, hwval⟩ := hconn.intermediate_value ha hb
      ((continuousOn_polygonArgument point next).mono miss) hmid
    obtain ⟨m, hm⟩ := multiples w hw
    have eq : (m : ℝ) = (k : ℝ) + 1 / 2 :=
      (mul_left_inj' period.ne').mp (hm.trans hwval)
    have a₁ : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
    have a₂ : m < k + 1 := by exact_mod_cast (show (m : ℝ) < (k : ℝ) + 1 by linarith)
    omega
  exact le_antisymm (le_of_not_gt (order y x hy hx)) (le_of_not_gt (order x y hx hy))

/-- The selected edge contributes opposite limiting arguments on
the two normal rays through an interior point. -/
theorem edge_argument_one_sided_limits {a b : ℂ} {s : ℝ} (hab : a ≠ b)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    let offset := fun t : ℝ => AffineMap.lineMap a b s + t • (Complex.I * (b - a))
    let argument := fun t => Complex.arg ((b - offset t) / (a - offset t))
    Tendsto argument (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) ∧
      Tendsto argument (𝓝[<] (0 : ℝ)) (𝓝 (-Real.pi)) := by
  let offset := fun t : ℝ => AffineMap.lineMap a b s + t • (Complex.I * (b - a))
  let ratio := fun t : ℝ => ((1 : ℂ) - s - t * Complex.I) / (-(s : ℂ) - t * Complex.I)
  have reduced (t : ℝ) : (b - offset t) / (a - offset t) = ratio t := by
    have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    dsimp [offset, ratio]
    rw [AffineMap.lineMap_apply_module']
    simp only [Complex.real_smul]
    rw [show b - ((s : ℂ) * (b - a) + a + t * (Complex.I * (b - a))) =
      (1 - (s : ℂ) - t * Complex.I) * (b - a) by ring,
      show a - ((s : ℂ) * (b - a) + a + t * (Complex.I * (b - a))) =
      (-(s : ℂ) - t * Complex.I) * (b - a) by ring, mul_div_mul_right _ _ hu]
  have atZero : ratio 0 = (↑((1 - s) / -s) : ℂ) := by
    simp [ratio]
  have hre : (ratio 0).re < 0 := by
    rw [atZero, Complex.ofReal_re]
    exact div_neg_of_pos_of_neg (sub_pos.mpr hs.2) (neg_lt_zero.mpr hs.1)
  have him : (ratio 0).im = 0 := by rw [atZero, Complex.ofReal_im]
  have denominator (t : ℝ) : (-(s : ℂ) - t * Complex.I) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
    exact hs.1.ne' h
  have continuousRatio : ContinuousAt ratio 0 := by
    dsimp [ratio]
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact denominator 0
  have imag (t : ℝ) : (ratio t).im = t / Complex.normSq (-(s : ℂ) - t * Complex.I) := by
    dsimp [ratio]
    rw [Complex.div_im]
    simp only [Complex.sub_im, Complex.sub_re, Complex.one_im, Complex.one_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.neg_im, Complex.neg_re, mul_zero,
      mul_one, sub_zero, add_zero, neg_zero]
    rw [← sub_div]
    congr 1
    ring
  have posMap : Tendsto ratio (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 ≤ z.im}] (ratio 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ratio
      (continuousRatio.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    rw [imag]
    exact div_nonneg ht.le (Complex.normSq_nonneg _)
  have negMap : Tendsto ratio (𝓝[<] (0 : ℝ)) (𝓝[{z : ℂ | z.im < 0}] (ratio 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ratio
      (continuousRatio.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with t ht
    rw [imag]
    exact div_neg_of_neg_of_pos ht (Complex.normSq_pos.mpr (denominator t))
  constructor
  · have h := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp posMap
    exact h.congr (fun t => congrArg Complex.arg (reduced t).symm)
  · have h := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp negMap
    exact h.congr (fun t => congrArg Complex.arg (reduced t).symm)

/-- Crossing the interior of a single polygon edge gives one-sided
limits of the total argument differing by exactly one full turn. -/
theorem polygonArgument_edge_jump {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ}
    (hEdge : point v ≠ point (next v)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w))) :
    let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
    ∃ c : ℝ,
      Tendsto (polygonArgument point next ∘ offset) (𝓝[>] (0 : ℝ)) (𝓝 (c + Real.pi)) ∧
      Tendsto (polygonArgument point next ∘ offset) (𝓝[<] (0 : ℝ)) (𝓝 (c - Real.pi)) := by
  classical
  let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
  let rest := fun z : ℂ => ∑ w ∈ Finset.univ.erase v,
    Complex.arg ((point (next w) - z) / (point w - z))
  have restCont : ContinuousAt rest (offset 0) := by
    apply continuousAt_edgeArgumentSum
    intro w hw
    simpa [offset] using miss w (Finset.ne_of_mem_erase hw)
  have offsetCont : Continuous offset := by dsimp [offset]; fun_prop
  have termSplit (t : ℝ) : polygonArgument point next (offset t) =
      rest (offset t) + Complex.arg ((point (next v) - offset t) / (point v - offset t)) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ v)).symm
  obtain ⟨pos, neg⟩ := edge_argument_one_sided_limits hEdge hs
  have tail : Tendsto (rest ∘ offset) (𝓝 (0 : ℝ)) (𝓝 (rest (offset 0))) :=
    restCont.tendsto.comp (offsetCont.tendsto 0)
  refine ⟨rest (offset 0), ?_, ?_⟩
  · exact ((tail.mono_left nhdsWithin_le_nhds).add pos).congr (fun t => (termSplit t).symm)
  · rw [sub_eq_add_neg]
    exact ((tail.mono_left nhdsWithin_le_nhds).add neg).congr (fun t => (termSplit t).symm)

/-- The two small normal rays at an interior point of a simple
polygon edge cannot belong to a single complement component. -/
theorem polygon_edge_sides_separated {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ}
    (hEdge : point v ≠ point (next v)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w)))
    {S : Set ℂ} (hconn : IsPreconnected S)
    (outside : S ⊆ (⋃ w, segment ℝ (point w) (point (next w)))ᶜ)
    {ε : ℝ} (hε : 0 < ε) :
    let offset := fun t : ℝ => AffineMap.lineMap (point v) (point (next v)) s +
      t • (Complex.I * (point (next v) - point v))
    ¬ ((∀ t ∈ Ioo 0 ε, offset t ∈ S) ∧ (∀ t ∈ Ioo (-ε) 0, offset t ∈ S)) := by
  intro offset h
  obtain ⟨c, pos, neg⟩ := polygonArgument_edge_jump point next v hEdge hs miss
  let value := polygonArgument point next (offset (ε / 2))
  have start : offset (ε / 2) ∈ S := h.1 _ ⟨by linarith, by linarith⟩
  have same (t : ℝ) (ht : offset t ∈ S) :
      value = (polygonArgument point next ∘ offset) t :=
    polygonArgument_eq_on_component point next hconn outside start ht
  have upper : Tendsto (polygonArgument point next ∘ offset) (𝓝[>] 0) (𝓝 value) := by
    refine tendsto_const_nhds.congr' ?_
    exact mem_of_superset (Ioo_mem_nhdsGT hε) (fun t ht => same t (h.1 t ht))
  have lower : Tendsto (polygonArgument point next ∘ offset) (𝓝[<] 0) (𝓝 value) := by
    refine tendsto_const_nhds.congr' ?_
    exact mem_of_superset (Ioo_mem_nhdsLT (neg_lt_zero.mpr hε)) (fun t ht => same t (h.2 t ht))
  have hpos := tendsto_nhds_unique pos upper
  have hneg := tendsto_nhds_unique neg lower
  linarith [Real.pi_pos]


end Erdos99Local


namespace Erdos99Local

open Set
open scoped InnerProductSpace

/-- The nonempty components of a set, represented by the sets themselves. -/
def componentFamily {X : Type*} [TopologicalSpace X] (U : Set X) : Set (Set X) :=
  range (fun x : U => connectedComponentIn U (x : X))

/-- If every old component still has a point after deletion, there
is a surjection from the new component family to the old one.
A split makes its cardinality strictly increase. -/
theorem component_count_increases {X : Type*} [TopologicalSpace X] {old new : Set X}
    (subsetOld : new ⊆ old) [Finite (componentFamily new)] [Finite (componentFamily old)]
    (survives : ∀ x ∈ old, ∃ y ∈ new, y ∈ connectedComponentIn old x)
    {x y : X} (hx : x ∈ new) (hy : y ∈ new)
    (same : connectedComponentIn old x = connectedComponentIn old y)
    (split : connectedComponentIn new x ≠ connectedComponentIn new y) :
    Nat.card (componentFamily old) < Nat.card (componentFamily new) := by
  classical
  let _ := Fintype.ofFinite (componentFamily old)
  let _ := Fintype.ofFinite (componentFamily new)
  let representative (c : componentFamily new) : new := Classical.choose c.property
  have represents (c : componentFamily new) :
      connectedComponentIn new (representative c : X) = c.val :=
    Classical.choose_spec c.property
  let project : componentFamily new → componentFamily old := fun c =>
    ⟨connectedComponentIn old (representative c : X),
      ⟨⟨representative c, subsetOld (representative c).property⟩, rfl⟩⟩
  let pack (z : X) (hz : z ∈ new) : componentFamily new :=
    ⟨connectedComponentIn new z, ⟨⟨z, hz⟩, rfl⟩⟩
  have projects (z : X) (hz : z ∈ new) :
      (project (pack z hz)).val = connectedComponentIn old z := by
    have sameNew : (representative (pack z hz) : X) ∈ connectedComponentIn new z := by
      change (representative (pack z hz) : X) ∈ (pack z hz).val
      rw [← represents (pack z hz)]
      exact mem_connectedComponentIn (representative (pack z hz)).property
    exact (connectedComponentIn_eq (connectedComponentIn_mono z subsetOld sameNew)).symm
  have onto : Function.Surjective project := by
    intro c
    obtain ⟨w, hw⟩ := c.property
    obtain ⟨z, hz, hzC⟩ := survives w w.property
    exact ⟨pack z hz, Subtype.ext ((projects z hz).trans ((connectedComponentIn_eq hzC).symm.trans hw))⟩
  have multiple : ¬ Function.Injective project := by
    intro oneToOne
    have h : project (pack x hx) = project (pack y hy) :=
      Subtype.ext ((projects x hx).trans (same.trans (projects y hy).symm))
    exact split (congrArg Subtype.val (oneToOne h))
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective project onto multiple

/-- Deleting a set with dense complement preserves a representative
of every component of an open set. -/
theorem open_components_survive_deletion {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {old removed : Set X} (hopen : IsOpen old)
    (dense : Dense removedᶜ) {x : X} (hx : x ∈ old) :
    ∃ y ∈ old ∩ removedᶜ, y ∈ connectedComponentIn old x := by
  obtain ⟨y, hyC, hy⟩ := dense.inter_open_nonempty (connectedComponentIn old x)
    hopen.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
  exact ⟨y, ⟨connectedComponentIn_subset _ _ hyC, hy⟩, hyC⟩

/-- A nontrivial complex segment has dense complement. A normal ray
approaches any point of the segment through points off its line. -/
theorem dense_compl_complex_segment {a b : ℂ} (hab : a ≠ b) :
    Dense (segment ℝ a b)ᶜ := by
  intro z
  by_cases hz : z ∈ segment ℝ a b
  · let n := Complex.I * (b - a)
    have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hab.symm)
    have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
    have onLine (q : ℂ) (hq : q ∈ segment ℝ a b) : ⟪q - a, n⟫_ℝ = 0 := by
      obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hq
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
        real_inner_smul_left, ortho, mul_zero]
    let ray := fun t : ℝ => z + t • n
    have hc : Continuous ray := by dsimp [ray]; fun_prop
    have avoids : MapsTo ray (Ioi 0) (segment ℝ a b)ᶜ := by
      intro t ht hseg
      have zero := onLine _ hseg
      change ⟪z + t • n - a, n⟫_ℝ = 0 at zero
      rw [show z + t • n - a = (z - a) + t • n by abel,
        inner_add_left, onLine z hz, real_inner_smul_left, real_inner_self_eq_norm_sq,
        zero_add] at zero
      exact (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hn))).ne' zero
    have zeroIn : (0 : ℝ) ∈ closure (Ioi 0) := by simp
    simpa [ray] using map_mem_closure hc zeroIn avoids
  · exact subset_closure hz

/-- Inserting a segment strictly increases the component count once
two surviving points of the same old component are separated. -/
theorem component_count_increases_after_segment {old : Set ℂ} {a b x y : ℂ}
    (hopen : IsOpen old) (hab : a ≠ b)
    [Finite (componentFamily old)] [Finite (componentFamily (old ∩ (segment ℝ a b)ᶜ))]
    (hx : x ∈ old ∩ (segment ℝ a b)ᶜ) (hy : y ∈ old ∩ (segment ℝ a b)ᶜ)
    (same : connectedComponentIn old x = connectedComponentIn old y)
    (split : connectedComponentIn (old ∩ (segment ℝ a b)ᶜ) x ≠
      connectedComponentIn (old ∩ (segment ℝ a b)ᶜ) y) :
    Nat.card (componentFamily old) < Nat.card (componentFamily (old ∩ (segment ℝ a b)ᶜ)) :=
  component_count_increases inter_subset_left
    (fun _ hx' => open_components_survive_deletion hopen (dense_compl_complex_segment hab) hx')
    hx hy same split

/-- An edge insertion raises the number of complement components
when the new edge completes a polygon cycle and an interior point
of that edge was previously free. -/
theorem polygon_edge_insertion_increases_components {V : Type*} [Fintype V]
    (point : V → ℂ) (next : Equiv.Perm V) (v : V) {s : ℝ} {old : Set ℂ}
    (hopen : IsOpen old) (hs : s ∈ Ioo (0 : ℝ) 1) (hab : point v ≠ point (next v))
    (hfree : AffineMap.lineMap (point v) (point (next v)) s ∈ old)
    (miss : ∀ w ≠ v, AffineMap.lineMap (point v) (point (next v)) s ∉
      segment ℝ (point w) (point (next w)))
    (polygonRemoved : old ∩ (segment ℝ (point v) (point (next v)))ᶜ ⊆
      (⋃ w, segment ℝ (point w) (point (next w)))ᶜ)
    [Finite (componentFamily old)]
    [Finite (componentFamily (old ∩ (segment ℝ (point v) (point (next v)))ᶜ))] :
    Nat.card (componentFamily old) <
      Nat.card (componentFamily (old ∩ (segment ℝ (point v) (point (next v)))ᶜ)) := by
  let a := point v
  let b := point (next v)
  let new := old ∩ (segment ℝ a b)ᶜ
  let q := AffineMap.lineMap a b s
  let n := Complex.I * (b - a)
  let offset := fun t : ℝ => q + t • n
  have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hab.symm)
  have hc : Continuous offset := by dsimp [offset]; fun_prop
  have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
  have onLine (p : ℂ) (hp : p ∈ segment ℝ a b) : ⟪p - a, n⟫_ℝ = 0 := by
    obtain ⟨t, _, rfl⟩ := (segment_eq_image_lineMap ℝ _ _).subset hp
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right,
      real_inner_smul_left, ortho, mul_zero]
  have lineQ : ⟪q - a, n⟫_ℝ = 0 := onLine q
    (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)
  have avoids {t : ℝ} (ht : t ≠ 0) : offset t ∉ segment ℝ a b := by
    intro h
    have eq := onLine _ h
    change ⟪q + t • n - a, n⟫_ℝ = 0 at eq
    rw [show q + t • n - a = q - a + t • n by abel,
      inner_add_left, lineQ, real_inner_smul_left, real_inner_self_eq_norm_sq,
      zero_add] at eq
    exact (mul_ne_zero ht (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))) eq
  have openParam := hopen.preimage hc
  have zeroIn : (0 : ℝ) ∈ offset ⁻¹' old := by simpa [offset, q] using hfree
  obtain ⟨ε, hε, param⟩ := Metric.isOpen_iff.mp openParam 0 zeroIn
  have localOld (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : offset t ∈ old := by
    apply param
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ht
  let x := offset (ε / 2)
  let y := offset (-(ε / 2))
  have tx : ε / 2 ∈ Ioo (0 : ℝ) ε := ⟨by linarith, by linarith⟩
  have ty : -(ε / 2) ∈ Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
  have hpos : MapsTo offset (Ioo 0 ε) new :=
    fun t ht => ⟨localOld t ⟨by linarith [ht.1], ht.2⟩, avoids ht.1.ne'⟩
  have hneg : MapsTo offset (Ioo (-ε) 0) new :=
    fun t ht => ⟨localOld t ⟨ht.1, by linarith [ht.2]⟩, avoids ht.2.ne⟩
  have linked : offset '' Ioo (-ε) ε ⊆ connectedComponentIn old x :=
    (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨by linarith, tx.2⟩) (image_subset_iff.mpr localOld)
  have same := connectedComponentIn_eq
    (linked (mem_image_of_mem offset ⟨ty.1, by linarith [ty.2]⟩))
  apply component_count_increases_after_segment hopen hab (hpos tx) (hneg ty) same
  intro eq
  have pos := (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem offset tx) hpos.image_subset
  have neg := (isPreconnected_Ioo.image offset hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem offset ty) hneg.image_subset
  rw [← eq] at neg
  exact polygon_edge_sides_separated point next v hab hs miss
    isPreconnected_connectedComponentIn ((connectedComponentIn_subset _ _).trans polygonRemoved)
    hε ⟨fun _ ht => pos (mem_image_of_mem _ ht), fun _ ht => neg (mem_image_of_mem _ ht)⟩


end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set
open scoped InnerProductSpace ComplexConjugate Topology

/-- Along a directed edge, use the normal pointing to its right.
When turning counterclockwise from the incoming dart's reverse to
the outgoing dart, this rule keeps the same complement component. -/
theorem contact_corner_preserves_component {a p b x y : ℂ}
    (edges : Finset (ℂ × ℂ))
    (unitLength : ∀ e ∈ edges, dist e.1 e.2 = 1)
    (separated : ∀ e ∈ edges, p ≠ e.1 → 1 ≤ dist p e.1)
    {lo hi : ℝ} (hangle : lo < hi)
    (lower : Complex.exp (lo * Complex.I) = a - p)
    (upper : Complex.exp (hi * Complex.I) = b - p)
    (gap : ∀ θ ∈ Ioo lo hi, ∀ e ∈ edges,
      (e.1 = p → Complex.exp (θ * Complex.I) ≠ e.2 - p) ∧
      (e.2 = p → Complex.exp (θ * Complex.I) ≠ e.1 - p))
    (hx : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a p s + t • (-(Complex.I * (p - a))) ∈
        connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ x)
    (hy : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap p b s + t • (-(Complex.I * (b - p))) ∈
        connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ y) :
    connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ x =
      connectedComponentIn (⋃ e ∈ edges, segment ℝ e.1 e.2)ᶜ y := by
  obtain ⟨ρ, hρ, _, safe, _⟩ := contact_vertex_sector edges unitLength separated hangle gap
  let s := min ρ 1 / 2
  have hs : 0 < s := half_pos (lt_min hρ zero_lt_one)
  have hsρ : s < ρ := by dsimp [s]; linarith [min_le_left ρ 1]
  have hs₁ : s < 1 := by dsimp [s]; linarith [min_le_right ρ 1]
  obtain ⟨εx, hεx, nearX⟩ := hx (1 - s) ⟨by linarith, by linarith⟩
  obtain ⟨εy, hεy, nearY⟩ := hy s ⟨hs, hs₁⟩
  apply corner_side_components_eq hangle ⟨hs, hsρ⟩ ⟨hs, hsρ⟩ safe
  · refine ⟨εx, hεx, fun t ht => ?_⟩
    rw [lower]
    have h := nearX t ht
    rw [AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_module'] at h
    rw [show -(Complex.I * (p - a)) = Complex.I * (a - p) by ring,
      add_comm (s • (a - p)) p] at h
    exact h
  · refine ⟨εy, hεy, fun t ht => ?_⟩
    rw [upper]
    have h := nearY t ht
    rw [AffineMap.lineMap_apply_module', add_comm (s • (b - p)) p] at h
    exact h

/-- The drawing can keep both orientations of each contact edge.
Their closed segments coincide, so the union is unaffected. -/
noncomputable def contactEdgePairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (point : V → ℂ) : Finset (ℂ × ℂ) :=
  Finset.univ.image (fun d : G.Dart => (point d.fst, point d.snd))

/-- The angular order produces a face successor that preserves the
right-side complement component. Each dart's anchor is specified
by sufficiently small right-normal offsets at every interior point. -/
theorem contact_face_successor_preserves_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (anchor : G.Dart → ℂ)
    (rightSide : ∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ
              (anchor d)) :
    ∃ rotation : ∀ v, Equiv.Perm (G.neighborSet v),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      ∀ d f : G.Dart, (faceSuccessor rotation).SameCycle d f →
        connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ (anchor d) =
          connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ
            (anchor f) := by
  obtain ⟨rotation, orbit, ordered⟩ := contact_graph_angular_rotations G point injective unit
  let component (d : G.Dart) :=
    connectedComponentIn (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ (anchor d)
  have step (d : G.Dart) : component d = component (faceSuccessor rotation d) := by
    let next := faceSuccessor rotation d
    let incoming : G.neighborSet d.snd := ⟨d.fst, d.adj.symm⟩
    obtain ⟨lo, hi, hangle, lower, upper, gap⟩ := ordered d.snd incoming
    have membership {e : ℂ × ℂ} (he : e ∈ contactEdgePairs G point) :
        ∃ f : G.Dart, (point f.fst, point f.snd) = e := by
      obtain ⟨f, _, hf⟩ := Finset.mem_image.mp he
      exact ⟨f, hf⟩
    have hgap (θ : ℝ) (hθ : θ ∈ Ioo lo hi) (e : ℂ × ℂ) (he : e ∈ contactEdgePairs G point) :
        (e.1 = point d.snd → Complex.exp (θ * Complex.I) ≠ e.2 - point d.snd) ∧
        (e.2 = point d.snd → Complex.exp (θ * Complex.I) ≠ e.1 - point d.snd) := by
      obtain ⟨f, rfl⟩ := membership he
      constructor
      · intro h
        have heq := injective h
        exact gap θ hθ ⟨f.snd, heq ▸ f.adj⟩
      · intro h
        have heq := injective h
        exact gap θ hθ ⟨f.fst, heq ▸ f.adj.symm⟩
    refine contact_corner_preserves_component (contactEdgePairs G point) ?_ ?_ hangle lower upper
      hgap (rightSide d) ?_
    · intro e he
      obtain ⟨f, rfl⟩ := membership he
      exact unit f.adj
    · intro e he h
      obtain ⟨f, rfl⟩ := membership he
      exact separated (fun heq => h (congrArg point heq))
    · have hs := rightSide next
      unfold next at hs
      rw [faceSuccessor_fst] at hs
      exact hs
  refine ⟨rotation, orbit, fun d f hf => ?_⟩
  obtain ⟨n, hn⟩ := hf.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  rw [← hn]
  clear hn hf f
  change component d = component ((faceSuccessor rotation)^[n] d)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (step _)

private theorem contact_edge_rest {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (d : G.Dart) :
    let a := point d.fst
    let b := point d.snd
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ rest : Finset (ℂ × ℂ), segment ℝ a b ∪ (⋃ e ∈ rest, segment ℝ e.1 e.2) = drawing ∧
      (∀ e ∈ rest, dist e.1 e.2 = 1) ∧
      (∀ e ∈ rest, ¬ ((a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1))) ∧
      (∀ e ∈ rest, ∀ x ∈ ({a,b} : Set ℂ), ∀ y ∈ ({e.1,e.2} : Set ℂ),
        x ≠ y → 1 ≤ dist x y) := by
  classical
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have membership {e : ℂ × ℂ} (he : e ∈ contactEdgePairs G point) :
      ∃ f : G.Dart, (point f.fst, point f.snd) = e := by
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp he
    exact ⟨f, hf⟩
  let a := point d.fst
  let b := point d.snd
  let same (e : ℂ × ℂ) := (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)
  let rest := (contactEdgePairs G point).filter (fun e => ¬ same e)
  have edge : (a, b) ∈ contactEdgePairs G point := Finset.mem_image.mpr ⟨d, by simp, rfl⟩
  have union : segment ℝ a b ∪ (⋃ e ∈ rest, segment ℝ e.1 e.2) = drawing := by
    ext q
    constructor
    · rintro (hq | hq)
      · exact Set.mem_iUnion₂.mpr ⟨(a, b), edge, hq⟩
      · obtain ⟨e, he, h⟩ := Set.mem_iUnion₂.mp hq
        exact Set.mem_iUnion₂.mpr ⟨e, (Finset.mem_filter.mp he).1, h⟩
    · intro hq
      obtain ⟨e, he, h⟩ := Set.mem_iUnion₂.mp hq
      by_cases hs : same e
      · left
        rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rwa [h₁, h₂]
        · rwa [h₁, h₂, segment_symm]
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hs⟩, h⟩)
  have unitRest (e : ℂ × ℂ) (he : e ∈ rest) : dist e.1 e.2 = 1 := by
    obtain ⟨f, rfl⟩ := membership (Finset.mem_filter.mp he).1
    exact unit f.adj
  have other (e : ℂ × ℂ) (he : e ∈ rest) : ¬ same e := (Finset.mem_filter.mp he).2
  have sep (e : ℂ × ℂ) (he : e ∈ rest) (x : ℂ) (hx : x ∈ ({a,b} : Set ℂ))
      (y : ℂ) (hy : y ∈ ({e.1,e.2} : Set ℂ)) (hne : x ≠ y) : 1 ≤ dist x y := by
    obtain ⟨f, rfl⟩ := membership (Finset.mem_filter.mp he).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact separated (fun heq => hne (congrArg point heq))
  exact ⟨rest, union, unitRest, other, sep⟩

/-- The right-side anchors exist for every dart of a finite
unit-contact graph. Both orientations of the selected edge are
removed before applying the isolated-edge strip construction. -/
theorem contact_graph_right_side_anchors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ anchor : G.Dart → ℂ, ∀ d : G.Dart,
      anchor d ∈ drawingᶜ ∧
      segment ℝ (point d.fst) (point d.snd) ⊆ closure (connectedComponentIn drawingᶜ (anchor d)) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d) := by
  classical
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have one (d : G.Dart) :
      ∃ x ∈ drawingᶜ,
        segment ℝ (point d.fst) (point d.snd) ⊆ closure (connectedComponentIn drawingᶜ x) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap (point d.fst) (point d.snd) s +
            t • (-(Complex.I * (point d.snd - point d.fst))) ∈
              connectedComponentIn drawingᶜ x := by
    obtain ⟨rest, union, unitRest, other, sep⟩ := contact_edge_rest G point unit separated d
    let a := point d.fst
    let b := point d.snd
    have hab : dist a b = 1 := unit d.adj
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hab)
    have hn : -(Complex.I * (b - a)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hne)
    have ortho : ⟪b - a, -(Complex.I * (b - a))⟫_ℝ = 0 := by
      rw [inner_neg_right]
      exact neg_eq_zero.mpr (real_inner_I_smul_self ℂ (b - a))
    have result := contact_edge_side_component rest hab hn ortho unitRest other sep
    rw [union] at result
    exact result
  choose anchor property using one
  exact ⟨anchor, property⟩

/-- Each face walk of a finite unit-contact drawing has a verified
right-side complement component. The component closure contains
every edge of the walk. -/
theorem contact_face_component_labels {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (anchor : G.Dart → ℂ),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, anchor d ∈ drawingᶜ) ∧
      ∀ d f, (faceSuccessor rotation).SameCycle d f →
        segment ℝ (point f.fst) (point f.snd) ⊆ closure (connectedComponentIn drawingᶜ (anchor d)) := by
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    injective unit separated anchor (fun d => (ha d).2.2)
  refine ⟨rotation, anchor, orbit, (fun d => (ha d).1), ?_⟩
  intro d f hf
  rw [same d f hf]
  exact (ha f).2.1

/-- A complement component of a closed planar drawing has an
accumulation point on the drawing outside any countable exception
set, provided the drawing contains a point outside that set. -/
theorem component_closure_meets_drawing_away {drawing exceptions : Set ℂ} {x : ℂ}
    (closed : IsClosed drawing) (countable : exceptions.Countable)
    (hx : x ∈ drawingᶜ) (hxe : x ∉ exceptions)
    (existsDrawing : (drawing \ exceptions).Nonempty) :
    (closure (connectedComponentIn drawingᶜ x) ∩ (drawing \ exceptions)).Nonempty := by
  let C := connectedComponentIn drawingᶜ x
  have xIn : x ∈ C := mem_connectedComponentIn hx
  have openC : IsOpen C := closed.isOpen_compl.connectedComponentIn
  have relative : closure C ∩ drawingᶜ ⊆ C := by
    rintro q ⟨hq, houtside⟩
    have neigh := connectedComponentIn_mem_nhds (closed.isOpen_compl.mem_nhds houtside)
    obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hq _ neigh
    have same := (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hz).symm
    change q ∈ connectedComponentIn drawingᶜ x
    rw [same]
    exact mem_connectedComponentIn houtside
  by_contra h
  have inside : closure C ∩ exceptionsᶜ ⊆ C := by
    rintro q ⟨hcl, hnot⟩
    apply relative
    refine ⟨hcl, fun hdraw => ?_⟩
    exact h ⟨q, hcl, hdraw, hnot⟩
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hconn := (countable.isPathConnected_compl_of_one_lt_rank rank).isConnected.isPreconnected
  have all := hconn.subset_of_closure_inter_subset openC ⟨x, hxe, xIn⟩ inside
  obtain ⟨q, hq, hqe⟩ := existsDrawing
  exact connectedComponentIn_subset _ _ (all hqe) hq

/-- Every complement component of a nonempty finite unit-contact
drawing touches the interior of a contact edge. -/
theorem contact_component_closure_meets_edge_interior {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v)
    (edge : G.Dart) {x : ℂ}
    (hx : x ∈ (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ) :
    ∃ d : G.Dart, (closure (connectedComponentIn
      (⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2)ᶜ x) ∩
        openSegment ℝ (point d.fst) (point d.snd)).Nonempty := by
  let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
  have closed : IsClosed drawing := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have verticesDrawn : range point ⊆ drawing := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨d, hd⟩ := incident v
    exact Set.mem_iUnion₂.mpr ⟨(point d.fst, point d.snd),
      Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩, hd ▸ left_mem_segment ℝ _ _⟩
  let a := point edge.fst
  let b := point edge.snd
  let mid := AffineMap.lineMap a b (1 / 2 : ℝ)
  have hab : dist a b = 1 := unit edge.adj
  have ab : a ≠ b := by intro h; simp [h] at hab
  have hm : mid ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact ⟨1 / 2, by norm_num, rfl⟩
  have notVertex : mid ∉ range point := by
    rintro ⟨v, hv⟩
    have sep (h : mid ≠ a) : 1 ≤ dist mid a := by
      rw [← hv]
      exact separated (fun he => h (hv ▸ congrArg point he))
    have ends := contact_segment_vertex hab sep hm
    simp [mid, ab] at ends
  have existsDrawing : (drawing \ range point).Nonempty :=
    ⟨mid, Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_image.mpr ⟨edge, Finset.mem_univ _, rfl⟩, hm⟩,
      notVertex⟩
  obtain ⟨q, hq, hqd, hvertex⟩ := component_closure_meets_drawing_away closed
    (Set.finite_range point).countable hx (fun hv => hx (verticesDrawn hv)) existsDrawing
  obtain ⟨e, he, hseg⟩ := Set.mem_iUnion₂.mp hqd
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  rw [← insert_endpoints_openSegment] at hseg
  simp only [Set.mem_insert_iff] at hseg
  rcases hseg with h | h | h
  · exact (hvertex ⟨d.fst, h.symm⟩).elim
  · exact (hvertex ⟨d.snd, h.symm⟩).elim
  · exact ⟨d, q, hq, h⟩

/-- The two normal strips and their common edge cover a neighborhood
of every interior parameter. A component accumulating at that
parameter must therefore be the component of one of the strips. -/
theorem accumulating_component_is_edge_side {drawing : Set ℂ} {a b x left right : ℂ}
    {l s r ε₁ ε₂ : ℝ} (hab : dist a b = 1) (hl : 0 ≤ l) (hr : r ≤ 1) (hs : s ∈ Ioo l r)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (edgeIn : segment ℝ a b ⊆ drawing)
    (hacc : AffineMap.lineMap a b s ∈ closure (connectedComponentIn drawingᶜ x))
    (strip₁ : (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 +
        z.2 • (Complex.I * (b - a))) '' (Icc l r ×ˢ Ioo 0 ε₁) ⊆
          connectedComponentIn drawingᶜ left)
    (strip₂ : (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 +
        z.2 • (-(Complex.I * (b - a)))) '' (Icc l r ×ˢ Ioo 0 ε₂) ⊆
          connectedComponentIn drawingᶜ right) :
    connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ left ∨
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ right := by
  let u := b - a
  let coords := fun z : ℂ => (z - a) * conj u
  have hc : Continuous coords := by dsimp [coords]; fun_prop
  have normU : ‖u‖ = 1 := by rw [show u = b - a from rfl, ← dist_eq_norm, _root_.dist_comm b a, hab]
  have mulU : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, normU]
    norm_num
  have decode (z : ℂ) : a + (coords z).re • u + (coords z).im • (Complex.I * u) = z := by
    simp only [Complex.real_smul]
    calc
      _ = a + ((↑(coords z).re : ℂ) + ↑(coords z).im * Complex.I) * u := by ring
      _ = a + coords z * u := by rw [Complex.re_add_im]
      _ = a + (z - a) * (u * conj u) := by dsimp [coords]; ring
      _ = z := by rw [mulU, mul_one]; abel
  have center : coords (AffineMap.lineMap a b s) = (s : ℂ) := by
    dsimp [coords]
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul]
    change (s : ℂ) * u * conj u = _
    rw [mul_assoc, mulU, mul_one]
  let neighborhood := {z : ℂ | (coords z).re ∈ Ioo l r ∧ (coords z).im ∈ Ioo (-ε₂) ε₁}
  have openN : IsOpen neighborhood :=
    (isOpen_Ioo.preimage (Complex.continuous_re.comp hc)).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp hc))
  have centerIn : AffineMap.lineMap a b s ∈ neighborhood := by
    change (coords _).re ∈ Ioo l r ∧ (coords _).im ∈ Ioo (-ε₂) ε₁
    rw [center, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hs, ⟨neg_lt_zero.mpr hε₂, hε₁⟩⟩
  obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hacc neighborhood (openN.mem_nhds centerIn)
  have he := decode z
  have bounds : (coords z).re ∈ Icc l r := ⟨hz.1.1.le, hz.1.2.le⟩
  rcases lt_trichotomy (coords z).im 0 with hneg | hzero | hpos
  · have hin : z ∈ connectedComponentIn drawingᶜ right := by
      apply strip₂
      refine ⟨((coords z).re, -(coords z).im), ⟨bounds, ⟨neg_pos.mpr hneg, ?_⟩⟩, ?_⟩
      · linarith [hz.2.1]
      · dsimp only
        rw [AffineMap.lineMap_apply_module', add_comm _ a, neg_smul, smul_neg, neg_neg]
        exact he
    exact Or.inr ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hin).symm)
  · have on : z ∈ segment ℝ a b := by
      rw [segment_eq_image_lineMap]
      refine ⟨(coords z).re, ⟨hl.trans bounds.1, bounds.2.trans hr⟩, ?_⟩
      rw [hzero, zero_smul, add_zero] at he
      rw [AffineMap.lineMap_apply_module', add_comm _ a]
      exact he
    exact (connectedComponentIn_subset _ _ hzC (edgeIn on)).elim
  · have hin : z ∈ connectedComponentIn drawingᶜ left := by
      apply strip₁
      refine ⟨((coords z).re, (coords z).im), ⟨bounds, ⟨hpos, hz.2.2⟩⟩, ?_⟩
      dsimp only
      rw [AffineMap.lineMap_apply_module', add_comm _ a]
      exact he
    exact Or.inl ((connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hin).symm)

/-- A component touching an edge interior takes one of that edge's two labels. -/
theorem contact_component_at_edge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (anchor : G.Dart → ℂ) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    (∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d)) →
    ∀ (x : ℂ) (d : G.Dart) (q : ℂ), q ∈ closure (connectedComponentIn drawingᶜ x) →
      q ∈ openSegment ℝ (point d.fst) (point d.snd) →
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d.symm) ∨
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d) := by
  intro drawing side x d q hq hqEdge
  let a := point d.fst
  let b := point d.snd
  obtain ⟨s, hs, rfl⟩ := (openSegment_eq_image_lineMap ℝ a b).subset hqEdge
  obtain ⟨rest, union, unitRest, other, sep⟩ := contact_edge_rest G point unit separated d
  let l := s / 2
  let r := (s + 1) / 2
  have hl : 0 < l := half_pos hs.1
  have hr : r < 1 := by dsimp [r]; linarith [hs.2]
  have hs' : s ∈ Ioo l r := ⟨by dsimp [l]; linarith [hs.1], by dsimp [r]; linarith [hs.2]⟩
  have hab : dist a b = 1 := unit d.adj
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hab)
  let n := Complex.I * (b - a)
  have hn : n ≠ 0 := mul_ne_zero Complex.I_ne_zero hne
  have ortho : ⟪b - a, n⟫_ℝ = 0 := real_inner_I_smul_self ℂ (b - a)
  have stripIn (normal y : ℂ) (hN : normal ≠ 0) (hO : ⟪b - a, normal⟫_ℝ = 0)
      (near : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap a b s + t • normal ∈ connectedComponentIn drawingᶜ y) :
      ∃ δ > 0, (fun z : ℝ × ℝ => AffineMap.lineMap a b z.1 + z.2 • normal) ''
        (Icc l r ×ˢ Ioo 0 δ) ⊆ connectedComponentIn drawingᶜ y := by
    obtain ⟨δ, hδ, conn, free⟩ :=
      contact_edge_side_strip rest hab hN hO unitRest other sep hl (hs'.1.trans hs'.2).le hr
    rw [union] at free
    obtain ⟨ε, hε, near⟩ := near
    let t := min δ ε / 2
    have ht : 0 < t := half_pos (lt_min hδ hε)
    have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ ε]
    have htε : t < ε := by dsimp [t]; linarith [min_le_right δ ε]
    have sample := near t ⟨ht, htε⟩
    refine ⟨δ, hδ, ?_⟩
    rw [connectedComponentIn_eq sample]
    exact conn.isPreconnected.subset_connectedComponentIn
      ⟨(s, t), ⟨⟨hs'.1.le, hs'.2.le⟩, ⟨ht, htδ⟩⟩, rfl⟩ free
  have back : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap a b s + t • n ∈ connectedComponentIn drawingᶜ (anchor d.symm) := by
    have hr := side d.symm (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    change ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
      AffineMap.lineMap b a (1 - s) + t • (-(Complex.I * (a - b))) ∈
        connectedComponentIn drawingᶜ (anchor d.symm) at hr
    rw [AffineMap.lineMap_apply_one_sub, show -(Complex.I * (a - b)) = n by dsimp [n]; ring] at hr
    exact hr
  obtain ⟨δ₁, hδ₁, strip₁⟩ := stripIn n (anchor d.symm) hn ortho back
  obtain ⟨δ₂, hδ₂, strip₂⟩ :=
    stripIn (-n) (anchor d) (neg_ne_zero.mpr hn)
      (by rw [inner_neg_right, ortho, neg_zero]) (side d s hs)
  have edgeIn : segment ℝ a b ⊆ drawing := by
    exact subset_union_left.trans union.subset
  rcases accumulating_component_is_edge_side hab hl.le hr.le hs' hδ₁ hδ₂ edgeIn hq
      strip₁ strip₂ with h | h
  · exact .inl h
  · exact .inr h

/-- Every complement component receives a dart's right-side label.
The two sides of the edge found in the boundary correspond to its
two orientations. -/
theorem contact_component_has_dart {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart)
    (anchor : G.Dart → ℂ) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    (∀ d : G.Dart, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Ioo 0 ε,
        AffineMap.lineMap (point d.fst) (point d.snd) s +
          t • (-(Complex.I * (point d.snd - point d.fst))) ∈
            connectedComponentIn drawingᶜ (anchor d)) →
    ∀ x ∈ drawingᶜ, ∃ d : G.Dart,
      connectedComponentIn drawingᶜ x = connectedComponentIn drawingᶜ (anchor d) := by
  intro drawing side x hx
  obtain ⟨d, q, hq, hqEdge⟩ :=
    contact_component_closure_meets_edge_interior G point unit separated incident edge hx
  rcases contact_component_at_edge G point unit separated anchor side x d q hq hqEdge with h | h
  · exact ⟨d.symm, h⟩
  · exact ⟨d, h⟩

/-- The face walks of a finite unit-contact drawing surject onto its
complement components. No injectivity of this assignment is assumed. -/
theorem contact_face_components_surjective {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ) (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart) :
    let drawing := ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (anchor : G.Dart → ℂ),
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, anchor d ∈ drawingᶜ) ∧
      (∀ d f, (faceSuccessor rotation).SameCycle d f →
        connectedComponentIn drawingᶜ (anchor d) = connectedComponentIn drawingᶜ (anchor f)) ∧
      (∀ x ∈ drawingᶜ, ∃ d, connectedComponentIn drawingᶜ x =
        connectedComponentIn drawingᶜ (anchor d)) := by
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    injective unit separated anchor (fun d => (ha d).2.2)
  exact ⟨rotation, anchor, orbit, (fun d => (ha d).1), same,
    contact_component_has_dart G point unit separated incident edge anchor (fun d => (ha d).2.2)⟩



end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set

/-- Index the simple path from the second endpoint back to the first.
Cyclic successor follows only old edges except at the wrap, which
is the proposed edge. -/
theorem reachable_closing_polygon {V : Type*} (G : SimpleGraph V)
    {a b : V} (reachable : G.Reachable b a) :
    ∃ (n : ℕ) (vertices : Fin (n + 1) → V), Function.Injective vertices ∧
      vertices (Fin.last n) = a ∧ vertices (finRotate (n + 1) (Fin.last n)) = b ∧
      ∀ i ≠ Fin.last n, G.Adj (vertices i) (vertices (finRotate (n + 1) i)) := by
  obtain ⟨p, path⟩ := reachable.exists_isPath
  let vertices (i : Fin (p.length + 1)) := p.getVert i.val
  refine ⟨p.length, vertices, ?_, ?_, ?_, ?_⟩
  · intro i j h
    let idx : Fin (p.length + 1) ≃ Fin p.support.length :=
      finCongr p.length_support.symm
    apply idx.injective
    apply List.nodup_iff_injective_getElem.mp path.support_nodup
    change p.support[(idx i).val] = p.support[(idx j).val]
    rw [Walk.support_getElem_eq_getVert, Walk.support_getElem_eq_getVert]
    exact h
  · exact p.getVert_of_length_le le_rfl
  · have zero : finRotate (p.length + 1) (Fin.last p.length) = 0 := by
      apply Fin.ext
      rw [coe_finRotate, if_pos rfl]
      rfl
    rw [zero]
    exact p.getVert_zero
  · intro i hi
    change G.Adj (p.getVert i.val) (p.getVert (finRotate (p.length + 1) i).val)
    rw [coe_finRotate_of_ne_last hi]
    exact p.adj_getVert_succ (Fin.val_lt_last hi)

/-- Strict growth of the complement-component count when adding a
segment to a geometric graph that already connects its endpoints.
The new segment has an interior point in the old complement, and
all old edge segments are excluded from that complement. -/
theorem reachable_edge_insertion_increases_components {V : Type*} (G : SimpleGraph V)
    (point : V → ℂ) {a b : V} {s : ℝ} {old : Set ℂ}
    (reachable : G.Reachable b a) (hopen : IsOpen old)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hab : point a ≠ point b)
    (hfree : AffineMap.lineMap (point a) (point b) s ∈ old)
    (edgeAbsent : ∀ ⦃u w⦄, G.Adj u w → segment ℝ (point u) (point w) ⊆ oldᶜ)
    [Finite (componentFamily old)]
    [Finite (componentFamily (old ∩ (segment ℝ (point a) (point b))ᶜ))] :
    Nat.card (componentFamily old) <
      Nat.card (componentFamily (old ∩ (segment ℝ (point a) (point b))ᶜ)) := by
  obtain ⟨n, vertices, _, first, last, adj⟩ := reachable_closing_polygon G reachable
  let i := Fin.last n
  let next := finRotate (n + 1)
  have oldSeg (j : Fin (n + 1)) (hj : j ≠ i) :
      segment ℝ (point (vertices j)) (point (vertices (next j))) ⊆ oldᶜ :=
    edgeAbsent (adj j hj)
  have hEdge : (point ∘ vertices) i ≠ (point ∘ vertices) (next i) := by
    change point (vertices (Fin.last n)) ≠ point (vertices (finRotate (n + 1) (Fin.last n)))
    rwa [first, last]
  have eqSeg : segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)) =
      segment ℝ (point a) (point b) := by
    change segment ℝ (point (vertices (Fin.last n))) (point (vertices (finRotate _ (Fin.last n)))) = _
    rw [first, last]
  have eqPoint : AffineMap.lineMap ((point ∘ vertices) i) ((point ∘ vertices) (next i)) s =
      AffineMap.lineMap (point a) (point b) s := by
    change AffineMap.lineMap (point (vertices (Fin.last n)))
      (point (vertices (finRotate _ (Fin.last n)))) s = _
    rw [first, last]
  have excluded : old ∩ (segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)))ᶜ ⊆
      (⋃ j, segment ℝ ((point ∘ vertices) j) ((point ∘ vertices) (next j)))ᶜ := by
    intro z hz hpoly
    obtain ⟨j, hj⟩ := mem_iUnion.mp hpoly
    by_cases h : j = i
    · exact hz.2 (h ▸ hj)
    · exact oldSeg j h hj hz.1
  let _ : Finite (componentFamily
      (old ∩ (segment ℝ ((point ∘ vertices) i) ((point ∘ vertices) (next i)))ᶜ)) := by
    rw [eqSeg]
    infer_instance
  have increase := polygon_edge_insertion_increases_components (point ∘ vertices) next i
    hopen hs hEdge (eqPoint.symm ▸ hfree)
    (fun j hj h => oldSeg j hj h (eqPoint.symm ▸ hfree)) excluded
  simpa only [eqSeg] using increase

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (point : V → ℂ)

def contactDrawing : Set ℂ :=
  ⋃ e ∈ contactEdgePairs G point, segment ℝ e.1 e.2

theorem finite_contact_components (injective : Function.Injective point)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ d : G.Dart, d.fst = v) (edge : G.Dart) :
    Finite (componentFamily (contactDrawing G point)ᶜ) := by
  obtain ⟨_, anchor, _, outside, _, covers⟩ :=
    contact_face_components_surjective G point injective unit separated incident edge
  let f : G.Dart → componentFamily (contactDrawing G point)ᶜ := fun d =>
    ⟨connectedComponentIn _ (anchor d), ⟨⟨anchor d, outside d⟩, rfl⟩⟩
  apply Finite.of_surjective f
  rintro ⟨_, ⟨x, rfl⟩⟩
  obtain ⟨d, hd⟩ := covers x x.property
  exact ⟨d, Subtype.ext hd.symm⟩

theorem mem_contactDrawing {z : ℂ} : z ∈ contactDrawing G point ↔
    ∃ u v, G.Adj u v ∧ z ∈ segment ℝ (point u) (point v) := by
  constructor
  · intro hz
    obtain ⟨e, he, h⟩ := mem_iUnion₂.mp hz
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨_, _, d.adj, h⟩
  · rintro ⟨u, v, huv, h⟩
    exact mem_iUnion₂.mpr ⟨(point u, point v),
      Finset.mem_image.mpr ⟨⟨(u,v), huv⟩, Finset.mem_univ _, rfl⟩, h⟩

/-- Adding a missing unit edge between connected vertices of a finite
contact drawing with no isolated vertices creates at least one region. -/
theorem contact_insertion_increases_components (H : SimpleGraph V) [DecidableRel H.Adj]
    {a b : V} (reachable : G.Reachable b a) (missing : ¬ G.Adj a b)
    (added : ∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (unit : ∀ ⦃v w⦄, H.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (incident : ∀ v, ∃ w, G.Adj v w) :
    Nat.card (componentFamily (contactDrawing G point)ᶜ) <
      Nat.card (componentFamily (contactDrawing H point)ᶜ) := by
  have sub : G ≤ H := fun u v h => (added u v).mpr (.inl h)
  have ab := (added a b).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have inj : Function.Injective point := by
    intro x y he
    by_contra h
    have bad := separated h
    norm_num [he] at bad
  have inc (K : SimpleGraph V) (hk : G ≤ K) (v : V) : ∃ d : K.Dart, d.fst = v := by
    obtain ⟨w, hw⟩ := incident v
    exact ⟨⟨(v,w), hk hw⟩, rfl⟩
  obtain ⟨d, _⟩ := inc G le_rfl a
  have oldUnit : ∀ ⦃u v⦄, G.Adj u v → dist (point u) (point v) = 1 :=
    fun _ _ h => unit (sub h)
  have finiteOld := finite_contact_components G point inj oldUnit separated (inc G le_rfl) d
  have eq : (contactDrawing H point)ᶜ =
      (contactDrawing G point)ᶜ ∩ (segment ℝ (point a) (point b))ᶜ := by
    rw [← compl_union]
    congr 1
    ext z
    simp only [mem_union, mem_contactDrawing, added]
    constructor
    · rintro ⟨u,v,h|⟨rfl,rfl⟩|⟨rfl,rfl⟩,hz⟩
      · exact .inl ⟨u,v,h,hz⟩
      · exact .inr hz
      · right; rwa [segment_symm]
    · rintro (⟨u,v,h,hz⟩|hz)
      · exact ⟨u,v,.inl h,hz⟩
      · exact ⟨a,b,.inr (.inl ⟨rfl,rfl⟩),hz⟩
  have finiteNew : Finite (componentFamily
      ((contactDrawing G point)ᶜ ∩ (segment ℝ (point a) (point b))ᶜ)) := by
    rw [← eq]
    exact finite_contact_components H point inj unit separated (inc H sub) ⟨(a,b),ab⟩
  have closed : IsClosed (contactDrawing G point) := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  rw [eq]
  apply reachable_edge_insertion_increases_components G point reachable closed.isOpen_compl
    (s := 1/2) (by constructor <;> norm_num) (inj.ne ab.ne)
  · intro hit
    obtain ⟨u,v,h,hz⟩ := (mem_contactDrawing G point).mp hit
    have meet := (contact_segments_meet_at_vertex (unit ab) (oldUnit h) (by
      intro x hx y hy ne
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact separated (fun e => ne (congrArg point e))) (by
      simp only [inj.eq_iff]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact missing h
      · exact missing h.symm) (by
      rw [segment_eq_image_lineMap]
      exact ⟨1/2, by constructor <;> norm_num, rfl⟩) hz).1
    norm_num [inj.ne ab.ne] at meet
  · intro u v h z hz
    exact fun outside => outside ((mem_contactDrawing G point).mpr ⟨u,v,h,hz⟩)


/-- Euler's lower bound for connected straight-line contact drawings.
A maximal connected subgraph satisfying the bound contains every edge,
since a missing edge increases both sides by at least the required amount. -/
theorem contact_component_lower_bound [Nontrivial V] (conn : G.Connected)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w)) :
    G.edgeFinset.card + 2 ≤ Fintype.card V +
      Nat.card (componentFamily (contactDrawing G point)ᶜ) := by
  classical
  let good : Set (SimpleGraph V) := {K | K ≤ G ∧ K.Connected ∧
    K.edgeFinset.card + 2 ≤ Fintype.card V +
      Nat.card (componentFamily (contactDrawing K point)ᶜ)}
  have seed : good.Nonempty := by
    obtain ⟨T, sub, tree⟩ := conn.exists_isTree_le
    refine ⟨T, sub, tree.connected, ?_⟩
    have inc (v : V) : ∃ d : T.Dart, d.fst = v := by
      obtain ⟨w, hw⟩ := tree.connected.preconnected.exists_adj_of_nontrivial v
      exact ⟨⟨(v,w), hw⟩, rfl⟩
    obtain ⟨v⟩ := conn.nonempty
    obtain ⟨d, _⟩ := inc v
    have inj : Function.Injective point := by
      intro x y he
      by_contra h
      have bad := separated h
      norm_num [he] at bad
    have tu : ∀ ⦃u w⦄, T.Adj u w → dist (point u) (point w) = 1 :=
      fun _ _ h => unit (sub h)
    have fin := finite_contact_components T point inj tu separated inc d
    obtain ⟨_, anchor, _, out, _, _⟩ :=
      contact_face_components_surjective T point inj tu separated inc d
    have inhabited : Nonempty (componentFamily (contactDrawing T point)ᶜ) :=
      ⟨⟨connectedComponentIn _ (anchor d), ⟨⟨anchor d, out d⟩, rfl⟩⟩⟩
    have pos := Nat.card_pos (α := componentFamily (contactDrawing T point)ᶜ)
    have count := tree.card_edgeFinset
    omega
  obtain ⟨K, ⟨sub, connected, bound⟩, maximal⟩ := good.toFinite.exists_maximal seed
  have eq : K = G := by
    refine le_antisymm sub ?_
    intro a b hab
    by_contra missing
    let H := K ⊔ edge a b
    have le : K ≤ H := le_sup_left
    have upper : H ≤ G := sup_le sub ((edge_le_iff G).mpr (.inr hab))
    have added (u v : V) : H.Adj u v ↔ K.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
      simp only [H, sup_adj, edge_adj]
      have ne := hab.ne
      grind
    have increase := contact_insertion_increases_components K point H
      (connected b a) missing added (fun _ _ h => unit (upper h)) separated
      connected.preconnected.exists_adj_of_nontrivial
    have more : H.edgeFinset.card = K.edgeFinset.card + 1 :=
      K.card_edgeFinset_sup_edge missing hab.ne
    have next : H ∈ good := by
      refine ⟨upper, connected.mono le, ?_⟩
      have step : H.edgeFinset.card + 2 ≤ Fintype.card V +
          Nat.card (componentFamily (contactDrawing H point)ᶜ) := by omega
      convert! step using 2 <;> congr 6
      exact Subsingleton.elim _ _
    exact missing (maximal next le ((added a b).mpr (.inr (.inl ⟨rfl,rfl⟩))))
  subst K
  convert! bound


end Erdos99Local


namespace Erdos99Local

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Vertex differences are orthogonal to functions constant on face walks. -/
theorem sum_vertex_face (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (p : V → ℝ) (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d) :
    ∑ d : G.Dart, (p d.fst - p d.snd) * q d = 0 := by
  simp only [sub_mul, sum_sub_distrib]
  have h := Equiv.sum_comp (faceSuccessor rotation) (fun d => p d.fst * q d)
  simp only [step, faceSuccessor_fst] at h
  exact sub_eq_zero.mpr h.symm

/-- A face difference orthogonal to its defining label vanishes. -/
theorem zero_face_difference (g q : G.Dart → ℝ)
    (rev : ∀ d, g d.symm = -g d)
    (h : ∀ d, g d = q d - q d.symm)
    (zero : ∑ d, g d * q d = 0) : ∀ d, g d = 0 := by
  have flip := Equiv.sum_comp (Dart.symm_involutive (G := G)).toPerm (fun d => g d * q d)
  have other : ∑ d, g d * q d.symm = 0 := by
    change ∑ d : G.Dart, g d.symm * q d.symm = ∑ d, g d * q d at flip
    simpa only [rev, neg_mul, sum_neg_distrib, zero, neg_eq_zero] using flip
  have sq : ∑ d, (g d)^2 = 0 := by
    calc
      _ = ∑ d, g d * (q d - q d.symm) := by
        apply sum_congr rfl
        intro d _
        rw [← h, pow_two]
      _ = 0 := by simp only [mul_sub, sum_sub_distrib, zero, other, sub_zero]
  intro d
  exact sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sq d (mem_univ _))

/-- A vertex difference that is also a face difference vanishes. -/
theorem zero_common_difference (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (p : V → ℝ) (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d)
    (h : ∀ d : G.Dart, p d.fst - p d.snd = q d - q d.symm) :
    ∀ d : G.Dart, p d.fst = p d.snd := by
  let g (d : G.Dart) := p d.fst - p d.snd
  have zero : ∑ d, g d * q d = 0 := sum_vertex_face rotation p q step
  exact fun d => sub_eq_zero.mp (zero_face_difference g q
    (fun _ => (neg_sub _ _).symm) h zero d)

omit [Fintype V] [DecidableRel G.Adj] in
/-- A label constant under face successor and reversal is constant on
all darts, by transitivity at vertices and connectivity. -/
theorem dart_label_constant (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (q : G.Dart → ℝ) (step : ∀ d, q (faceSuccessor rotation d) = q d)
    (rev : ∀ d, q d = q d.symm) (a b : G.Dart) : q a = q b := by
  have localEq (v : V) (x y : G.neighborSet v) :
      q (G.dartOfNeighborSet v x) = q (G.dartOfNeighborSet v y) := by
    obtain ⟨n, rfl⟩ := orbit v x y
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((rev _).trans (step _).symm)
  have same (d e : G.Dart) (h : d.fst = e.fst) : q d = q e := by
    rcases d with ⟨⟨u,v⟩,hu⟩
    rcases e with ⟨⟨w,z⟩,hw⟩
    change u = w at h
    subst w
    exact localEq u ⟨v,hu⟩ ⟨z,hw⟩
  have travel {u v : V} (walk : G.Walk u v) (d : G.Dart) (hd : d.fst = u)
      (hv : b.fst = v) : q d = q b := by
    induction walk generalizing d with
    | nil => exact same d b (hd.trans hv.symm)
    | @cons x y z h _ ih =>
      let e : G.Dart := ⟨(x,y),h⟩
      exact (same d e hd).trans ((rev e).trans (ih e.symm rfl hv))
  exact travel (conn a.fst b.fst).some a rfl rfl


/-- The vertex and face differences, together with a symmetric edge
value, embed into dart functions once two additive constants are fixed. -/
theorem rotation_euler_upper (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (base : G.Dart) :
    Fintype.card V + Fintype.card C ≤ G.edgeFinset.card + 2 ∧
    (G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C →
      ∀ w : G.Dart → ℝ, (∀ d, w d.symm = -w d) →
      ∃ (p : V → ℝ) (q : C → ℝ), q (region base) = 0 ∧
        ∀ d : G.Dart, p d.fst - p d.snd - w d = q (region d) - q (region d.symm)) := by
  classical
  let edge (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  let L : ((V → ℝ) × (C → ℝ) × (G.edgeSet → ℝ)) →ₗ[ℝ] ((G.Dart → ℝ) × ℝ × ℝ) :=
    { toFun := fun x => (fun d => x.1 d.fst - x.1 d.snd -
          (x.2.1 (region d) - x.2.1 (region d.symm)) + x.2.2 (edge d),
        x.1 base.fst, x.2.1 (region base))
      map_add' := by
        intro x y
        apply Prod.ext
        · funext d; simp; ring
        · rfl
      map_smul' := by
        intro r x
        apply Prod.ext
        · funext d; simp; ring
        · rfl }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨p,q,z⟩ h
    have eq (d : G.Dart) :
        p d.fst - p d.snd - (q (region d) - q (region d.symm)) + z (edge d) = 0 :=
      congrArg (fun x => x.1 d) h
    have zp : p base.fst = 0 := congrArg (fun x => x.2.1) h
    have zq : q (region base) = 0 := congrArg (fun x => x.2.2) h
    have ze (d : G.Dart) : z (edge d) = 0 := by
      have flip := eq d.symm
      rw [show edge d.symm = edge d from Subtype.ext d.edge_symm] at flip
      change p d.snd - p d.fst - (q (region d.symm) - q (region d)) + z (edge d) = 0 at flip
      linarith [eq d]
    have diff (d : G.Dart) : p d.fst - p d.snd = q (region d) - q (region d.symm) := by
      linarith [eq d, ze d]
    have qs (d : G.Dart) : q (region (faceSuccessor rotation d)) = q (region d) :=
      congrArg q (step d)
    have flat := zero_common_difference rotation p (q ∘ region) qs diff
    have walkEq {a b : V} (w : G.Walk a b) : p a = p b := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (flat ⟨(_, _), h⟩).trans ih
    have rev (d : G.Dart) : q (region d) = q (region d.symm) := by
      linarith [flat d, diff d]
    have ep : p = 0 := funext fun v => (walkEq (conn v base.fst).some).trans zp
    have eq' : q = 0 := by
      funext c
      obtain ⟨d, rfl⟩ := onto c
      exact (dart_label_constant conn rotation orbit (q ∘ region) qs rev d base).trans zq
    have ez : z = 0 := by
      funext e
      rcases e with ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | _ a b => exact ze ⟨(a,b),he⟩
    rw [ep, eq', ez]
    rfl
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    G.dart_card_eq_twice_card_edges, G.card_edgeSet] at dim
  refine ⟨by omega, ?_⟩
  intro lower w rev
  have sur : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
    simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      G.dart_card_eq_twice_card_edges, G.card_edgeSet]
    omega
  obtain ⟨⟨p,q,z⟩, h⟩ := sur (w,0,0)
  have eq (d : G.Dart) :
      p d.fst - p d.snd - (q (region d) - q (region d.symm)) + z (edge d) = w d :=
    congrArg (fun x => x.1 d) h
  refine ⟨p, q, congrArg (fun x => x.2.2) h, fun d => ?_⟩
  have flip := eq d.symm
  rw [show edge d.symm = edge d from Subtype.ext d.edge_symm, rev] at flip
  change p d.snd - p d.fst - (q (region d.symm) - q (region d)) + z (edge d) = -w d at flip
  linarith [eq d]


/-- If two walks carry one label, assigning a fresh label to just one
walk violates the upper bound. -/
theorem one_walk_per_region (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (same : ∀ d e, (faceSuccessor rotation).SameCycle d e → region d = region e)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (a b : G.Dart) (eq : region a = region b) : (faceSuccessor rotation).SameCycle a b := by
  classical
  by_contra diff
  let f := faceSuccessor rotation
  let split (d : G.Dart) : Option C := if f.SameCycle a d then none else some (region d)
  have covers : Function.Surjective split := by
    rintro (_ | c)
    · exact ⟨a, by simp [split, Equiv.Perm.SameCycle.rfl]⟩
    · obtain ⟨d, rfl⟩ := onto c
      by_cases h : f.SameCycle a d
      · exact ⟨b, by rw [← same a d h, eq]; simp [split, f, diff]⟩
      · exact ⟨d, by simp [split, h]⟩
  have stable (d : G.Dart) : split (faceSuccessor rotation d) = split d := by
    simp [split, f, Equiv.Perm.sameCycle_apply_right, step]
  have upper := (rotation_euler_upper conn rotation orbit split covers stable a).1
  rw [Fintype.card_option] at upper
  omega


/-- A signed dart weight that cancels on opposite sides of every
non-exterior quadrilateral integrates to a vertex potential. -/
theorem integrate_dart_weight (conn : G.Connected)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] (region : G.Dart → C) (onto : Function.Surjective region)
    (step : ∀ d, region (faceSuccessor rotation d) = region d)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (outer : C) (w : G.Dart → ℝ) (rev : ∀ d, w d.symm = -w d)
    (cancel : ∀ d, region d ≠ outer → w (faceSuccessor rotation (faceSuccessor rotation d)) = -w d) :
    ∃ p : V → ℝ, ∀ d : G.Dart, p d.fst - p d.snd = w d := by
  obtain ⟨base, rfl⟩ := onto outer
  obtain ⟨p,q,z,h⟩ := (rotation_euler_upper conn rotation orbit region onto step base).2 lower w rev
  let f := faceSuccessor rotation
  let Q := q ∘ region
  have stable (d : G.Dart) : Q (f d) = Q d := congrArg q (step d)
  have orth : ∑ d, w d * Q d = 0 := by
    have swap (d : G.Dart) : w (f (f d)) * Q (f (f d)) = -(w d * Q d) := by
      rw [stable, stable]
      by_cases he : region d = region base
      · simp [Q, he, z]
      · rw [show w (f (f d)) = -w d from cancel d he, neg_mul]
    have perm := Equiv.sum_comp (f.trans f) (fun d => w d * Q d)
    change ∑ d, w (f (f d)) * Q (f (f d)) = ∑ d, w d * Q d at perm
    simp only [swap, sum_neg_distrib] at perm
    linarith
  let g (d : G.Dart) := p d.fst - p d.snd - w d
  have flip (d : G.Dart) : g d.symm = -g d := by
    change p d.snd - p d.fst - w d.symm = -(p d.fst - p d.snd - w d)
    rw [rev]; ring
  have zero : ∑ d, g d * Q d = 0 := by
    simp only [g, sub_mul, sum_sub_distrib]
    have aux := sum_vertex_face rotation p Q stable
    simp only [sub_mul, sum_sub_distrib] at aux
    linarith
  exact ⟨p, fun d => sub_eq_zero.mp (zero_face_difference g Q flip h zero d)⟩

end Erdos99Local


namespace Erdos99Local

open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Every nonempty union of face walks uses at least four darts.
If it has exactly four, it is one simple quadrilateral. -/
theorem region_four_darts (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    (S : Finset G.Dart) (ne : S.Nonempty)
    (closed : ∀ d ∈ S, faceSuccessor rotation d ∈ S) :
    let f := faceSuccessor rotation
    4 ≤ S.card ∧ (S.card = 4 → ∀ d ∈ S, f (f (f (f d))) = d ∧
      Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst]) := by
  classical
  let f := faceSuccessor rotation
  have one (d : G.Dart) : f d ≠ d := faceSuccessor_ne rotation d
  have two (d : G.Dart) : f (f d) ≠ d := by
    intro eq
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d (f d) d (f d) rfl eq rfl eq
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)
  have three (d : G.Dart) : f (f (f d)) ≠ d :=
    fun h => free (triangle_of_faceSuccessor_three rotation d h)
  let firstFour (d : G.Dart) : Finset G.Dart := {f (f (f d)), f (f d), f d, d}
  have count (d : G.Dart) : (firstFour d).card = 4 := by
    simp [firstFour, one, two, three]
  have sub (d : G.Dart) (hd : d ∈ S) : firstFour d ⊆ S := by
    intro y hy
    simp only [firstFour, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact closed _ (closed _ (closed _ hd))
    · exact closed _ (closed _ hd)
    · exact closed _ hd
    · exact hd
  obtain ⟨x, hx⟩ := ne
  refine ⟨(count x).symm.trans_le (card_le_card (sub x hx)), ?_⟩
  intro h d hd
  have eq := eq_of_subset_of_card_le (sub d hd) (by rw [count, h])
  have last : f (f (f (f d))) ∈ firstFour d := by
    rw [eq]
    exact closed _ (closed _ (closed _ (closed _ hd)))
  simp [firstFour, one, two, three] at last
  exact ⟨last, faceSuccessor_four_distinct_vertices conn size rotation orbit
    d (f d) (f (f d)) (f (f (f d))) rfl rfl rfl last⟩


/-- Count by components directly. This only uses a lower bound on
the number of regions, and allows several walks per region. -/
theorem mixed_count_of_regions [DecidableEq V] [DecidableRel G.Adj]
    (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (orbit : ∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y)
    {C : Type*} [Fintype C] [DecidableEq C] (region : G.Dart → C)
    (onto : Function.Surjective region)
    (same : ∀ d, region (faceSuccessor rotation d) = region d)
    (lower : G.edgeFinset.card + 2 ≤ Fintype.card V + Fintype.card C)
    (outer : C) (covers : ∀ d : diameter.Dart, ∃ e, region e = outer ∧ e.fst = d.fst) :
    let exterior := univ.filter (fun e => region e = outer)
    let f := faceSuccessor rotation
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
    (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
      exterior.image (fun e => e.fst) = univ.image (fun d : diameter.Dart => d.fst) ∧
      Set.InjOn (fun e : G.Dart => e.fst) exterior ∧
      G.edgeFinset.card + 2 = Fintype.card V + Fintype.card C ∧
      ∀ d, region d ≠ outer →
        (univ.filter (fun e => region e = region d)).card = 4 ∧
        f (f (f (f d))) = d ∧
        Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst]) := by
  let darts (c : C) := univ.filter (fun e => region e = c)
  let length (c : C) := (darts c).card
  let inner := univ.erase outer
  have nonempty (c : C) : (darts c).Nonempty := by
    obtain ⟨d, rfl⟩ := onto c
    exact ⟨d, by simp [darts]⟩
  have closed (c : C) (d : G.Dart) (hd : d ∈ darts c) : faceSuccessor rotation d ∈ darts c := by
    simpa [darts, same] using hd
  have four (c : C) := region_four_darts conn size free rotation orbit (darts c)
    (nonempty c) (closed c)
  obtain ⟨ends, slots⟩ := exterior_slots_of_matching diameter matching (darts outer) (by
    intro d
    obtain ⟨e, he, eq⟩ := covers d
    exact ⟨e, by simp [darts, he], eq⟩)
  change 2 * diameter.edgeFinset.card ≤ length outer at ends
  have total : ∑ c, length c = 2 * G.edgeFinset.card := by
    unfold length darts
    rw [sum_card_fiberwise_eq_card_filter]
    simp [G.dart_card_eq_twice_card_edges]
  have split : (∑ c ∈ inner, length c) + length outer = 2 * G.edgeFinset.card :=
    (sum_erase_add _ _ (mem_univ outer)).trans total
  have nc : inner.card + 1 = Fintype.card C := by
    simpa [inner] using card_erase_add_one (mem_univ outer)
  have base : (∑ _c ∈ inner, (4 : ℕ)) = 4 * inner.card := by simp [Nat.mul_comm]
  have small : ∀ c ∈ inner, 4 ≤ length c := fun c _ => (four c).1
  have bound := sum_le_sum small
  refine ⟨by omega, ?_⟩
  intro eq
  have sharp : (∑ _c ∈ inner, (4 : ℕ)) = ∑ c ∈ inner, length c := by omega
  obtain ⟨vertices, unique⟩ := slots (show length outer = _ by omega)
  refine ⟨vertices, unique, by omega, ?_⟩
  intro d hd
  have exactFour : length (region d) = 4 :=
    ((sum_eq_sum_iff_of_le small).mp sharp _ (by simp [inner, hd] : region d ∈ inner)).symm
  exact ⟨exactFour, (four _).2 exactFour d (by simp [darts])⟩


end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set Metric

/-- At every vertex in the closure of a region, that region also touches
the interior of an incident edge. A small circle meets the region and
an incident segment, so it must cross the region boundary. -/
theorem vertex_boundary_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (point : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    {v w : V} (adj : G.Adj v w) {x : ℂ}
    (touch : point v ∈ closure (connectedComponentIn (contactDrawing G point)ᶜ x)) :
    ∃ (d : G.Dart) (q : ℂ), d.fst = v ∧
      q ∈ closure (connectedComponentIn (contactDrawing G point)ᶜ x) ∧
      q ∈ openSegment ℝ (point d.fst) (point d.snd) := by
  classical
  let C := connectedComponentIn (contactDrawing G point)ᶜ x
  let p := point v
  have closed : IsClosed (contactDrawing G point) := by
    apply isClosed_biUnion_finset
    intro e _
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image (by rw [AffineMap.coe_lineMap]; fun_prop)).isClosed
  have outside : C ⊆ (contactDrawing G point)ᶜ := connectedComponentIn_subset _ _
  have mem : p ∈ contactDrawing G point :=
    (mem_contactDrawing G point).mpr ⟨v,w,adj,left_mem_segment ℝ _ _⟩
  obtain ⟨r, hr, rays⟩ := contact_drawing_local_rays (p := p) (contactEdgePairs G point)
    (by
      intro e he
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
      exact unit d.adj) (by
      intro e he ne
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
      exact separated (fun h => ne (congrArg point h)))
  obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.mp touch _
    (ball_mem_nhds p (lt_min hr (by norm_num : (0 : ℝ) < 1)))
  let ρ := dist y p
  have pos : 0 < ρ := dist_pos.mpr (fun h => outside hyC (h.symm ▸ mem))
  have small : ρ < min r 1 := hy
  have near := lt_min_iff.mp small
  have distance (u : V) (hu : G.Adj v u) (t : ℝ) (ht : 0 ≤ t) :
      dist (AffineMap.lineMap p (point u) t) p = t := by
    rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
      norm_smul, ← dist_eq_norm, _root_.dist_comm, show dist p (point u) = 1 from unit hu,
      Real.norm_eq_abs, abs_of_nonneg ht, mul_one]
  have hit : ∃ q ∈ sphere p ρ, q ∈ closure C ∧ q ∈ contactDrawing G point := by
    by_contra! no
    have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    have circle := (isConnected_sphere rank p pos.le).isPreconnected
    have all := circle.subset_of_closure_inter_subset
      (show IsOpen C from closed.isOpen_compl.connectedComponentIn)
      ⟨y, mem_sphere.mpr rfl, hyC⟩ (by
        rintro q ⟨hc, hs⟩
        have hq : q ∈ (contactDrawing G point)ᶜ := no q hs hc
        obtain ⟨z, hz, hzC⟩ := mem_closure_iff_nhds.mp hc _
          (connectedComponentIn_mem_nhds (closed.isOpen_compl.mem_nhds hq))
        unfold C
        rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hq)
    exact outside (all (mem_sphere.mpr (distance w adj ρ pos.le)))
      ((mem_contactDrawing G point).mpr ⟨v,w,adj,by
        rw [segment_eq_image_lineMap]
        exact ⟨ρ, ⟨pos.le,near.2.le⟩, rfl⟩⟩)
  obtain ⟨q, hq, hc, hd⟩ := hit
  have distq := mem_sphere.mp hq
  obtain ⟨e, he, t, ht, dir⟩ := (rays q (mem_ball.mpr (distq.trans_lt near.1))).mp
    (by obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hd; exact ⟨i, hi, h⟩)
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
  have ray : ∃ u, G.Adj v u ∧ q = p + t • (point u - p) := by
    have inj : Function.Injective point := by
      intro a b eq
      by_contra h
      have bad := separated h
      norm_num [eq] at bad
    rcases dir with ⟨h, eq⟩ | ⟨h, eq⟩
    · exact ⟨d.snd, (inj (show point d.fst = point v from h)) ▸ d.adj, eq⟩
    · exact ⟨d.fst, (inj (show point d.snd = point v from h)) ▸ d.adj.symm, eq⟩
  obtain ⟨u, hu, eq⟩ := ray
  have line : AffineMap.lineMap p (point u) t = q := by
    rw [AffineMap.lineMap_apply_module', add_comm, ← eq]
  have tr := (distance u hu t ht).symm.trans (line ▸ distq : dist (AffineMap.lineMap p (point u) t) p = ρ)
  refine ⟨⟨(v,u),hu⟩, q, rfl, hc, ?_⟩
  rw [openSegment_eq_image_lineMap]
  exact ⟨t, tr.symm ▸ (show ρ ∈ Ioo (0 : ℝ) 1 from ⟨pos,near.2⟩), line⟩


end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set Metric
open scoped InnerProductSpace

/-- The non-strict contact and diameter bound with geometric equality
data. Every vertex on a region boundary starts a dart of that region,
and every non-exterior region at equality is a simple quadrilateral. -/
theorem contact_diameter_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (point : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (point v) (point w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (point v) (point w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u,
      dist (point u) (point w) ≤ dist (point v) (point w)) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 ≤ 2 * Fintype.card V ∧
    (G.edgeFinset.card + diameter.edgeFinset.card + 2 = 2 * Fintype.card V →
      ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
        (region : G.Dart → Set ℂ) (outer : Set ℂ),
        let f := faceSuccessor rotation
        (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
        outer ∈ componentFamily (contactDrawing G point)ᶜ ∧
        (∀ d, region d ∈ componentFamily (contactDrawing G point)ᶜ) ∧
        (∀ d, ∀ s ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo 0 ε,
          AffineMap.lineMap (point d.fst) (point d.snd) s +
            t • (-(Complex.I * (point d.snd - point d.fst))) ∈ region d) ∧
        (∀ c ∈ componentFamily (contactDrawing G point)ᶜ, ∀ v, point v ∈ closure c →
          ∃ d, region d = c ∧ d.fst = v) ∧
        (∀ a : V, ∀ u : ℂ, u ≠ 0 → (∀ w, ⟪point w - point a, u⟫_ℝ ≤ 0) →
          ∃ d, region d = outer ∧ d.fst = a) ∧
        (∀ d : diameter.Dart, ∃ e, region e = outer ∧ e.fst = d.fst) ∧
        (∀ d e, region d = region e ↔ f.SameCycle d e) ∧
        (∀ d, region (f d) = region d) ∧
        (∀ d, segment ℝ (point d.fst) (point d.snd) ⊆ closure (region d)) ∧
        (∀ d, region d = outer → ∃ w, diameter.Adj d.fst w) ∧
        (∀ d e, region d = outer → region e = outer → d.fst = e.fst → d = e) ∧
        (∀ w : G.Dart → ℝ, (∀ d, w d.symm = -w d) →
          (∀ d, region d ≠ outer → w (f (f d)) = -w d) →
          ∃ P : V → ℝ, ∀ d : G.Dart, P d.fst - P d.snd = w d) ∧
        (∀ d, region d ≠ outer → f (f (f (f d))) = d ∧
          Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst])) := by
  classical
  have nontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have inj : Function.Injective point := by
    intro a b eq
    by_contra h
    have bad := separated h
    norm_num [eq] at bad
  have inc (v : V) : ∃ d : G.Dart, d.fst = v := by
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial v
    exact ⟨⟨(v,w), hw⟩, rfl⟩
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨edge, _⟩ := inc v
  let drawing := contactDrawing G point
  let C := ↥(componentFamily drawingᶜ)
  have fin : Finite C := finite_contact_components G point inj unit separated inc edge
  let ft : Fintype C := Fintype.ofFinite C
  have lower := contact_component_lower_bound G point conn unit separated
  change G.edgeFinset.card + 2 ≤ Fintype.card V + Nat.card C at lower
  rw [Nat.card_eq_fintype_card] at lower
  obtain ⟨anchor, ha⟩ := contact_graph_right_side_anchors G point unit separated
  obtain ⟨rotation, orbit, same⟩ := contact_face_successor_preserves_component G point
    inj unit separated anchor (fun d => (ha d).2.2)
  let region (d : G.Dart) : C :=
    ⟨connectedComponentIn drawingᶜ (anchor d), ⟨⟨anchor d, (ha d).1⟩, rfl⟩⟩
  have onto : Function.Surjective region := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨d, hd⟩ := contact_component_has_dart G point unit separated inc edge anchor
      (fun d => (ha d).2.2) x x.property
    exact ⟨d, Subtype.ext hd.symm⟩
  have step (d : G.Dart) : region (faceSuccessor rotation d) = region d :=
    Subtype.ext (same _ _ (Equiv.Perm.SameCycle.rfl.apply_left))
  have boundary (c : C) (a : V) (touch : point a ∈ closure c.val) :
      ∃ d, region d = c ∧ d.fst = a := by
    obtain ⟨_, ⟨x, rfl⟩⟩ := c
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial a
    obtain ⟨d, q, first, hc, hq⟩ := vertex_boundary_edge G point unit separated hw (x := x) touch
    rcases contact_component_at_edge G point unit separated anchor (fun d => (ha d).2.2)
        x d q hc hq with h | h
    · exact ⟨faceSuccessor rotation d.symm, (step _).trans (Subtype.ext h.symm),
        (faceSuccessor_fst rotation d.symm).trans first⟩
    · exact ⟨d, Subtype.ext h.symm, first⟩
  have hull : drawing ⊆ convexHull ℝ (range point) := by
    intro z hz
    obtain ⟨u,w,_,h⟩ := (mem_contactDrawing G point).mp hz
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ (range point) ⟨u,rfl⟩)
      (subset_convexHull ℝ (range point) ⟨w,rfl⟩) h
  obtain ⟨r, hr, hball⟩ := (finite_range point).isBounded.subset_ball_lt 0 0
  have inside : drawing ⊆ ball 0 r := hull.trans (convexHull_min hball (convex_ball _ _))
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  obtain ⟨z, hz⟩ := (isConnected_sphere rank (0 : ℂ) hr.le).nonempty
  have out : z ∈ drawingᶜ := fun h => (mem_ball.mp (inside h)).ne (mem_sphere.mp hz)
  let outer : C := ⟨connectedComponentIn drawingᶜ z, ⟨⟨z,out⟩,rfl⟩⟩
  have covers (d : diameter.Dart) : ∃ e, region e = outer ∧ e.fst = d.fst := by
    apply boundary
    obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial d.fst
    exact diameter_endpoint_in_exterior_closure rank hull inside hz
      ((mem_contactDrawing G point).mpr ⟨_,_,hw,left_mem_segment ℝ _ _⟩)
      (inj.ne d.adj.ne) (by rintro _ ⟨u,rfl⟩; exact maximal d.adj u)
  obtain ⟨bound, sharp⟩ := mixed_count_of_regions conn size free diameter matching rotation
    orbit region onto step lower outer covers
  refine ⟨bound, fun eq => ?_⟩
  obtain ⟨ends, unique, _, quad⟩ := sharp eq
  refine ⟨rotation, fun d => (region d).val, outer.val, orbit, outer.property,
    fun d => (region d).property, fun d => (ha d).2.2, ?_, ?_, ?_,
    fun d e => ⟨fun h => one_walk_per_region conn rotation orbit region onto step
      (fun a b hab => Subtype.ext (same a b hab)) lower d e (Subtype.ext h), same d e⟩,
    fun d => congrArg Subtype.val (step d),
    fun d => (ha d).2.1, ?_, ?_, ?_, ?_⟩
  · intro c hc a h
    obtain ⟨d, hd, he⟩ := boundary ⟨c,hc⟩ a h
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro a u ne support
    have ballA : point a ∈ ball 0 r := hball ⟨a,rfl⟩
    have all (y : ℂ) (hy : y ∈ drawing) : ⟪y - point a, u⟫_ℝ ≤ 0 := by
      obtain ⟨v,w,_,s,t,hs,ht,sum,eq⟩ := (mem_contactDrawing G point).mp hy
      rw [← eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [inner_sub_left, sub_nonpos] at support
      nlinarith [mul_le_mul_of_nonneg_left (support v) hs,
        mul_le_mul_of_nonneg_left (support w) ht, congrArg (· * ⟪point a,u⟫_ℝ) sum]
    have touch := supporting_point_in_exterior_closure rank inside hz ballA ne all
    obtain ⟨d,hd,he⟩ := boundary outer a touch
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro e
    obtain ⟨d, hd, he⟩ := covers e
    exact ⟨d, congrArg Subtype.val hd, he⟩
  · intro d hd
    have h : d.fst ∈ (Finset.univ.filter (fun e => region e = outer)).image (fun e => e.fst) :=
      Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Subtype.ext hd⟩, rfl⟩
    rw [ends] at h
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    exact ⟨e.snd, he ▸ e.adj⟩
  · intro d e hd he h
    exact unique (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hd⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext he⟩) h
  · intro w rev cancel
    exact integrate_dart_weight conn rotation orbit region onto step lower outer w rev
      (fun d hd => cancel d (fun h => hd (Subtype.ext h)))
  · intro d hd
    exact (quad d (fun h => hd (congrArg Subtype.val h))).2


end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

variable {V : Type*} {G : SimpleGraph V}

def dartVector (p : V → ℂ) (d : G.Dart) : ℂ := p d.snd - p d.fst

/-- On a simple quadrilateral face the opposite dart is reversed and
the two successive directions make an angle between 60 and 120 degrees. -/
theorem quad_directions (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (d : G.Dart) :
    let f := faceSuccessor rotation
    f (f (f (f d))) = d →
    Function.Injective ![d.fst, (f d).fst, (f (f d)).fst, (f (f (f d))).fst] →
    dartVector p (f (f d)) = -dartVector p d ∧
    |⟪dartVector p d, dartVector p (f d)⟫_ℝ| < 1 / 2 := by
  intro f ret inj
  let a := d.fst
  let b := (f d).fst
  let c := (f (f d)).fst
  let e := (f (f (f d))).fst
  have ab : G.Adj a b := d.adj
  have bc : G.Adj b c := (f d).adj
  have ce : G.Adj c e := (f (f d)).adj
  have ea : G.Adj e a := by
    have h : G.Adj e (f (f (f (f d)))).fst := (f (f (f d))).adj
    rwa [ret] at h
  have ac : 1 < dist (p a) (p c) := by
    refine lt_of_le_of_ne (separated ?_) ?_
    · exact fun h => (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) h)
    · exact fun h => free ⟨a,b,c,ab,bc,(unit.mpr h.symm).symm⟩
  have be : 1 < dist (p b) (p e) := by
    refine lt_of_le_of_ne (separated ?_) ?_
    · exact fun h => (by decide : (1 : Fin 4) ≠ 3) (inj (a₁ := 1) (a₂ := 3) h)
    · exact fun h => free ⟨b,c,e,bc,ce,(unit.mpr h.symm).symm⟩
  let L := Complex.orthonormalBasisOneI.repr
  have para : p a + p c = p b + p e := by
    apply L.injective
    rw [map_add, map_add]
    apply unit_quadrilateral_parallelogram
    · exact L.injective.ne (dist_pos.mp (by linarith : 0 < dist (p a) (p c)))
    · exact L.injective.ne (dist_pos.mp (by linarith : 0 < dist (p b) (p e)))
    · rw [L.dist_map]; exact unit.mp ab
    · rw [L.dist_map]; exact unit.mp bc
    · rw [L.dist_map]; exact unit.mp ce
    · rw [L.dist_map]; exact unit.mp ea
  change p e - p c = -(p b - p a) ∧ |⟪p b - p a, p c - p b⟫_ℝ| < 1 / 2
  constructor
  · linear_combination (norm := abel) -para
  apply rhombus_direction_bound
  · rw [← dist_eq_norm, _root_.dist_comm]; exact unit.mp ab
  · rw [← dist_eq_norm, _root_.dist_comm]; exact unit.mp bc
  · rw [show p b - p a - (p c - p b) = p b - p e by linear_combination (norm := abel) -para,
      ← dist_eq_norm]
    exact be
  · rw [show p b - p a + (p c - p b) = p c - p a by abel,
      ← dist_eq_norm, _root_.dist_comm]
    exact ac

/-- Reverse across an edge, then advance two darts around the new face.
This is a permutation even before restricting to quadrilateral faces. -/
def trackStep (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) : Equiv.Perm G.Dart :=
  Dart.symm_involutive.toPerm.trans ((faceSuccessor rotation).trans (faceSuccessor rotation))

/-- The first return to the exterior exists by finiteness of the dart
permutation. Until then all crossed darts have the original vector. -/
theorem opposite_exterior_dart [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop)
    (step : ∀ d, outer (faceSuccessor rotation d) ↔ outer d)
    (reverse : ∀ d, ¬outer d →
      dartVector p (faceSuccessor rotation (faceSuccessor rotation d)) = -dartVector p d)
    (d : G.Dart) (start : outer d) :
    let T := trackStep rotation
    ∃ n : ℕ, outer (T^[n] d).symm ∧
      (∀ i < n, ¬outer (T^[i] d).symm) ∧
      (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) ∧
      dartVector p (T^[n] d).symm = -dartVector p d := by
  classical
  intro T
  have exits : ∃ n : ℕ, outer (T^[n] d).symm := by
    let n := orderOf T - 1
    have len : n + 1 = orderOf T := Nat.sub_add_cancel (orderOf_pos T)
    have back : T (T^[n] d) = d := by
      rw [← Function.iterate_succ_apply' (⇑T) n d, Nat.succ_eq_add_one, len, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    refine ⟨n, (step _).mp ((step _).mp ?_)⟩
    change outer (T (T^[n] d))
    rwa [back]
  let n := Nat.find exits
  have first : ∀ i < n, ¬outer (T^[i] d).symm := fun _ h => Nat.find_min exits h
  have neg (e : G.Dart) : dartVector p e.symm = -dartVector p e := neg_sub _ _ |>.symm
  have along (i : ℕ) (hi : i ≤ n) : dartVector p (T^[i] d) = dartVector p d := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (reverse _ (first i hi)).trans (by rw [neg, neg_neg, ih (by omega)])
  exact ⟨n, Nat.find_spec exits, first, along, by rw [neg, along n le_rfl]⟩

end Erdos99Local


namespace Erdos99Local

open SimpleGraph Set
open scoped InnerProductSpace

/-- Signed transverse coordinate relative to an oriented line. -/
noncomputable def transverse (a b z : ℂ) : ℝ := ((z - a) / (b - a)).im

/-- The line through two exposed points meets the drawing only
between those points. -/
theorem exposed_chord {a b q u v : ℂ} (ne : a ≠ b)
    (ua : ⟪b - a, u⟫_ℝ < 0) (vb : ⟪a - b, v⟫_ℝ < 0)
    (hu : ⟪q - a, u⟫_ℝ ≤ 0) (hv : ⟪q - b, v⟫_ℝ ≤ 0)
    (line : transverse a b q = 0) : q ∈ segment ℝ a b := by
  let t := ((q - a) / (b - a)).re
  have real : (t : ℂ) = (q - a) / (b - a) := by
    apply Complex.ext
    · rfl
    · exact line.symm
  have eq : q - a = t • (b - a) := by
    rw [Complex.real_smul, real, div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)]
  have eq' : q - b = (1 - t) • (a - b) := by
    rw [sub_smul, one_smul, ← neg_sub b a, smul_neg, ← eq]
    abel
  rw [eq, real_inner_smul_left] at hu
  rw [eq', real_inner_smul_left] at hv
  rw [segment_eq_image_lineMap]
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · exact nonneg_of_mul_nonpos_left hu ua
  · exact sub_nonneg.mp (nonneg_of_mul_nonpos_left hv vb)
  · rw [AffineMap.lineMap_apply_module', ← eq, sub_add_cancel]

variable {V : Type*} {G : SimpleGraph V}

/-- The endpoints of a disjoint edge have strictly matching signs
relative to the line of an exposed contact edge. -/
theorem disjoint_edge_side (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (d e : G.Dart) (away : d.fst ≠ e.fst ∧ d.fst ≠ e.snd ∧ d.snd ≠ e.fst ∧ d.snd ≠ e.snd)
    (exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0) :
    let L := transverse (p d.fst) (p d.snd)
    (0 < L (p e.fst) → 0 < L (p e.snd)) ∧
    (L (p e.fst) < 0 → L (p e.snd) < 0) := by
  intro L
  have inj : Function.Injective p := by
    intro x y he
    by_contra h
    have bad := separated h
    norm_num [he] at bad
  have miss (q : ℂ) (hq : q ∈ segment ℝ (p e.fst) (p e.snd)) : L q ≠ 0 := by
    intro line
    have support (a : V) (ha : a ∈ ({d.fst,d.snd} : Set V)) :
        ∃ u : ℂ, (∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0) ∧ ⟪q - p a, u⟫_ℝ ≤ 0 := by
      obtain ⟨u, hu⟩ := exposed a ha
      refine ⟨u, hu, ?_⟩
      have bound (w : V) : ⟪p w, u⟫_ℝ ≤ ⟪p a, u⟫_ℝ := by
        by_cases h : w = a
        · rw [h]
        · simpa only [inner_sub_left, sub_nonpos] using (hu w h).le
      obtain ⟨s,t,hs,ht,sum,eq⟩ := hq
      rw [← eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left (bound e.fst) hs,
        mul_le_mul_of_nonneg_left (bound e.snd) ht, congrArg (· * ⟪p a,u⟫_ℝ) sum]
    obtain ⟨u, hu, uq⟩ := support d.fst (by simp)
    obtain ⟨v, hv, vq⟩ := support d.snd (by simp)
    have h := exposed_chord (inj.ne d.adj.ne) (hu _ d.adj.ne.symm) (hv _ d.adj.ne) uq vq line
    have cross := contact_segments_meet_at_vertex (unit d.adj) (unit e.adj) (by
      intro x hx y hy ne
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact separated (fun he => ne (congrArg p he))) (by
      simp only [inj.eq_iff]; tauto) h hq
    rcases cross with ⟨rfl | rfl, he⟩ <;> simp only [inj.eq_iff] at he <;> tauto
  have cont : Continuous L := by unfold L transverse; fun_prop
  have conn := (convex_segment (p e.fst) (p e.snd)).isPreconnected
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨q,hq,eq⟩ := conn.intermediate_value (right_mem_segment ℝ _ _)
      (left_mem_segment ℝ _ _) cont.continuousOn (show 0 ∈ Icc _ _ from ⟨hn,hp.le⟩)
    exact miss q hq eq
  · intro hn
    by_contra! hp
    obtain ⟨q,hq,eq⟩ := conn.intermediate_value (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _) cont.continuousOn (show 0 ∈ Icc _ _ from ⟨hn.le,hp⟩)
    exact miss q hq eq


/-- The only vertices on the exposed chord line are its endpoints. -/
theorem exposed_chord_vertex (p : V → ℂ)
    (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (d : G.Dart) (exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0)
    (w : V) (line : transverse (p d.fst) (p d.snd) (p w) = 0) :
    w = d.fst ∨ w = d.snd := by
  by_contra! h
  obtain ⟨u,hu⟩ := exposed d.fst (by simp)
  obtain ⟨v,hv⟩ := exposed d.snd (by simp)
  have ne : p d.fst ≠ p d.snd := by
    intro eq
    have bad := unit d.adj
    simp [eq] at bad
  have seg := exposed_chord ne (hu _ d.adj.ne.symm) (hv _ d.adj.ne)
    (hu w h.1).le (hv w h.2).le line
  rcases contact_segment_vertex (unit d.adj) (fun _ => separated h.1) seg with eq | eq
  · have bad := separated h.1
    norm_num [eq] at bad
  · have bad := separated h.2
    norm_num [eq] at bad

/-- On a single exterior walk visiting each exposed vertex once,
the rest of the walk stays strictly on one side of any chosen edge. -/
theorem exterior_support [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (unit : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop)
    (step : ∀ d, outer (faceSuccessor rotation d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → (faceSuccessor rotation).SameCycle d e)
    (unique : ∀ d e, outer d → outer e → d.fst = e.fst → d = e)
    (expose : ∀ d, outer d → ∃ u : ℂ, ∀ w, w ≠ d.fst → ⟪p w - p d.fst, u⟫_ℝ < 0)
    (d : G.Dart) (hd : outer d) :
    let L := transverse (p d.fst) (p d.snd)
    (∀ e, outer e → 0 ≤ L (p e.fst)) ∨ (∀ e, outer e → L (p e.fst) ≤ 0) := by
  intro L
  let f := faceSuccessor rotation
  have next (e : G.Dart) (he : outer e) : outer (f e) := (step e).mpr he
  have exposed : ∀ a ∈ ({d.fst,d.snd} : Set V), ∃ u : ℂ,
      ∀ w, w ≠ a → ⟪p w - p a, u⟫_ℝ < 0 := by
    intro a ha
    simp only [mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact expose d hd
    · exact expose (f d) (next d hd)
  have zeroA : L (p d.fst) = 0 := by simp [L, transverse]
  have zeroB : L (p d.snd) = 0 := by
    have ne : p d.snd - p d.fst ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have bad := unit d.adj
      simp [h] at bad)
    simp [L, transverse, ne]
  have propagate (P : ℝ → Prop) (zero : P 0) (initial : P (L (p (f d).snd)))
      (move : ∀ e : G.Dart, d.fst ≠ e.fst ∧ d.fst ≠ e.snd ∧ d.snd ≠ e.fst ∧ d.snd ≠ e.snd →
        L (p e.fst) ≠ 0 → P (L (p e.fst)) → P (L (p e.snd))) :
      ∀ e, outer e → P (L (p e.fst)) := by
    intro e he
    obtain ⟨n, hn⟩ := (cycle d e hd he).exists_nat_pow_eq
    have iterate (k : ℕ) : outer (f^[k] d) ∧ P (L (p (f^[k] d).fst)) := by
      induction k with
      | zero => exact ⟨hd, zeroA.symm ▸ zero⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        let a := f^[k] d
        refine ⟨next a ih.1, ?_⟩
        change P (L (p a.snd))
        by_cases h : d.fst = a.snd
        · rwa [← h, zeroA]
        by_cases j : d.snd = a.snd
        · rwa [← j, zeroB]
        by_cases l : d.fst = a.fst
        · exact (j (congrArg (fun t : G.Dart => t.snd) (unique d a hd ih.1 l))).elim
        by_cases m : d.snd = a.fst
        · rw [← unique (f d) a (next d hd) ih.1 m]
          exact initial
        refine move a ⟨l,h,m,j⟩ (fun heq => ?_) ih.2
        exact (exposed_chord_vertex p unit separated d exposed _ heq).elim
          (Ne.symm l) (Ne.symm m)
    rw [← hn, Equiv.Perm.coe_pow]
    exact (iterate n).2
  rcases le_total 0 (L (p (f d).snd)) with pos | neg
  · left
    exact propagate (0 ≤ ·) le_rfl pos fun e away ne h =>
      ((disjoint_edge_side p unit separated d e away exposed).1 (lt_of_le_of_ne h ne.symm)).le
  · right
    exact propagate (· ≤ 0) le_rfl neg fun e away ne h =>
      ((disjoint_edge_side p unit separated d e away exposed).2 (lt_of_le_of_ne h ne)).le


open scoped ComplexConjugate

theorem transverse_eq_inner (a b z : ℂ) (unit : dist a b = 1) :
    transverse a b z = ⟪z - a, Complex.I * (b - a)⟫_ℝ := by
  have norm : ‖b - a‖ = 1 := by rw [← dist_eq_norm, _root_.dist_comm, unit]
  rw [transverse, div_eq_mul_inv, Complex.inv_eq_conj norm, real_inner_comm]
  change ((z - a) * conj (b - a)).im = ((z - a) * conj (Complex.I * (b - a))).re
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A supporting inequality on exterior darts extends to the full
drawing, since a maximizer of any nonzero projection is exterior. -/
theorem exterior_support_all [Fintype V] (p : V → ℂ) (outer : G.Dart → Prop)
    (top : ∀ a : V, ∀ u : ℂ, u ≠ 0 → (∀ w, ⟪p w - p a, u⟫_ℝ ≤ 0) →
      ∃ d, outer d ∧ d.fst = a)
    (d : G.Dart) (unit : dist (p d.fst) (p d.snd) = 1)
    (side : (∀ e, outer e → 0 ≤ transverse (p d.fst) (p d.snd) (p e.fst)) ∨
      (∀ e, outer e → transverse (p d.fst) (p d.snd) (p e.fst) ≤ 0)) :
    let N := Complex.I * dartVector p d
    (∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0) := by
  classical
  intro N
  have ne : N ≠ 0 := mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (by
    intro h
    simp [h] at unit))
  have bound (u : ℂ) (hu : u ≠ 0) (h : ∀ e, outer e → ⟪p e.fst - p d.fst, u⟫_ℝ ≤ 0) :
      ∀ v, ⟪p v - p d.fst, u⟫_ℝ ≤ 0 := by
    obtain ⟨a, _, best⟩ := Finset.exists_max_image Finset.univ (fun w => ⟪p w,u⟫_ℝ)
      ⟨d.fst, Finset.mem_univ _⟩
    obtain ⟨e, he, rfl⟩ := top a u hu (fun w => by
      rw [inner_sub_left, sub_nonpos]; exact best w (Finset.mem_univ _))
    intro v
    rw [inner_sub_left, sub_nonpos]
    exact (best v (Finset.mem_univ _)).trans (by simpa only [inner_sub_left, sub_nonpos] using h e he)
  simp only [transverse_eq_inner _ _ _ unit] at side
  rcases side with pos | neg
  · left
    have h := bound (-N) (neg_ne_zero.mpr ne) (fun e he => by
      rw [inner_neg_right, neg_nonpos]; exact pos e he)
    simpa only [inner_neg_right, neg_nonpos] using h
  · exact Or.inr (bound N ne neg)

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- A failure of the strict bound produces a single exterior cycle
of supporting edges. Each such edge begins a nonempty strip of
quadrilaterals terminating at an oppositely directed exterior edge. -/
theorem tracks_of_mixed_equality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (p : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u, dist (p u) (p w) ≤ dist (p v) (p w))
    (bad : 2 * Fintype.card V ≤ G.edgeFinset.card + diameter.edgeFinset.card + 2) :
    ∃ (rotation : ∀ v, Equiv.Perm (G.neighborSet v)) (outer : G.Dart → Prop),
      let f := faceSuccessor rotation
      let T := trackStep rotation
      (∀ v (x y : G.neighborSet v), ∃ n : ℕ, (rotation v)^[n] x = y) ∧
      (∀ d, outer (f d) ↔ outer d) ∧
      (∀ d e, outer d → outer e → f.SameCycle d e) ∧
      (∀ d e, outer d → outer e → d.fst = e.fst → d = e) ∧
      (∀ d : diameter.Dart, ∃ e, outer e ∧ e.fst = d.fst) ∧
      (∀ d, outer d → ∃ w, diameter.Adj d.fst w) ∧
      (∀ w : ℂ → ℝ, (∀ z, w (-z) = -w z) →
        ∃ P : V → ℝ, ∀ d : G.Dart, P d.fst - P d.snd = w (dartVector p d)) ∧
      (∀ d, ¬outer d → f (f (f (f d))) = d ∧
        dartVector p (f (f d)) = -dartVector p d ∧
        |⟪dartVector p d, dartVector p (f d)⟫_ℝ| < 1 / 2) ∧
      ∀ d, outer d →
        let N := Complex.I * dartVector p d
        ((∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0)) ∧
        (∀ w, ⟪p w - p d.fst, N⟫_ℝ = 0 → w = d.fst ∨ w = d.snd) ∧
        ∃ n : ℕ, 0 < n ∧ outer (T^[n] d).symm ∧
          (∀ i < n, ¬outer (T^[i] d).symm) ∧
          (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) ∧
          dartVector p (T^[n] d).symm = -dartVector p d := by
  have length : ∀ ⦃v w⦄, G.Adj v w → dist (p v) (p w) = 1 := fun _ _ h => unit.mp h
  obtain ⟨le, sharp⟩ := contact_diameter_bound G diameter p conn size free length separated
    matching maximal
  obtain ⟨rotation, region, outside, orbit, _, _, _, _, top, covers, same, step, _, ends,
    unique, integrate, quad⟩ := sharp (le_antisymm le bad)
  let outer (d : G.Dart) := region d = outside
  let f := faceSuccessor rotation
  have stable (d : G.Dart) : outer (f d) ↔ outer d := by unfold outer; rw [step]
  have cycle (d e : G.Dart) (hd : outer d) (he : outer e) : f.SameCycle d e :=
    (same d e).mp (hd.trans he.symm)
  have expose (d : G.Dart) (hd : outer d) : ∃ u : ℂ, ∀ w, w ≠ d.fst →
      ⟪p w - p d.fst, u⟫_ℝ < 0 := by
    obtain ⟨v,hv⟩ := ends d hd
    refine ⟨p d.fst - p v, fun w hw => diameter_exposes ?_ (maximal hv w)⟩
    intro eq
    have h := separated hw
    norm_num [eq] at h
  have directions (d : G.Dart) (hd : ¬outer d) :=
    quad_directions p unit separated free rotation d (quad d hd).1 (quad d hd).2
  refine ⟨rotation, outer, orbit, stable, cycle, unique, covers, ends, ?_,
    fun d hd => ⟨(quad d hd).1, directions d hd⟩, ?_⟩
  · intro w odd
    apply integrate (fun d => w (dartVector p d))
    · intro d
      rw [show dartVector p d.symm = -dartVector p d from (neg_sub _ _).symm, odd]
    · intro d hd
      rw [(directions d hd).1, odd]
  intro d hd
  have side := exterior_support p length separated rotation outer stable cycle unique expose d hd
  refine ⟨exterior_support_all p outer top d (length d.adj) side, ?_, ?_⟩
  · intro w hw
    apply exposed_chord_vertex p length separated d _ w
    · rw [transverse_eq_inner _ _ _ (length d.adj)]
      exact hw
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact expose d hd
      · exact expose (f d) ((stable d).mpr hd)
  · obtain ⟨n, exit, first, along, neg⟩ := opposite_exterior_dart p rotation outer stable
      (fun e he => (directions e he).1) d hd
    refine ⟨n, ?_, exit, first, along, neg⟩
    by_contra! h
    obtain rfl : n = 0 := by omega
    change outer d.symm at exit
    have h₁ : f d = d.symm := unique _ _ ((stable d).mpr hd) exit rfl
    have h₂ : f d.symm = d := unique _ _ ((stable d.symm).mpr exit) hd rfl
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d d.symm d d.symm h₁ h₂ h₁ h₂
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- Count a direction with signs, ignoring all other directions. -/
noncomputable def directionWeight (u z : ℂ) : ℝ := by
  classical
  exact (if z = u then (1 : ℝ) else 0) - (if z = -u then (1 : ℝ) else 0)

theorem directionWeight_neg (u z : ℂ) : directionWeight u (-z) = -directionWeight u z := by
  classical
  simp only [directionWeight, neg_eq_iff_eq_neg, neg_neg, neg_sub]

theorem directionWeight_self {u : ℂ} (hu : u ≠ 0) : directionWeight u u = 1 := by
  have ne : u ≠ -u := fun h => hu (by linear_combination h / 2)
  simp [directionWeight, ne]

variable {V : Type*} {G : SimpleGraph V}

/-- A strip joining distinct levels must cross a tile carrying the
chosen direction. Its two unit directions then satisfy the angle bound. -/
theorem strip_level_change (p : V → ℂ) (rotation : ∀ v, Equiv.Perm (G.neighborSet v))
    (outer : G.Dart → Prop) (u : ℂ) (P : V → ℝ)
    (level : ∀ e : G.Dart, P e.fst - P e.snd = directionWeight u (dartVector p e))
    (angle : ∀ e, ¬outer e →
      |⟪dartVector p e, dartVector p (faceSuccessor rotation e)⟫_ℝ| < 1 / 2)
    (d : G.Dart) (n : ℕ) :
    let T := trackStep rotation
    (∀ i < n, ¬outer (T^[i] d).symm) →
    (∀ i ≤ n, dartVector p (T^[i] d) = dartVector p d) →
    P d.fst ≠ P (T^[n] d).fst →
    |⟪dartVector p d, u⟫_ℝ| < 1 / 2 := by
  intro T inside along changeLevel
  by_contra! wide
  have constant (i : ℕ) (hi : i ≤ n) : P d.fst = P (T^[i] d).fst := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      apply (ih (by omega)).trans
      let e := T^[i] d
      let a := faceSuccessor rotation e.symm
      have h : |⟪dartVector p e.symm, dartVector p a⟫_ℝ| < 1 / 2 := angle _ (inside i hi)
      have neg : dartVector p e.symm = -dartVector p d :=
        (show dartVector p e.symm = -dartVector p e from (neg_sub _ _).symm).trans
          (congrArg Neg.neg (along i (by omega)))
      rw [neg, inner_neg_left, abs_neg] at h
      have ne : dartVector p a ≠ u := fun eq => (not_lt_of_ge wide) (eq ▸ h)
      have ne' : dartVector p a ≠ -u := by
        intro eq
        rw [eq, inner_neg_right, abs_neg] at h
        exact (not_lt_of_ge wide) h
      have zero := level a
      simp only [directionWeight, if_neg ne, if_neg ne', sub_zero] at zero
      exact sub_eq_zero.mp zero
  exact changeLevel (constant n le_rfl)

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace ComplexConjugate

noncomputable def turn (s : ℝ) (u v : ℂ) : ℝ := s * ⟪v, Complex.I * u⟫_ℝ

theorem turn_coords (s : ℝ) (u v : ℂ) :
    turn s u v = s * (u.re * v.im - u.im * v.re) := by
  rw [turn, real_inner_comm]
  change s * (v * conj (Complex.I * u)).re = _
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem turn_skew (s : ℝ) (u v : ℂ) : turn s u v = -turn s v u := by
  simp only [turn_coords]; ring

@[simp] theorem turn_self (s : ℝ) (u : ℂ) : turn s u u = 0 := by
  rw [turn_coords]; ring

@[simp] theorem turn_neg (s : ℝ) (u v : ℂ) : turn s (-u) v = -turn s u v := by
  simp only [turn, mul_neg, inner_neg_right]

@[simp] theorem turn_neg_right (s : ℝ) (u v : ℂ) : turn s u (-v) = -turn s u v := by
  simp only [turn, inner_neg_left, mul_neg]

theorem turn_sub (s : ℝ) (u v w : ℂ) : turn s u (v - w) = turn s u v - turn s u w := by
  simp only [turn, inner_sub_left, mul_sub]

theorem turn_relation (s : ℝ) (u v w x : ℂ) :
    turn s v w * turn s u x =
      turn s u w * turn s v x - turn s u v * turn s w x := by
  simp only [turn_coords]; ring

theorem turn_zero_unit {s : ℝ} (hs : s ≠ 0) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (zero : turn s u v = 0) : v = u ∨ v = -u := by
  have inv := Complex.inv_eq_conj hu
  have im : (v / u).im = 0 := by
    rw [div_eq_mul_inv, inv]
    rw [turn_coords] at zero
    have z := (mul_eq_zero.mp zero).resolve_left hs
    simp [Complex.mul_im]
    linarith
  have norm : ‖v / u‖ = 1 := by rw [norm_div, hu, hv, div_one]
  have real : ((v / u).re : ℂ) = v / u := Complex.ext rfl im.symm
  rw [← real, Complex.norm_real, Real.norm_eq_abs] at norm
  have ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp norm with h | h
  · left
    rw [h, Complex.ofReal_one] at real
    exact (div_eq_one_iff_eq ne).mp real.symm
  · right
    rw [h, Complex.ofReal_neg, Complex.ofReal_one] at real
    simpa using (div_eq_iff ne).mp real.symm

/-- Two consecutive supporting edges bracket all vectors from their
common vertex. A sign reversal in transverse projection would make
this vertex a strict extremum, except at the vertex itself. -/
theorem turn_no_flip {s : ℝ} {u v w : ℂ} (corner : 0 < turn s v w)
    (other : ∀ t : ℝ, t = 1 ∨ t = -1 → ∃ x : ℂ,
      0 ≤ turn s v x ∧ 0 ≤ turn s w x ∧
      (0 < turn s v x ∨ 0 < turn s w x) ∧ 0 ≤ t * turn s u x) :
    ¬ (0 < turn s u v ∧ turn s u w < 0) ∧
    ¬ (turn s u v < 0 ∧ 0 < turn s u w) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨x,hv,hw,h,hu⟩ := other 1 (.inl rfl)
    rw [one_mul] at hu
    have bad := mul_nonneg corner.le hu
    rw [turn_relation] at bad
    rcases h with h | h
    · linarith [mul_neg_of_neg_of_pos b h, mul_nonneg a.le hw]
    · linarith [mul_nonpos_of_nonpos_of_nonneg b.le hv, mul_pos a h]
  · rintro ⟨a,b⟩
    obtain ⟨x,hv,hw,h,hu⟩ := other (-1) (.inr rfl)
    rw [neg_one_mul, neg_nonneg] at hu
    have bad := mul_nonpos_of_nonneg_of_nonpos corner.le hu
    rw [turn_relation] at bad
    rcases h with h | h
    · linarith [mul_pos b h, mul_nonpos_of_nonpos_of_nonneg a.le hw]
    · linarith [mul_nonneg b.le hv, mul_neg_of_neg_of_pos a h]


variable {V : Type*} {G : SimpleGraph V}

/-- Choose the sign of the first supporting line. At each corner the
previous vertex is strictly on that same side of the next edge. -/
theorem orient_exterior [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (support : ∀ d, outer d →
      let N := Complex.I * dartVector p d
      ((∀ v, 0 ≤ ⟪p v - p d.fst, N⟫_ℝ) ∨ (∀ v, ⟪p v - p d.fst, N⟫_ℝ ≤ 0)) ∧
      (∀ w, ⟪p w - p d.fst, N⟫_ℝ = 0 → w = d.fst ∨ w = d.snd))
    (base : G.Dart) (hb : outer base) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ d, outer d →
      (∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)) ∧
      (∀ v, turn s (dartVector p d) (p v - p d.fst) = 0 → v = d.fst ∨ v = d.snd) ∧
      0 < turn s (dartVector p d) (dartVector p (f d)) := by
  let side (s : ℝ) (d : G.Dart) := ∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)
  have init : ∃ s : ℝ, s ≠ 0 ∧ side s base := by
    rcases (support base hb).1 with pos | neg
    · exact ⟨1, one_ne_zero, fun v => by simpa only [turn, one_mul] using pos v⟩
    · exact ⟨-1, by norm_num, fun v => by simpa only [turn, neg_one_mul, neg_nonneg] using neg v⟩
  obtain ⟨s,hs,start⟩ := init
  have strict (d : G.Dart) (hd : outer d) (v : V)
      (z : turn s (dartVector p d) (p v - p d.fst) = 0) : v = d.fst ∨ v = d.snd :=
    (support d hd).2 v ((mul_eq_zero.mp z).resolve_left hs)
  have corner (d : G.Dart) (hd : outer d) (h : side s d) :
      0 < turn s (dartVector p d) (dartVector p (f d)) := by
    have eq : turn s (dartVector p d) (dartVector p (f d)) =
        turn s (dartVector p d) (p (f d).snd - p d.fst) := by
      rw [show dartVector p (f d) = p (f d).snd - p d.fst - dartVector p d by
        unfold dartVector; rw [link]; abel, turn_sub, turn_self, sub_zero]
    rw [eq]
    refine lt_of_le_of_ne (h _) (fun z => ?_)
    exact (strict d hd _ z.symm).elim (noBack d hd) (by rw [← link d]; exact (f d).adj.ne.symm)
  have advance (d : G.Dart) (hd : outer d) (h : side s d) : side s (f d) := by
    have test : 0 < turn s (dartVector p (f d)) (p d.fst - p (f d).fst) := by
      rw [link, ← neg_sub, turn_neg_right, turn_skew, neg_neg]
      exact corner d hd h
    unfold turn at test
    rcases (support (f d) ((step d).mpr hd)).1 with pos | neg
    · have hpos : 0 < s := pos_of_mul_pos_left test (pos d.fst)
      exact fun v => mul_nonneg hpos.le (pos v)
    · have hneg : s ≤ 0 := le_of_not_gt fun hpos =>
        (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hpos.le (neg d.fst))) test
      exact fun v => mul_nonneg_of_nonpos_of_nonpos hneg (neg v)
  refine ⟨s,hs,?_⟩
  intro d hd
  obtain ⟨n, hn⟩ := (cycle base d hb hd).exists_nat_pow_eq
  have all (i : ℕ) : outer (f^[i] base) ∧ side s (f^[i] base) := by
    induction i with
    | zero => exact ⟨hb,start⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(step _).mpr ih.1, advance _ ih.1 ih.2⟩
  have h : side s d := by rw [← hn, Equiv.Perm.coe_pow]; exact (all n).2
  exact ⟨h,strict d hd,corner d hd h⟩

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

variable {V : Type*} {G : SimpleGraph V}

def SupportsWalk (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop) (s : ℝ) :=
  ∀ d, outer d →
    (∀ v, 0 ≤ turn s (dartVector p d) (p v - p d.fst)) ∧
    (∀ v, turn s (dartVector p d) (p v - p d.fst) = 0 → v = d.fst ∨ v = d.snd) ∧
    0 < turn s (dartVector p d) (dartVector p (f d))

/-- The two supporting edges supply two minimizers and two maximizers.
Consequently no intermediate corner can reverse the projection strictly. -/
theorem exterior_no_flip (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (s : ℝ) (support : SupportsWalk p f outer s)
    (a b : G.Dart) (ha : outer a) (hb : outer b) (opp : dartVector p b = -dartVector p a)
    (d : G.Dart) (hd : outer d) :
    let H := fun e => turn s (dartVector p a) (dartVector p e)
    ¬ (0 < H d ∧ H (f d) < 0) ∧ ¬ (H d < 0 ∧ 0 < H (f d)) := by
  apply turn_no_flip (support d hd).2.2
  intro t ht
  have candidate : ∃ v, v ≠ d.snd ∧ 0 ≤ t * turn s (dartVector p a) (p v - p d.snd) := by
    have low (c : G.Dart) (hc : outer c) :
        ∃ v, v ≠ d.snd ∧ turn s (dartVector p c) (p v - p d.snd) ≤ 0 := by
      have h := (support c hc).1 d.snd
      by_cases eq : c.fst = d.snd
      · refine ⟨c.snd, eq ▸ c.adj.ne.symm, ?_⟩
        rw [← eq]
        exact (turn_self s (dartVector p c)).le
      · exact ⟨c.fst,eq,by rw [← neg_sub,turn_neg_right]; exact neg_nonpos.mpr h⟩
    rcases ht with rfl | rfl
    · obtain ⟨v,hv,h⟩ := low b hb
      rw [opp,turn_neg,neg_nonpos] at h
      exact ⟨v,hv,by rwa [one_mul]⟩
    · obtain ⟨v,hv,h⟩ := low a ha
      exact ⟨v,hv,by rwa [neg_one_mul,neg_nonneg]⟩
  obtain ⟨v,hv,h⟩ := candidate
  have eq : turn s (dartVector p d) (p v - p d.snd) =
      turn s (dartVector p d) (p v - p d.fst) := by
    rw [show p v - p d.snd = p v - p d.fst - dartVector p d by unfold dartVector; abel,
      turn_sub,turn_self,sub_zero]
  have next := support (f d) ((step d).mpr hd)
  have he := next.1 v
  rw [link] at he
  refine ⟨p v - p d.snd, eq.symm ▸ (support d hd).1 v, he, ?_, h⟩
  rw [eq]
  rcases (support d hd).1 v |>.eq_or_lt with z | pos
  · have fst := ((support d hd).2.1 v z.symm).resolve_right hv
    right
    refine lt_of_le_of_ne he fun bad => ?_
    have hit := next.2.1 v (by rw [link]; exact bad.symm)
    rw [link] at hit
    exact noBack d hd ((hit.resolve_left hv).symm.trans fst)
  · exact Or.inl pos

/-- On a rising edge the tail has the lower potential. Include the
negative parallel edge at the end of the rising arc. -/
noncomputable def arcLevel (s : ℝ) (u v : ℂ) : ℝ := by
  classical
  exact if 0 < turn s u v ∨ v = -u then 1 else 0

theorem arcLevel_step {s : ℝ} (hs : s ≠ 0) {u v w : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (corner : 0 < turn s v w)
    (noFlip : ¬ (0 < turn s u v ∧ turn s u w < 0) ∧
      ¬ (turn s u v < 0 ∧ 0 < turn s u w)) :
    arcLevel s u w - arcLevel s u v = directionWeight u v := by
  classical
  have ne : u ≠ -u := by
    intro h
    have eq : u = 0 := by linear_combination h / 2
    simp [eq] at hu
  by_cases same : v = u
  · subst v
    simp [arcLevel,directionWeight,ne,corner]
  by_cases opp : v = -u
  · subst v
    rw [turn_neg] at corner
    have neg := neg_pos.mp corner
    have diff : w ≠ -u := by intro h; simp [h] at neg
    simp [arcLevel,directionWeight,ne.symm,diff,not_lt.mpr neg.le]
  have nz : turn s u v ≠ 0 := fun h =>
    (turn_zero_unit hs hu hv h).elim same opp
  have iff : (0 < turn s u w ∨ w = -u) ↔ 0 < turn s u v := by
    rcases lt_or_gt_of_ne nz with h | h
    · have le : turn s u w ≤ 0 := le_of_not_gt fun hw' => noFlip.2 ⟨h,hw'⟩
      have diff : w ≠ -u := by
        intro eq
        rw [eq,turn_neg_right,turn_skew,neg_neg] at corner
        exact (not_lt_of_ge h.le) corner
      simp [not_lt.mpr le,not_lt.mpr h.le,diff]
    · have le : 0 ≤ turn s u w := le_of_not_gt fun hw' => noFlip.1 ⟨h,hw'⟩
      refine iff_of_true ?_ h
      rcases le.eq_or_lt with eq | pos
      · right
        apply (turn_zero_unit hs hu hw eq.symm).resolve_left
        intro same'
        rw [same',turn_skew] at corner
        linarith
      · exact .inl pos
  simp [arcLevel,directionWeight,same,opp,iff]


theorem arcLevel_opposite {s : ℝ} {u v : ℂ} (nz : turn s u v ≠ 0) :
    arcLevel s u v ≠ arcLevel s u (-v) := by
  have n₁ : v ≠ u := fun h => nz (by simp [h])
  have n₂ : v ≠ -u := fun h => nz (by simp [h])
  rcases lt_or_gt_of_ne nz with h | h
  · simp [arcLevel, n₁, n₂, h, not_lt.mpr h.le]
  · simp [arcLevel, n₁, n₂, h, not_lt.mpr h.le]

/-- On the exterior the potential plus the arc indicator is constant.
Opposite edges in a transverse direction therefore have distinct levels. -/
theorem opposite_levels [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (noBack : ∀ d, outer d → (f d).snd ≠ d.fst)
    (s : ℝ) (hs : s ≠ 0) (support : SupportsWalk p f outer s)
    (unit : ∀ e : G.Dart, ‖dartVector p e‖ = 1)
    (a b : G.Dart) (ha : outer a) (hb : outer b) (opp : dartVector p b = -dartVector p a)
    (P : V → ℝ)
    (level : ∀ e : G.Dart, P e.fst - P e.snd = directionWeight (dartVector p a) (dartVector p e))
    (d e : G.Dart) (hd : outer d) (he : outer e) (rev : dartVector p e = -dartVector p d)
    (nz : turn s (dartVector p a) (dartVector p d) ≠ 0) : P d.fst ≠ P e.snd := by
  let L (x : G.Dart) := arcLevel s (dartVector p a) (dartVector p x)
  have changeL (x : G.Dart) (hx : outer x) : P (f x).fst + L (f x) = P x.fst + L x := by
    have h : L (f x) - L x = directionWeight (dartVector p a) (dartVector p x) :=
      arcLevel_step hs (unit a) (unit x) (unit (f x)) (support x hx).2.2
        (exterior_no_flip p f outer link step noBack s support a b ha hb opp x hx)
    rw [link]
    linarith [level x]
  have along (n : ℕ) : outer (f^[n] d) ∧ P (f^[n] d).fst + L (f^[n] d) = P d.fst + L d := by
    induction n with
    | zero => exact ⟨hd,rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(step _).mpr ih.1, (changeL _ ih.1).trans ih.2⟩
  obtain ⟨n, hn⟩ := (cycle d e hd he).exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hn
  have equal := (along n).2
  rw [hn] at equal
  have ne : L d ≠ L e := by unfold L; rw [rev]; exact arcLevel_opposite nz
  have n₁ : dartVector p e ≠ dartVector p a := by
    intro h
    apply nz
    rw [show dartVector p d = -dartVector p a by rw [← h,rev,neg_neg]]
    simp
  have n₂ : dartVector p e ≠ -dartVector p a := by
    intro h
    apply nz
    rw [neg_injective (rev.symm.trans h)]
    simp
  have h := level e
  simp only [directionWeight, if_neg n₁, if_neg n₂, sub_zero] at h
  intro eq
  apply ne
  linarith

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

/-- Among three successive directions, the last must reverse the first
if every transverse pair satisfies the rhombus bound. -/
theorem third_direction {s : ℝ} (hs : s ≠ 0) {u v w : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (uv : 0 < turn s u v) (vw : 0 < turn s v w)
    (small₁ : |⟪u,v⟫_ℝ| < 1 / 2) (small₂ : |⟪v,w⟫_ℝ| < 1 / 2)
    (small₃ : turn s u w ≠ 0 → |⟪u,w⟫_ℝ| < 1 / 2) : w = -u := by
  let L := Complex.orthonormalBasisOneI.repr
  have large := three_directions (L u) (L v) (L w)
    ((L.norm_map u).trans hu) ((L.norm_map v).trans hv) ((L.norm_map w).trans hw)
  rw [L.inner_map_map, L.inner_map_map, L.inner_map_map] at large
  have zero : turn s u w = 0 := by
    by_contra ne
    exact large.elim (not_le.mpr small₁)
      (fun h => h.elim (not_le.mpr (small₃ ne)) (not_le.mpr small₂))
  apply (turn_zero_unit hs hu hw zero).resolve_left
  intro eq
  rw [eq, turn_skew] at vw
  linarith

variable {V : Type*} {G : SimpleGraph V}

/-- Once the exterior vectors reverse every two steps, the exterior
closes in four steps and every exterior vertex is less than two away. -/
theorem outer_distance_lt_two [Fintype V] [DecidableRel G.Adj]
    (p : V → ℂ) (f : Equiv.Perm G.Dart) (outer : G.Dart → Prop)
    (link : ∀ d, (f d).fst = d.snd)
    (step : ∀ d, outer (f d) ↔ outer d)
    (cycle : ∀ d e, outer d → outer e → f.SameCycle d e)
    (unit : ∀ e : G.Dart, ‖dartVector p e‖ = 1)
    (reverse : ∀ d, outer d → dartVector p (f (f d)) = -dartVector p d)
    (small : ∀ d, outer d → |⟪dartVector p d,dartVector p (f d)⟫_ℝ| < 1 / 2)
    (a b : G.Dart) (ha : outer a) (hb : outer b) : dist (p a.fst) (p b.fst) < 2 := by
  have four (d : G.Dart) (hd : outer d) : p (f (f (f (f d)))).fst = p d.fst := by
    have h := reverse d hd
    have k := reverse (f d) ((step d).mpr hd)
    unfold dartVector at h k
    simp only [link] at h k ⊢
    linear_combination (norm := abel) h + k
  have reach (n : ℕ) : outer (f^[n] a) := by
    induction n with
    | zero => exact ha
    | succ i ih => rw [Function.iterate_succ_apply']; exact (step _).mpr ih
  have all (n : ℕ) : dist (p a.fst) (p (f^[n] a).fst) < 2 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 =>
        rw [_root_.dist_comm, dist_eq_norm]
        change ‖p (f a).fst - p a.fst‖ < 2
        rw [link]
        exact (unit a).trans_lt (by norm_num)
      | 2 =>
        rw [_root_.dist_comm, dist_eq_norm]
        change ‖p (f (f a)).fst - p a.fst‖ < 2
        have eq : p (f (f a)).fst - p a.fst = dartVector p a + dartVector p (f a) := by
          unfold dartVector; simp only [link]; abel
        rw [eq]
        have h := norm_add_sq_real (dartVector p a) (dartVector p (f a))
        rw [unit,unit] at h
        nlinarith [(abs_lt.mp (small a ha)).2]
      | 3 =>
        have h := unit (f (f (f a)))
        unfold dartVector at h
        rw [← link (f (f (f a))), four a ha] at h
        rw [dist_eq_norm]
        exact h.trans_lt (by norm_num)
      | k + 4 =>
        rw [Function.iterate_add_apply, show f^[k] (f^[4] a) = f^[4] (f^[k] a) by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]]
        change dist (p a.fst) (p (f (f (f (f (f^[k] a))))).fst) < 2
        rw [four _ (reach k)]
        exact ih k (by omega)
  obtain ⟨n, hn⟩ := (cycle a b ha hb).exists_nat_pow_eq
  rw [← hn, Equiv.Perm.coe_pow]
  exact all n

end Erdos99Local


namespace Erdos99Local

open SimpleGraph
open scoped InnerProductSpace

theorem strict_mixed_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (diameter : SimpleGraph V) [DecidableRel diameter.Adj]
    (p : V → ℂ) (conn : G.Connected) (size : 4 ≤ Fintype.card V)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (unit : ∀ ⦃v w⦄, G.Adj v w ↔ dist (p v) (p w) = 1)
    (separated : ∀ ⦃v w⦄, v ≠ w → 1 ≤ dist (p v) (p w))
    (matching : ∀ ⦃x y z⦄, diameter.Adj x y → diameter.Adj x z → y = z)
    (maximal : ∀ ⦃v w⦄, diameter.Adj v w → ∀ u, dist (p u) (p w) ≤ dist (p v) (p w))
    (far : diameter.Dart) (large : 2 ≤ dist (p far.fst) (p far.snd)) :
    G.edgeFinset.card + diameter.edgeFinset.card + 2 < 2 * Fintype.card V := by
  by_contra! bad
  obtain ⟨rotation, outer, orbit, step, cycle, unique, covers, _, integrate, quad, tracks⟩ :=
    tracks_of_mixed_equality G diameter p conn size free unit separated matching maximal bad
  let f := faceSuccessor rotation
  let T := trackStep rotation
  obtain ⟨first,hfirst,fst⟩ := covers far
  obtain ⟨last,hlast,snd⟩ := covers far.symm
  have next (d : G.Dart) (hd : outer d) : outer (f d) := (step d).mpr hd
  have noBack (d : G.Dart) (hd : outer d) : (f d).snd ≠ d.fst := by
    intro back
    have eq : f (f d) = d := unique _ _ (next _ (next _ hd)) hd back
    have inj := faceSuccessor_four_distinct_vertices conn size rotation orbit
      d (f d) d (f d) rfl eq rfl eq
    exact (by decide : (0 : Fin 4) ≠ 2) (inj (a₁ := 0) (a₂ := 2) rfl)
  have length (e : G.Dart) : ‖dartVector p e‖ = 1 := by
    rw [dartVector, ← dist_eq_norm]
    exact unit.mp e.adj.symm
  obtain ⟨s,hs,support⟩ := orient_exterior p f outer (faceSuccessor_fst rotation)
    step cycle noBack (fun d hd => ⟨(tracks d hd).1, (tracks d hd).2.1⟩) first hfirst
  have pair (a d : G.Dart) (ha : outer a) (hd : outer d)
      (nz : turn s (dartVector p a) (dartVector p d) ≠ 0) :
      |⟪dartVector p a,dartVector p d⟫_ℝ| < 1 / 2 := by
    obtain ⟨m,_,hb,_,_,opp⟩ := (tracks a ha).2.2
    obtain ⟨n,_,he,inside,along,rev⟩ := (tracks d hd).2.2
    obtain ⟨P, level⟩ := integrate (directionWeight (dartVector p a))
      (directionWeight_neg _)
    have diff := opposite_levels p f outer (faceSuccessor_fst rotation) step cycle noBack
      s hs support length a (T^[m] a).symm ha hb opp P level d (T^[n] d).symm hd he rev nz
    rw [real_inner_comm]
    exact strip_level_change p rotation outer _ P level (fun e h => (quad e h).2.2)
      d n inside along diff
  have small (d : G.Dart) (hd : outer d) :
      |⟪dartVector p d,dartVector p (f d)⟫_ℝ| < 1 / 2 :=
    pair d (f d) hd (next d hd) (support d hd).2.2.ne'
  have reverse (d : G.Dart) (hd : outer d) : dartVector p (f (f d)) = -dartVector p d :=
    third_direction hs (length d) (length (f d)) (length (f (f d))) (support d hd).2.2
      (support _ (next d hd)).2.2 (small d hd) (small _ (next d hd))
      (pair _ _ hd (next _ (next _ hd)))
  have short := outer_distance_lt_two p f outer (faceSuccessor_fst rotation) step cycle
    length reverse small first last hfirst hlast
  rw [fst, snd] at short
  exact (not_lt_of_ge large) short

end Erdos99Local


namespace Erdos99Local

open Finset Metric Relation
open scoped Classical

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def distanceGraph (S : Finset Plane) (r : ℝ) : SimpleGraph S where
  Adj x y := x ≠ y ∧ dist (x : Plane) (y : Plane) = r
  symm := ⟨fun _ _ h => ⟨h.1.symm, dist_comm _ _ |>.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem row_count (S : Finset Plane) (r : ℝ) [DecidableRel (distanceGraph S r).Adj] :
    (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = r).image
      (fun z => Sym2.mk z.1 z.2)).card = (distanceGraph S r).edgeFinset.card := by
  classical
  let val : S → Plane := Subtype.val
  rw [← card_image_of_injective (distanceGraph S r).edgeFinset
    (Sym2.map.injective (show Function.Injective val from Subtype.val_injective))]
  congr 1
  ext e
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨hp,ne,eq⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    refine mem_image.mpr ⟨s((⟨a,ha⟩ : S),(⟨b,hb⟩ : S)), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact ⟨fun h => ne (congrArg val h),eq⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    induction z using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at hz
      change a ≠ b ∧ dist (val a) (val b) = r at hz
      exact mem_image.mpr ⟨(val a,val b), mem_filter.mpr
        ⟨mem_product.mpr ⟨a.property,b.property⟩,fun h => hz.1 (Subtype.ext h),hz.2⟩,rfl⟩

theorem distance_connected (S : Finset Plane) (ne : S.Nonempty)
    (connected : ∀ p ∈ S, ∀ q ∈ S,
      ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) :
    (distanceGraph S 1).Connected := by
  have hne : Nonempty S := ne.to_subtype
  refine ⟨?_⟩
  intro a b
  have move {y : Plane} (h : ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) a.val y)
      (hy : y ∈ S) : (distanceGraph S 1).Reachable a ⟨y,hy⟩ := by
    induction h with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail x y _ edge ih =>
      have ad : (distanceGraph S 1).Adj ⟨x,edge.1⟩ ⟨y,hy⟩ := by
        refine ⟨?_,edge.2.2⟩
        intro eq
        have same : x = y := congrArg Subtype.val eq
        have bad := edge.2.2
        simp [same] at bad
      exact (ih edge.1).trans ad.reachable
  exact move (connected a a.property b b.property) b.property

theorem finite_diameter_pair (S : Finset Plane) (large : 2 ≤ diam (S : Set Plane)) :
    ∃ a b : S, a ≠ b ∧ dist a.val b.val = diam (S : Set Plane) := by
  classical
  have ne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at large
    norm_num at large
  obtain ⟨⟨a,b⟩,hab,best⟩ := exists_max_image (S ×ˢ S) (fun z => dist z.1 z.2) (ne.product ne)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have d : dist a b = diam (S : Set Plane) :=
    le_antisymm (dist_le_diam_of_mem S.finite_toSet.isBounded ha hb)
      (diam_le_of_forall_dist_le dist_nonneg fun x hx y hy => best (x,y) (mem_product.mpr ⟨hx,hy⟩))
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,?_,d⟩
  intro eq
  have same : a = b := congrArg Subtype.val eq
  rw [same, dist_self] at d
  linarith

def finiteTarget : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  let rows (S : Finset E) (d : ℝ) : ℕ := by
    classical
    exact (((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = d).image
      (fun z => Sym2.mk z.1 z.2)).card
  ∀ S : Finset E,
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) →
    (¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    (¬ ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, q ≠ r ∧
      dist p q = diam (S : Set E) ∧ dist p r = diam (S : Set E)) →
    (∀ p ∈ S, ∀ q ∈ S, ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ dist x y = 1) p q) →
    2 ≤ diam (S : Set E) → rows S 1 + rows S (diam (S : Set E)) + 2 < 2 * S.card

theorem finite_mixed_bound : finiteTarget := by
  classical
  unfold finiteTarget
  intro E rows S sep free matchD connected large
  let D := diam (S : Set Plane)
  let G := distanceGraph S 1
  let H := distanceGraph S D
  obtain ⟨a,b,ne,far⟩ := finite_diameter_pair S large
  have count (r : ℝ) : rows S r = (distanceGraph S r).edgeFinset.card := row_count S r
  rw [count, count, ← Fintype.card_coe S]
  change G.edgeFinset.card + H.edgeFinset.card + 2 < 2 * Fintype.card S
  by_cases size : 4 ≤ Fintype.card S
  · let L := Complex.orthonormalBasisOneI.repr.symm
    let p : S → ℂ := fun v => L v.val
    have distP (u v : S) : dist (p u) (p v) = dist u.val v.val := L.dist_map _ _
    let dart : H.Dart := ⟨(a,b),ne,far⟩
    apply strict_mixed_bound G H p (distance_connected S ⟨a,a.property⟩ connected) size
      _ _ _ _ _ dart
    · change 2 ≤ dist (p a) (p b)
      rwa [distP,far]
    · rintro ⟨x,y,z,h₁,h₂,h₃⟩
      exact free ⟨x,x.property,y,y.property,z,z.property,h₁.2,h₂.2,(dist_comm _ _).trans h₃.2⟩
    · intro x y
      rw [distP]
      refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
      intro he
      simp [he] at h
    · intro x y h
      rw [distP]
      exact sep x x.property y y.property (fun e => h (Subtype.ext e))
    · intro x y z hy hz
      by_contra h
      exact matchD ⟨x,x.property,y,y.property,z,z.property,fun e => h (Subtype.ext e),hy.2,hz.2⟩
    · intro x y h u
      rw [distP,distP,h.2]
      exact dist_le_diam_of_mem S.finite_toSet.isBounded u.property y.property
  · have dis : Disjoint G.edgeFinset H.edgeFinset := by
      apply disjoint_left.mpr
      intro e he hf
      induction e using Sym2.inductionOn with
      | _ x y =>
        rw [SimpleGraph.mem_edgeFinset] at he hf
        have h : (1 : ℝ) = diam (S : Set Plane) := he.2.symm.trans hf.2
        linarith
    have bound := (G ⊔ H).card_edgeFinset_le_card_choose_two
    rw [SimpleGraph.edgeFinset_sup, card_union_of_disjoint dis] at bound
    have low : 1 < Fintype.card S := Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨a,b,ne⟩⟩
    have cases : Fintype.card S = 2 ∨ Fintype.card S = 3 := by omega
    rcases cases with h | h <;> rw [h] at bound ⊢ <;> norm_num [Nat.choose] at bound <;> omega

end Erdos99Local

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1.H2 := by
  exact Erdos99Local.finite_mixed_bound
