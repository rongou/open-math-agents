import OMAStatements.S_mo_316000
import Mathlib

-- Problem: mo-316000
-- Upstream: https://mathoverflow.net/questions/316000
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_316000
open OMA.S_mo_316000

noncomputable def rk {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : A →ₗ[ℚ] B) : ℕ :=
  Module.finrank ℚ (LinearMap.range f)

theorem exdim {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup C] [Module ℚ C] {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C}
    (h : IsExactAt f g) : rk f + rk g = Module.finrank ℚ B := by
  have q := g.finrank_range_add_finrank_ker
  unfold IsExactAt at h
  unfold rk
  rw [h]
  omega

theorem rkinj {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {f : A →ₗ[ℚ] B}
    (h : Function.Injective f) : rk f = Module.finrank ℚ A :=
  LinearMap.finrank_range_of_inj h

theorem rksurj {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {f : A →ₗ[ℚ] B}
    (h : Function.Surjective f) : rk f = Module.finrank ℚ B := by
  unfold rk
  rw [LinearMap.range_eq_top.mpr h, finrank_top]

theorem rkdom {A B : Type} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : A →ₗ[ℚ] B) :
    rk f ≤ Module.finrank ℚ A := LinearMap.finrank_range_le f

theorem rktgt {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B] (f : A →ₗ[ℚ] B) :
    rk f ≤ Module.finrank ℚ B := Submodule.finrank_le _

theorem rkzero {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B] {f : A →ₗ[ℚ] B} :
    rk f = 0 ↔ f = 0 := by
  unfold rk
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

theorem dimbij {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {f : A →ₗ[ℚ] B}
    (h : Function.Bijective f) : Module.finrank ℚ A = Module.finrank ℚ B :=
  (rkinj h.1).symm.trans (rksurj h.2)

theorem gbase {X L : GradedRatSpace} (G : GysinData X L) (k : ℕ) :
    rk (G.euler k) + rk (G.pullback (k+2)) = betti X (k+2) :=
  exdim (G.exact_at_base k)

theorem glink {X L : GradedRatSpace} (G : GysinData X L) (k : ℕ) :
    rk (G.pullback (k+1)) + rk (G.gysin k) = betti L (k+1) :=
  exdim (G.exact_at_link k)

theorem ggys {X L : GradedRatSpace} (G : GysinData X L) (k : ℕ) :
    rk (G.gysin k) + rk (G.euler k) = betti X k :=
  exdim (G.exact_at_gysin k)

theorem mvdim {U V L Y : GradedRatSpace} (M : MayerVietorisData U V L Y) (k : ℕ) :
    rk (M.resY k) + rk (mvDiff (M.resU k) (M.resV k)) = betti U k + betti V k := by
  have q := exdim (M.exact_at_sum k)
  simpa only [Module.finrank_prod, betti] using q

theorem mvlink {U V L Y : GradedRatSpace} (M : MayerVietorisData U V L Y) (k : ℕ) :
    rk (mvDiff (M.resU k) (M.resV k)) + rk (M.delta k) = betti L k :=
  exdim (M.exact_at_link k)

theorem mvy {U V L Y : GradedRatSpace} (M : MayerVietorisData U V L Y) (k : ℕ) :
    rk (M.delta k) + rk (M.resY (k+1)) = betti Y (k+1) :=
  exdim (M.exact_at_Y k)

theorem diff_surj {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (f : A →ₗ[ℚ] C) (g : B →ₗ[ℚ] C) (h : Function.Surjective f) :
    Function.Surjective (mvDiff f g) := by
  intro z
  obtain ⟨a, ha⟩ := h z
  exact ⟨(a, 0), by simpa [mvDiff] using ha⟩

theorem diff_zero {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (f : A →ₗ[ℚ] C) (g : B →ₗ[ℚ] C) (h : f = 0) :
    rk (mvDiff f g) = rk g := by
  subst f
  have eq : (mvDiff (0 : A →ₗ[ℚ] C) g).range = g.range := by
    ext z
    change (∃ x : A × B, mvDiff 0 g x = z) ↔ (∃ y : B, g y = z)
    constructor
    · rintro ⟨⟨a,b⟩,hab⟩
      exact ⟨-b, by simpa [mvDiff] using hab⟩
    · rintro ⟨b,hb⟩
      exact ⟨(0,-b), by simpa [mvDiff] using hb⟩
  unfold rk
  rw [eq]

theorem truncation (t : ℕ) {X L U Y : GradedRatSpace}
    (G : GysinData X L) (M : MayerVietorisData U X L Y)
    (hv : M.resV = G.pullback)
    (hl : ∀ k, k ≤ t → Function.Bijective (M.resU k))
    (hh : ∀ k, t + 1 ≤ k → betti U k = 0) :
    (∀ k, k ≤ t → betti Y k = betti X k) ∧
    betti Y (t+1) + rk (G.pullback (t+1)) = betti X (t+1) ∧
    (∀ k, t+2 ≤ k → betti Y k = betti X (k-2)) := by
  have low (k : ℕ) (hk : k ≤ t) :
      rk (M.resY k) = betti X k ∧ rk (M.delta k) = 0 := by
    have a := mvdim M k
    have b := mvlink M k
    have c : rk (mvDiff (M.resU k) (M.resV k)) = betti L k :=
      rksurj (diff_surj _ _ (hl k hk).2)
    have d : betti U k = betti L k := dimbij (hl k hk)
    omega
  have high (k : ℕ) (hk : t+1 ≤ k) :
      rk (M.resY k) + rk (G.pullback k) = betti X k ∧
      rk (M.delta k) + rk (G.pullback k) = betti L k := by
    have a := mvdim M k
    have b := mvlink M k
    have d := hh k hk
    have q : rk (M.resU k) ≤ betti U k := rkdom _
    have z : M.resU k = 0 := rkzero.mp (by omega)
    have c := diff_zero _ (M.resV k) z
    rw [hv] at a b c
    constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero =>
      have a := (low 0 hk).1
      have b : rk (M.resY 0) = betti Y 0 := rkinj M.resY_zero_injective
      omega
    | succ k =>
      have a := (low (k+1) hk).1
      have b := (low k (by omega)).2
      have c := mvy M k
      omega
  · have a := (low t le_rfl).2
    have b := (high (t+1) le_rfl).1
    have c := mvy M t
    omega
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j+2 := ⟨k-2, by omega⟩
    have a := (high (j+1) (by omega)).2
    have b := (high (j+2) (by omega)).1
    have c := mvy M (j+1)
    change rk (M.delta (j+1)) + rk (M.resY (j+2)) = betti Y (j+2) at c
    have d := gbase G j
    have e := glink G j
    have f := ggys G j
    have eq : j + 2 - 2 = j := by omega
    rw [eq]
    omega

theorem generalOrd {X L U Y : GradedRatSpace}
    (G : GysinData X L) (M : MayerVietorisData U X L Y)
    (hv : M.resV = G.pullback) (h : IsContractibleLocalCohomology U L M.resU) :
    betti Y 0 = betti X 0 ∧ betti Y 1 = 0 ∧
    ∀ k, 2 ≤ k → betti Y k = betti X (k-2) := by
  have h0 : ∀ k, k ≤ 0 → Function.Bijective (M.resU k) := by
    intro k hk
    have : k = 0 := by omega
    subst k
    exact h.1
  obtain ⟨a,b,c⟩ := truncation 0 G M hv h0 h.2
  have d : rk (G.pullback 1) = betti X 1 := rkinj G.pullback_one_injective
  change betti Y 1 + rk (G.pullback 1) = betti X 1 at b
  exact ⟨a 0 le_rfl, by omega, c⟩

theorem generalIH (m : ℕ) {X L U Y : GradedRatSpace}
    (G : GysinData X L) (M : MayerVietorisData U X L Y)
    (hm : 1 ≤ m) (hv : M.resV = G.pullback)
    (h : IsMiddlePerversityLocalCohomology m U L M.resU) :
    (∀ k, k ≤ m → betti Y k = betti X k) ∧
    betti Y (m+1) = rk (G.euler (m-1)) ∧
    (∀ k, m+2 ≤ k → betti Y k = betti X (k-2)) ∧
    (SatisfiesPoincareDuality X (2*m) → SatisfiesPoincareDuality Y (2*m+2)) := by
  obtain ⟨a,b,c⟩ := truncation m G M hv h.1 h.2
  have j := gbase G (m-1)
  have eq : m-1+2 = m+1 := by omega
  have q := congrArg (fun k => rk (G.pullback k)) eq
  have q' := congrArg (betti X) eq
  refine ⟨a, by omega, c, ?_⟩
  intro pd
  constructor
  · intro k hk
    rcases lt_trichotomy k (m+1) with hlt | heq | hgt
    · rw [a k (by omega), c (2*m+2-k) (by omega)]
      rw [show 2*m+2-k-2 = 2*m-k by omega]
      exact pd.1 k (by omega)
    · rw [heq, show 2*m+2-(m+1) = m+1 by omega]
    · rw [c k (by omega), a (2*m+2-k) (by omega)]
      rw [pd.1 (k-2) (by omega), show 2*m-(k-2) = 2*m+2-k by omega]
  · intro k hk
    rw [c k (by omega), pd.2 _ (by omega)]

end OMA.Aux_mo_316000

namespace OMA.Aux_mo_316000
open OMA.S_mo_316000

theorem inj_of_rk {A B : Type} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] {f : A →ₗ[ℚ] B}
    (h : rk f = Module.finrank ℚ A) : Function.Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have q := f.finrank_range_add_finrank_ker
  unfold rk at h
  omega

theorem surj_of_rk {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B] {f : A →ₗ[ℚ] B}
    (h : rk f = Module.finrank ℚ B) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top]
  exact h.ge

theorem curveLink (g : ℕ) {C L : GradedRatSpace} (G : GysinData C L)
    (hc : IsSmoothCurveCohomology C g) (hne : G.euler 0 ≠ 0) :
      Function.Bijective (G.euler 0) ∧
      Function.Bijective (G.pullback 1) ∧ G.pullback 2 = 0 ∧
      betti L 0 = 1 ∧ betti L 1 = 2*g ∧ betti L 2 = 2*g ∧ betti L 3 = 1 ∧
      (∀ k, 4 ≤ k → betti L k = 0) := by
  obtain ⟨c0,c1,c2,cz⟩ := hc
  have ne : rk (G.euler 0) ≠ 0 := fun h => hne (rkzero.mp h)
  have le : rk (G.euler 0) ≤ betti C 0 := rkdom _
  have e0 : rk (G.euler 0) = 1 := by omega
  have e0bij : Function.Bijective (G.euler 0) := by
    exact ⟨inj_of_rk (e0.trans c0.symm), surj_of_rk (e0.trans c2.symm)⟩
  have p1 : rk (G.pullback 1) = betti C 1 := rkinj G.pullback_one_injective
  have a0 := gbase G 0
  have b0 := glink G 0
  have d0 := ggys G 0
  change rk (G.euler 0) + rk (G.pullback 2) = betti C 2 at a0
  change rk (G.pullback 1) + rk (G.gysin 0) = betti L 1 at b0
  have p2 : rk (G.pullback 2) = 0 := by omega
  have l1 : betti L 1 = 2*g := by omega
  have p1bij : Function.Bijective (G.pullback 1) :=
    ⟨G.pullback_one_injective, surj_of_rk (by change rk (G.pullback 1) = betti L 1; omega)⟩
  have l0 : betti L 0 = 1 := (dimbij G.pullback_zero_bijective).symm.trans c0
  have ez (k : ℕ) (hk : 1 ≤ k) : rk (G.euler k) = 0 := by
    have h : rk (G.euler k) ≤ betti C (k+2) := rktgt _
    rw [cz _ (by omega)] at h
    omega
  have pz (k : ℕ) (hk : 3 ≤ k) : rk (G.pullback k) = 0 := by
    have h : rk (G.pullback k) ≤ betti C k := rkdom _
    rw [cz _ hk] at h
    omega
  have l2 : betti L 2 = 2*g := by
    have a := ggys G 1
    have b := glink G 1
    change rk (G.pullback 2) + rk (G.gysin 1) = betti L 2 at b
    have c := ez 1 le_rfl
    omega
  have l3 : betti L 3 = 1 := by
    have a := ggys G 2
    have b := glink G 2
    change rk (G.pullback 3) + rk (G.gysin 2) = betti L 3 at b
    have c := ez 2 (by omega)
    have d := pz 3 le_rfl
    omega
  refine ⟨e0bij, p1bij, rkzero.mp p2, l0, l1, l2, l3, ?_⟩
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = j+1 := ⟨k-1, by omega⟩
  have a := ggys G j
  have b := glink G j
  have c := cz j (by omega)
  have d := pz (j+1) (by omega)
  omega

theorem curveOrd (g : ℕ) {C L U Y : GradedRatSpace} (G : GysinData C L)
    (M : MayerVietorisData U C L Y) (hc : IsSmoothCurveCohomology C g)
    (hv : M.resV = G.pullback) (h : IsContractibleLocalCohomology U L M.resU) :
      betti Y 0 = 1 ∧ betti Y 1 = 0 ∧ betti Y 2 = 1 ∧
      betti Y 3 = 2*g ∧ betti Y 4 = 1 ∧ (∀ k, 5 ≤ k → betti Y k = 0) ∧
      (SatisfiesPoincareDuality Y 4 ↔ g = 0) := by
  obtain ⟨c0,c1,c2,cz⟩ := hc
  obtain ⟨a,b,c⟩ := generalOrd G M hv h
  have y0 : betti Y 0 = 1 := a.trans c0
  have y2 : betti Y 2 = 1 := (c 2 le_rfl).trans c0
  have y3 : betti Y 3 = 2*g := (c 3 (by omega)).trans c1
  have y4 : betti Y 4 = 1 := (c 4 (by omega)).trans c2
  have yz : ∀ k, 5 ≤ k → betti Y k = 0 := by
    intro k hk
    rw [c k (by omega), cz _ (by omega)]
  refine ⟨y0,b,y2,y3,y4,yz,?_⟩
  constructor
  · intro pd
    have p := pd.1 1 (by omega)
    change betti Y 1 = betti Y 3 at p
    omega
  · intro hg
    refine ⟨?_, fun k hk => yz k (by omega)⟩
    intro k hk
    interval_cases k <;> simp [y0,b,y2,y3,y4,hg]

theorem curveIH (g : ℕ) {C L U Y : GradedRatSpace} (G : GysinData C L)
    (M : MayerVietorisData U C L Y) (hc : IsSmoothCurveCohomology C g)
    (hne : G.euler 0 ≠ 0) (hv : M.resV = G.pullback)
    (h : IsMiddlePerversityLocalCohomology 1 U L M.resU) :
      betti Y 0 = 1 ∧ betti Y 1 = 2*g ∧ betti Y 2 = 1 ∧
      betti Y 3 = 2*g ∧ betti Y 4 = 1 ∧ (∀ k, 5 ≤ k → betti Y k = 0) ∧
      SatisfiesPoincareDuality Y 4 := by
  obtain ⟨eb,-,-,-,-,-,-,-⟩ := curveLink g G hc hne
  obtain ⟨c0,c1,c2,cz⟩ := hc
  obtain ⟨a,b,c,d⟩ := generalIH 1 G M le_rfl hv h
  have y0 : betti Y 0 = 1 := (a 0 (by omega)).trans c0
  have y1 : betti Y 1 = 2*g := (a 1 le_rfl).trans c1
  have y2 : betti Y 2 = 1 := b.trans ((rkinj eb.1).trans c0)
  have y3 : betti Y 3 = 2*g := (c 3 le_rfl).trans c1
  have y4 : betti Y 4 = 1 := (c 4 (by omega)).trans c2
  have yz : ∀ k, 5 ≤ k → betti Y k = 0 := by
    intro k hk
    rw [c k (by omega), cz _ (by omega)]
  refine ⟨y0,y1,y2,y3,y4,yz,d ?_⟩
  refine ⟨?_, fun k hk => cz k (by omega)⟩
  intro k hk
  change k ≤ 2 at hk
  change betti C k = betti C (2-k)
  interval_cases k <;> simp [c0,c1,c2]

end OMA.Aux_mo_316000

namespace OMA.Aux_mo_316000
open OMA.S_mo_316000

abbrev vec (n : ℕ) := Fin n → ℚ

noncomputable def graded (d : ℕ → ℕ) : GradedRatSpace where
  space k := vec (d k)
  addCommGroup _ := inferInstance
  moduleRat _ := inferInstance
  finiteDim _ := inferInstance

theorem betti_graded (d : ℕ → ℕ) (k : ℕ) : betti (graded d) k = d k := by
  change Module.finrank ℚ (vec (d k)) = d k
  simp [vec]

def cdim (g : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2*g
  | 2 => 1
  | _+3 => 0

def ldim (g : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2*g
  | 2 => 2*g
  | 3 => 1
  | _+4 => 0

noncomputable abbrev curveC (g : ℕ) := graded (cdim g)
noncomputable abbrev curveL (g : ℕ) := graded (ldim g)

noncomputable def eulerC (g : ℕ) (k : ℕ) :
    (curveC g).space k →ₗ[ℚ] (curveC g).space (k+2) := by
  cases k with
  | zero => exact LinearMap.id
  | succ k => exact 0

noncomputable def pullC (g : ℕ) (k : ℕ) :
    (curveC g).space k →ₗ[ℚ] (curveL g).space k := by
  rcases k with _|_|k
  · exact LinearMap.id
  · exact LinearMap.id
  · exact 0

noncomputable def gysC (g : ℕ) (k : ℕ) :
    (curveL g).space (k+1) →ₗ[ℚ] (curveC g).space k := by
  rcases k with _|_|_|k
  · exact 0
  · exact LinearMap.id
  · exact LinearMap.id
  · exact 0

theorem exactIdZero {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] :
    IsExactAt (LinearMap.id : A →ₗ[ℚ] A) (0 : A →ₗ[ℚ] B) := by
  unfold IsExactAt
  rw [LinearMap.range_id, LinearMap.ker_zero]

theorem exactZeroId {A B : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] :
    IsExactAt (0 : A →ₗ[ℚ] B) (LinearMap.id : B →ₗ[ℚ] B) := by
  unfold IsExactAt
  rw [LinearMap.range_zero, LinearMap.ker_id]

theorem exactTriv {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [Subsingleton B]
    [AddCommGroup C] [Module ℚ C] (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) :
    IsExactAt f g := Subsingleton.elim _ _

noncomputable def gysinC (g : ℕ) : GysinData (curveC g) (curveL g) where
  pullback := pullC g
  gysin := gysC g
  euler := eulerC g
  pullback_zero_bijective := by
    change Function.Bijective (fun x : vec 1 => x)
    exact Function.bijective_id
  pullback_one_injective := by
    change Function.Injective (fun x : vec (2*g) => x)
    exact Function.injective_id
  exact_at_base := by
    intro k
    cases k with
    | zero => exact exactIdZero
    | succ k =>
      have : Subsingleton ((curveC g).space (k+1+2)) := by
        change Subsingleton (vec 0)
        infer_instance
      exact exactTriv _ _
  exact_at_link := by
    intro k
    rcases k with _|_|_|k
    · exact exactIdZero
    · exact exactZeroId
    · exact exactZeroId
    · have : Subsingleton ((curveL g).space (k+1+1+1+1)) := by
        change Subsingleton (vec 0)
        infer_instance
      exact exactTriv _ _
  exact_at_gysin := by
    intro k
    rcases k with _|_|_|k
    · exact exactZeroId
    · exact exactIdZero
    · exact exactIdZero
    · have : Subsingleton ((curveC g).space (k+1+1+1)) := by
        change Subsingleton (vec 0)
        infer_instance
      exact exactTriv _ _

theorem ccoh (g : ℕ) : IsSmoothCurveCohomology (curveC g) g := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [betti_graded]; rfl
  · rw [betti_graded]; rfl
  · rw [betti_graded]; rfl
  · intro k hk
    rw [betti_graded]
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = j+3 := ⟨k-3, by omega⟩
    rfl

theorem eulerC_nonzero (g : ℕ) : (gysinC g).euler 0 ≠ 0 := by
  intro h
  have q := LinearMap.congr_fun h (fun _ : Fin 1 => (1 : ℚ))
  have q' := congrFun q (0 : Fin 1)
  change (1 : ℚ) = 0 at q'
  norm_num at q'

def udim (g t : ℕ) (k : ℕ) : ℕ := if k ≤ t then ldim g k else 0

noncomputable abbrev localU (g t : ℕ) := graded (udim g t)

noncomputable def localResVec (g t k : ℕ) :
    vec (udim g t k) →ₗ[ℚ] vec (ldim g k) := by
  by_cases h : k ≤ t
  · exact LinearMap.pi fun i => LinearMap.proj (i := Fin.cast (by simp [udim,h]) i)
  · exact 0

noncomputable def localRes (g t k : ℕ) :
    (localU g t).space k →ₗ[ℚ] (curveL g).space k := localResVec g t k

theorem localRes_bij (g t k : ℕ) (h : k ≤ t) : Function.Bijective (localRes g t k) := by
  change Function.Bijective (localResVec g t k)
  unfold localResVec
  rw [dif_pos h]
  constructor
  · intro a b hab
    funext i
    have q := congrFun hab (Fin.cast (by simp [udim,h]) i)
    simpa [LinearMap.pi_apply] using q
  · intro b
    refine ⟨fun i => b (Fin.cast (by simp [udim,h]) i), ?_⟩
    funext i
    simp [LinearMap.pi_apply]

theorem localU_zero (g t k : ℕ) (h : t+1 ≤ k) : betti (localU g t) k = 0 := by
  rw [betti_graded]
  simp [udim, show ¬ k ≤ t by omega]

end OMA.Aux_mo_316000

namespace OMA.Aux_mo_316000
open OMA.S_mo_316000

def ySpace {U V L : GradedRatSpace}
    (D : ∀ k, U.space k × V.space k →ₗ[ℚ] L.space k) : ℕ → Type
  | 0 => (D 0).ker
  | k+1 => (L.space k ⧸ (D k).range) × (D (k+1)).ker

noncomputable def makeY {U V L : GradedRatSpace}
    (D : ∀ k, U.space k × V.space k →ₗ[ℚ] L.space k) : GradedRatSpace where
  space := ySpace D
  addCommGroup := by
    intro k
    cases k with
    | zero => exact inferInstanceAs (AddCommGroup ↥(D 0).ker)
    | succ k => exact inferInstanceAs
        (AddCommGroup ((L.space k ⧸ (D k).range) × (D (k+1)).ker))
  moduleRat := by
    intro k
    cases k with
    | zero => exact inferInstanceAs (Module ℚ ↥(D 0).ker)
    | succ k => exact inferInstanceAs
        (Module ℚ ((L.space k ⧸ (D k).range) × (D (k+1)).ker))
  finiteDim := by
    intro k
    cases k with
    | zero => exact inferInstanceAs (FiniteDimensional ℚ ↥(D 0).ker)
    | succ k => exact inferInstanceAs
        (FiniteDimensional ℚ ((L.space k ⧸ (D k).range) × (D (k+1)).ker))

noncomputable def makeRes {U V L : GradedRatSpace}
    (D : ∀ k, U.space k × V.space k →ₗ[ℚ] L.space k) (k : ℕ) :
    (makeY D).space k →ₗ[ℚ] U.space k × V.space k := by
  cases k with
  | zero => exact (D 0).ker.subtype
  | succ k => exact (D (k+1)).ker.subtype.comp (LinearMap.snd ℚ _ _)

noncomputable def makeDelta {U V L : GradedRatSpace}
    (D : ∀ k, U.space k × V.space k →ₗ[ℚ] L.space k) (k : ℕ) :
    L.space k →ₗ[ℚ] (makeY D).space (k+1) :=
  (LinearMap.inl ℚ (L.space k ⧸ (D k).range) (D (k+1)).ker).comp (D k).range.mkQ

theorem makeRes_exact {U V L : GradedRatSpace}
    (D : ∀ k, U.space k × V.space k →ₗ[ℚ] L.space k) (k : ℕ) :
    IsExactAt (makeRes D k) (D k) := by
  cases k with
  | zero =>
    change (D 0).ker.subtype.range = (D 0).ker
    exact Submodule.range_subtype _
  | succ k =>
    change ((D (k+1)).ker.subtype.comp (LinearMap.snd ℚ (L.space k ⧸ (D k).range)
      (D (k+1)).ker)).range = (D (k+1)).ker
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr LinearMap.snd_surjective,
      Submodule.map_top, Submodule.range_subtype]

theorem makeDelta_exact {U V L : GradedRatSpace}
    (D : ∀ k, U.space k × V.space k →ₗ[ℚ] L.space k) (k : ℕ) :
    IsExactAt (D k) (makeDelta D k) := by
  change (D k).range = ((LinearMap.inl ℚ (L.space k ⧸ (D k).range)
    (D (k+1)).ker).comp (D k).range.mkQ).ker
  rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr LinearMap.inl_injective,
    Submodule.comap_bot, Submodule.ker_mkQ]

theorem makeY_exact {U V L : GradedRatSpace}
    (D : ∀ k, U.space k × V.space k →ₗ[ℚ] L.space k) (k : ℕ) :
    IsExactAt (makeDelta D k) (makeRes D (k+1)) := by
  change ((LinearMap.inl ℚ (L.space k ⧸ (D k).range) (D (k+1)).ker).comp
    (D k).range.mkQ).range = ((D (k+1)).ker.subtype.comp
      (LinearMap.snd ℚ (L.space k ⧸ (D k).range) (D (k+1)).ker)).ker
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _),
    Submodule.map_top, LinearMap.range_inl, LinearMap.ker_comp,
    LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _), Submodule.comap_bot]

noncomputable def makeMV {U V L : GradedRatSpace}
    (f : ∀ k, U.space k →ₗ[ℚ] L.space k)
    (g : ∀ k, V.space k →ₗ[ℚ] L.space k) :
    MayerVietorisData U V L (makeY (fun k => mvDiff (f k) (g k))) := by
  let D := fun k => mvDiff (f k) (g k)
  exact {
    resU := f
    resV := g
    resY := makeRes D
    delta := makeDelta D
    resY_zero_injective := by
      change Function.Injective (D 0).ker.subtype
      exact Submodule.subtype_injective _
    exact_at_sum := makeRes_exact D
    exact_at_link := makeDelta_exact D
    exact_at_Y := makeY_exact D }

theorem realize (g : ℕ) : ∃ (HC HL HU HY IHU IHY : GradedRatSpace)
      (gysin : GysinData HC HL)
      (mvOrd : MayerVietorisData HU HC HL HY)
      (mvIH : MayerVietorisData IHU HC HL IHY),
      IsSmoothCurveCohomology HC g ∧
      gysin.euler 0 ≠ 0 ∧
      mvOrd.resV = gysin.pullback ∧
      IsContractibleLocalCohomology HU HL mvOrd.resU ∧
      mvIH.resV = gysin.pullback ∧
      IsMiddlePerversityLocalCohomology 1 IHU HL mvIH.resU := by
  refine ⟨curveC g, curveL g, localU g 0, _, localU g 1, _, gysinC g,
    makeMV (localRes g 0) (pullC g), makeMV (localRes g 1) (pullC g),
    ccoh g, eulerC_nonzero g, rfl, ?_, rfl, ?_⟩
  · exact ⟨localRes_bij g 0 0 le_rfl, fun k hk => localU_zero g 0 k hk⟩
  · exact ⟨fun k hk => localRes_bij g 1 k hk, fun k hk => localU_zero g 1 k hk⟩

end OMA.Aux_mo_316000

theorem OMA.solution : type_of% @OMA.S_mo_316000.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g C L G hc he
    exact OMA.Aux_mo_316000.curveLink g G hc he
  · intro g C L U Y G M hc _ hv hu
    exact OMA.Aux_mo_316000.curveOrd g G M hc hv hu
  · intro g C L U Y G M hc he hv hu
    exact OMA.Aux_mo_316000.curveIH g G M hc he hv hu
  · intro X L U Y G M hv hu
    exact OMA.Aux_mo_316000.generalOrd G M hv hu
  · intro m X L U Y G M hm hv hu
    exact OMA.Aux_mo_316000.generalIH m G M hm hv hu
  · exact OMA.Aux_mo_316000.realize
