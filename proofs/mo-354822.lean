import OMAStatements.S_mo_354822

/- The crux is triviality of every abelian character of the rational symplectic group.
   For every field F with Infinite F and NeZero (2 : F), every n : ℕ,
   every commutative group C, every χ : Symplectic F n →* C,
   and every g : Symplectic F n, one has χ g = 1. -/

open OMA.S_mo_354822

open Matrix
open scoped Matrix

section SymplecticCharacters

variable {F : Type*} [Field F] {n : ℕ}

private abbrev SpVector (F : Type*) (n : ℕ) := Sum (Fin n) (Fin n) → F

private def spPair (x y : SpVector F n) : F :=
  (x ᵥ* J (Fin n) F) ⬝ᵥ y

private theorem spPair_add_left (x y z : SpVector F n) :
    spPair (x + y) z = spPair x z + spPair y z := by
  simp only [spPair, add_vecMul, add_dotProduct]

private theorem spPair_add_right (x y z : SpVector F n) :
    spPair x (y + z) = spPair x y + spPair x z := by
  simp only [spPair, dotProduct_add]

private theorem spPair_sub_left (x y z : SpVector F n) :
    spPair (x - y) z = spPair x z - spPair y z := by
  simp only [spPair, sub_vecMul, sub_dotProduct]

private theorem spPair_smul_left (c : F) (x y : SpVector F n) :
    spPair (c • x) y = c * spPair x y := by
  simp only [spPair, smul_vecMul, smul_dotProduct, smul_eq_mul]

private theorem spPair_smul_right (c : F) (x y : SpVector F n) :
    spPair x (c • y) = c * spPair x y := by
  simp only [spPair, dotProduct_smul, smul_eq_mul]

private theorem spPair_skew (x y : SpVector F n) :
    spPair x y = -spPair y x := by
  rw [spPair, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct,
    dotProduct_comm, dotProduct_mulVec]
  rfl

private theorem spPair_self [NeZero (2 : F)] (x : SpVector F n) : spPair x x = 0 := by
  have h := spPair_skew x x
  have hsum : (2 : F) * spPair x x = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact h
  exact (mul_eq_zero.mp hsum).resolve_left (NeZero.ne _)

private theorem spPair_matrix (A : Matrix (Sum (Fin n) (Fin n)) (Sum (Fin n) (Fin n)) F)
    (x y : SpVector F n) :
    spPair (A *ᵥ x) (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * J (Fin n) F * A) *ᵥ y) := by
  rw [spPair, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Aᵀ, vecMul_transpose]

private def spAct (g : symplecticGroup (Fin n) F) (x : SpVector F n) : SpVector F n :=
  g.val *ᵥ x

private theorem spAct_one (x : SpVector F n) :
    spAct (1 : symplecticGroup (Fin n) F) x = x := one_mulVec _

private theorem spAct_mul (g h : symplecticGroup (Fin n) F) (x : SpVector F n) :
    spAct (g * h) x = spAct g (spAct h x) := (mulVec_mulVec _ _ _).symm

private theorem spAct_smul (g : symplecticGroup (Fin n) F) (c : F) (x : SpVector F n) :
    spAct g (c • x) = c • spAct g x := mulVec_smul _ _ _

private theorem spAct_add (g : symplecticGroup (Fin n) F) (x y : SpVector F n) :
    spAct g (x + y) = spAct g x + spAct g y := mulVec_add _ _ _

private theorem spAct_ext {g h : symplecticGroup (Fin n) F}
    (he : ∀ x, spAct g x = spAct h x) : g = h :=
  Subtype.ext (Matrix.mulVec_injective (funext he))

private theorem spAct_pair (g : symplecticGroup (Fin n) F) (x y : SpVector F n) :
    spPair (spAct g x) (spAct g y) = spPair x y := by
  unfold spAct
  rw [spPair_matrix, SymplecticGroup.mem_iff'.mp g.property, dotProduct_mulVec]
  rfl

private def spTransvection [NeZero (2 : F)] (v : SpVector F n) (c : F) :
    symplecticGroup (Fin n) F := by
  let A := (1 : Matrix _ _ F) + c • vecMulVec v (v ᵥ* J (Fin n) F)
  have hA (x : SpVector F n) : A *ᵥ x = x + (c * spPair v x) • v := by
    simp only [A, add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    rfl
  refine ⟨A, SymplecticGroup.mem_iff'.mpr ?_⟩
  have hp (x y : SpVector F n) : spPair (A *ᵥ x) (A *ᵥ y) = spPair x y := by
    rw [hA, hA]
    simp only [spPair_add_left, spPair_add_right, spPair_smul_left, spPair_smul_right,
      spPair_self, spPair_skew x v]
    ring
  apply Matrix.mulVec_injective
  funext y i
  have h := hp (Pi.single i 1) y
  rw [spPair_matrix, spPair, ← dotProduct_mulVec] at h
  simpa only [single_dotProduct, one_mul] using h

private theorem spAct_transvection [NeZero (2 : F)] (v : SpVector F n) (c : F)
    (x : SpVector F n) : spAct (spTransvection v c) x = x + (c * spPair v x) • v := by
  unfold spAct spTransvection
  simp only [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rfl

private theorem spTransvection_add [NeZero (2 : F)] (v : SpVector F n) (c d : F) :
    spTransvection v (c + d) = spTransvection v c * spTransvection v d := by
  apply spAct_ext
  intro x
  simp only [spAct_mul, spAct_transvection, spPair_add_right, spPair_smul_right,
    spPair_self, mul_zero, add_zero, add_mul, add_smul, add_assoc, add_comm, add_left_comm]

private theorem spTransvection_intertwine [NeZero (2 : F)]
    (g : symplecticGroup (Fin n) F) (v : SpVector F n) (c : F) :
    g * spTransvection v c = spTransvection (spAct g v) c * g := by
  apply spAct_ext
  intro x
  simp only [spAct_mul, spAct_transvection, spAct_add, spAct_smul, spAct_pair]

private theorem spTransvection_scale [NeZero (2 : F)] (v : SpVector F n) (a c : F) :
    spTransvection (a • v) c = spTransvection v (a ^ 2 * c) := by
  apply spAct_ext
  intro x
  simp only [spAct_transvection, spPair_smul_left, smul_smul]
  congr 2
  ring

private def spE (i : Fin n) : SpVector F n := Pi.single (Sum.inr i) 1
private def spF (i : Fin n) : SpVector F n := Pi.single (Sum.inl i) 1

private theorem spPair_e (x : SpVector F n) (i : Fin n) :
    spPair (spE i) x = x (Sum.inl i) := by
  rw [spPair, ← dotProduct_mulVec, spE, single_dotProduct, one_mul, J, fromBlocks_mulVec]
  simp

private theorem spPair_f (x : SpVector F n) (i : Fin n) :
    spPair (spF i) x = -x (Sum.inr i) := by
  rw [spPair, ← dotProduct_mulVec, spF, single_dotProduct, one_mul, J, fromBlocks_mulVec]
  simp [neg_mulVec]

private def spOrthogonal (s : Set (SpVector F n)) (x : SpVector F n) : Prop :=
  ∀ u ∈ s, spPair x u = 0

-- Subtracting two vectors with equal pairings gives a transvection direction
-- orthogonal to every vector that must stay fixed.
private theorem spMove_of_pair_ne [NeZero (2 : F)] {x y : SpVector F n}
    {s : Set (SpVector F n)} (hfixed : ∀ u ∈ s, spPair y u = spPair x u)
    (h : spPair y x ≠ 0) :
    spAct (spTransvection (y - x) (spPair y x)⁻¹) x = y ∧
    ∀ u ∈ s, spAct (spTransvection (y - x) (spPair y x)⁻¹) u = u := by
  constructor
  · rw [spAct_transvection, spPair_sub_left, spPair_self, sub_zero, inv_mul_cancel₀ h, one_smul]
    rw [add_comm, sub_add_cancel]
  · intro u hu
    rw [spAct_transvection, spPair_sub_left, hfixed u hu, sub_self, mul_zero, zero_smul,
      add_zero]

private theorem spMove [NeZero (2 : F)] (H : Subgroup (symplecticGroup (Fin n) F))
    (hT : ∀ v c, spTransvection v c ∈ H) {s : Set (SpVector F n)}
    {x y a b : SpVector F n} (hx : spOrthogonal s x) (hy : spOrthogonal s y)
    (ha : spOrthogonal s a) (hb : spOrthogonal s b)
    (hax : spPair a x ≠ 0) (hby : spPair b y ≠ 0) :
    ∃ k ∈ H, spAct k x = y ∧ ∀ u ∈ s, spAct k u = u := by
  have bridge : ∃ z, spOrthogonal s z ∧ spPair z x ≠ 0 ∧ spPair z y ≠ 0 := by
    by_cases hay : spPair a y = 0
    · by_cases hbx : spPair b x = 0
      · refine ⟨a + b, fun u hu => ?_, ?_, ?_⟩
        · rw [spPair_add_left, ha u hu, hb u hu, add_zero]
        · simpa only [spPair_add_left, hbx, add_zero] using hax
        · simpa only [spPair_add_left, hay, zero_add] using hby
      · exact ⟨b, hb, hbx, hby⟩
    · exact ⟨a, ha, hax, hay⟩
  obtain ⟨z, hz, hzx, hzy⟩ := bridge
  have hyz : spPair y z ≠ 0 := by rwa [spPair_skew y z, neg_ne_zero]
  obtain ⟨h₁, hfix₁⟩ := spMove_of_pair_ne (fun u hu => (hz u hu).trans (hx u hu).symm) hzx
  obtain ⟨h₂, hfix₂⟩ := spMove_of_pair_ne (fun u hu => (hy u hu).trans (hz u hu).symm) hyz
  refine ⟨spTransvection (y - z) (spPair y z)⁻¹ * spTransvection (z - x) (spPair z x)⁻¹,
    H.mul_mem (hT _ _) (hT _ _), ?_, ?_⟩
  · rw [spAct_mul, h₁, h₂]
  · intro u hu
    rw [spAct_mul, hfix₁ u hu, hfix₂ u hu]

private theorem spAct_scale_vector [NeZero (2 : F)] {v : SpVector F n} (hv : v ≠ 0)
    {a : F} (ha : a ≠ 0) : ∃ g : symplecticGroup (Fin n) F, spAct g v = a • v := by
  have h : ∃ w, spPair w v ≠ 0 := by
    by_contra! hh
    apply hv
    funext i
    cases i with
    | inl i =>
        change v (Sum.inl i) = 0
        simpa only [spPair_e] using hh (spE i)
    | inr i =>
        change v (Sum.inr i) = 0
        simpa only [spPair_f, neg_eq_zero] using hh (spF i)
  obtain ⟨w, hw⟩ := h
  have hempty (x : SpVector F n) : spOrthogonal ∅ x := by simp [spOrthogonal]
  have haw : spPair w (a • v) ≠ 0 := by
    rw [spPair_smul_right]
    exact mul_ne_zero ha hw
  obtain ⟨g, _, hg, _⟩ := spMove ⊤ (fun _ _ => Subgroup.mem_top _)
    (hempty v) (hempty (a • v)) (hempty w) (hempty w) hw haw
  exact ⟨g, hg⟩

-- A symplectic map scaling the transvection direction by a conjugates its
-- parameter c to a²c. A character therefore kills the parameter difference.
private theorem spCharacter_transvection [Infinite F] [NeZero (2 : F)]
    {C : Type*} [CommGroup C] (χ : symplecticGroup (Fin n) F →* C)
    (v : SpVector F n) (c : F) : χ (spTransvection v c) = 1 := by
  classical
  by_cases hv : v = 0
  · have h : spTransvection v c = 1 := by
      apply spAct_ext
      intro x
      simp only [hv, spAct_transvection, smul_zero, add_zero, spAct_one]
    rw [h, map_one]
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset F)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have ha2 : a ^ 2 - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h => ((sq_eq_one_iff.mp h).elim ha.2.1 ha.2.2)
  obtain ⟨g, hg⟩ := spAct_scale_vector hv ha.1
  let b := c / (a ^ 2 - 1)
  have he : a ^ 2 * b = c + b := by
    calc
      a ^ 2 * b = (a ^ 2 - 1) * b + b := by ring
      _ = c + b := by rw [mul_comm (a ^ 2 - 1), show b * (a ^ 2 - 1) = c from
        div_mul_cancel₀ _ ha2]
  have hcon := congrArg χ (spTransvection_intertwine g v b)
  simp only [map_mul, hg, spTransvection_scale, he, spTransvection_add] at hcon
  rw [mul_comm (χ g)] at hcon
  have hcancel := mul_right_cancel hcon.symm
  exact mul_right_cancel (hcancel.trans (one_mul _).symm)

-- The partners of e have the same pairing with e. When their mutual pairing
-- vanishes, adding e to the first partner gives a bridge with nonzero pairings.
private theorem spMove_fix_partner [NeZero (2 : F)]
    (H : Subgroup (symplecticGroup (Fin n) F)) (hT : ∀ v c, spTransvection v c ∈ H)
    {s : Set (SpVector F n)} {x y e : SpVector F n}
    (hx : spOrthogonal s x) (hy : spOrthogonal s y) (he : spOrthogonal s e)
    (hxe : spPair x e = -1) (hye : spPair y e = -1) :
    ∃ k ∈ H, spAct k x = y ∧ spAct k e = e ∧ ∀ u ∈ s, spAct k u = u := by
  let U := insert e s
  have hsame (u : SpVector F n) (hu : u ∈ U) : spPair y u = spPair x u := by
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · rw [hxe, hye]
    · rw [hx u hu, hy u hu]
  have heU : e ∈ U := Set.mem_insert _ _
  have hsU {u : SpVector F n} (hu : u ∈ s) : u ∈ U := Set.mem_insert_of_mem _ hu
  by_cases hxy : spPair y x = 0
  · let z := x + e
    have hxz (u : SpVector F n) (hu : u ∈ U) : spPair z u = spPair x u := by
      change spPair (x + e) u = spPair x u
      rw [spPair_add_left]
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · rw [spPair_self, add_zero]
      · rw [he u hu, add_zero]
    have hzx : spPair z x ≠ 0 := by
      change spPair (x + e) x ≠ 0
      rw [spPair_add_left, spPair_self, zero_add, spPair_skew e x, hxe, neg_neg]
      exact one_ne_zero
    have hyz : spPair y z ≠ 0 := by
      change spPair y (x + e) ≠ 0
      rw [spPair_add_right, hxy, zero_add, hye, neg_ne_zero]
      exact one_ne_zero
    obtain ⟨h₁, hf₁⟩ := spMove_of_pair_ne hxz hzx
    obtain ⟨h₂, hf₂⟩ := spMove_of_pair_ne (fun u hu => (hsame u hu).trans (hxz u hu).symm) hyz
    refine ⟨spTransvection (y - z) (spPair y z)⁻¹ * spTransvection (z - x) (spPair z x)⁻¹,
      H.mul_mem (hT _ _) (hT _ _), ?_, ?_, ?_⟩
    · rw [spAct_mul, h₁, h₂]
    · rw [spAct_mul, hf₁ e heU, hf₂ e heU]
    · intro u hu
      rw [spAct_mul, hf₁ u (hsU hu), hf₂ u (hsU hu)]
  · obtain ⟨hp, hfix⟩ := spMove_of_pair_ne hsame hxy
    exact ⟨_, hT _ _, hp, hfix e heU, fun u hu => hfix u (hsU hu)⟩

private theorem spPair_fe (i : Fin n) : spPair (spF i : SpVector F n) (spE i) = -1 := by
  simp [spPair_f, spE]

private theorem spPair_basis_ne {i j : Fin n} (h : i ≠ j) {u v : SpVector F n}
    (hu : u = spE i ∨ u = spF i) (hv : v = spE j ∨ v = spF j) : spPair u v = 0 := by
  rcases hu with rfl | rfl
  · rw [spPair_e]
    rcases hv with rfl | rfl <;> simp [spE, spF, Pi.single_apply, h, Ne.symm h]
  · rw [spPair_f]
    rcases hv with rfl | rfl <;> simp [spE, spF, Pi.single_apply, h, Ne.symm h]

private theorem spOrthogonal_act
    {s : Set (SpVector F n)} (g : symplecticGroup (Fin n) F)
    (hf : ∀ u ∈ s, spAct g u = u) {x : SpVector F n} (hx : spOrthogonal s x) :
    spOrthogonal s (spAct g x) := by
  intro u hu
  rw [← hf u hu, spAct_pair]
  exact hx u hu

private theorem spFix_hyperbolic_pair [NeZero (2 : F)]
    (H : Subgroup (symplecticGroup (Fin n) F)) (hT : ∀ v c, spTransvection v c ∈ H)
    (g : symplecticGroup (Fin n) F) {s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ s)
    (hg : ∀ j ∈ s, spAct g (spE j) = spE j ∧ spAct g (spF j) = spF j) :
    ∃ k ∈ H, ∀ j ∈ insert i s, spAct (k * g) (spE j) = spE j ∧
      spAct (k * g) (spF j) = spF j := by
  let U : Set (SpVector F n) := {u | ∃ j ∈ s, u = spE j ∨ u = spF j}
  have hU (u : SpVector F n) (hu : u ∈ U) : spAct g u = u := by
    rcases hu with ⟨j, hj, rfl | rfl⟩
    · exact (hg j hj).1
    · exact (hg j hj).2
  have he : spOrthogonal U (spE i) := by
    rintro u ⟨j, hj, hu⟩
    exact spPair_basis_ne (i := i) (j := j) (fun h => hi (h.symm ▸ hj)) (Or.inl rfl) hu
  have hf : spOrthogonal U (spF i) := by
    rintro u ⟨j, hj, hu⟩
    exact spPair_basis_ne (i := i) (j := j) (fun h => hi (h.symm ▸ hj)) (Or.inr rfl) hu
  have hp : spPair (spAct g (spF i)) (spAct g (spE i)) ≠ 0 := by
    rw [spAct_pair, spPair_fe, neg_ne_zero]
    exact one_ne_zero
  have hiPair : spPair (spF i : SpVector F n) (spE i) ≠ 0 := by
    rw [spPair_fe, neg_ne_zero]
    exact one_ne_zero
  obtain ⟨a, ha, haE, haU⟩ := spMove H hT (spOrthogonal_act g hU he) he
    (spOrthogonal_act g hU hf) hf hp hiPair
  let g' := a * g
  have hg'E : spAct g' (spE i) = spE i := by
    rw [show g' = a * g from rfl, spAct_mul, haE]
  have hg'U (u : SpVector F n) (hu : u ∈ U) : spAct g' u = u := by
    rw [show g' = a * g from rfl, spAct_mul, hU u hu, haU u hu]
  have hg'Pair : spPair (spAct g' (spF i)) (spE i) = -1 := by
    rw [← hg'E, spAct_pair, spPair_fe]
  obtain ⟨b, hb, hbF, hbE, hbU⟩ := spMove_fix_partner H hT
    (spOrthogonal_act g' hg'U hf) hf he hg'Pair (spPair_fe i)
  have hact (x : SpVector F n) : spAct ((b * a) * g) x = spAct b (spAct g' x) := by
    rw [mul_assoc]
    exact spAct_mul b g' x
  refine ⟨b * a, H.mul_mem hb ha, ?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact ⟨(hact _).trans (by rw [hg'E, hbE]), (hact _).trans hbF⟩
  · have heU : spE j ∈ U := ⟨j, hj, Or.inl rfl⟩
    have hfU : spF j ∈ U := ⟨j, hj, Or.inr rfl⟩
    exact ⟨(hact _).trans (by rw [hg'U _ heU, hbU _ heU]),
      (hact _).trans (by rw [hg'U _ hfU, hbU _ hfU])⟩

private theorem symplectic_character_trivial
    {F : Type*} [Field F] [Infinite F] [NeZero (2 : F)] (n : ℕ)
    {C : Type*} [CommGroup C] (χ : symplecticGroup (Fin n) F →* C)
    (g : symplecticGroup (Fin n) F) : χ g = 1 := by
  let H := χ.ker
  have hT (v : SpVector F n) (c : F) : spTransvection v c ∈ H :=
    spCharacter_transvection χ v c
  -- Multiplying on the left by elements of the kernel fixes one more
  -- hyperbolic pair while preserving all previously fixed pairs.
  have hfix (s : Finset (Fin n)) :
      ∃ k ∈ H, ∀ i ∈ s, spAct (k * g) (spE i) = spE i ∧
        spAct (k * g) (spF i) = spF i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, H.one_mem, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨k, hk, hkg⟩ := ih
      obtain ⟨l, hl, hlg⟩ := spFix_hyperbolic_pair H hT (k * g) hi hkg
      exact ⟨l * k, H.mul_mem hl hk, by simpa only [mul_assoc] using hlg⟩
  obtain ⟨k, hk, hkg⟩ := hfix Finset.univ
  have hone : k * g = 1 := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    cases i with
    | inl i => exact ((hkg i (Finset.mem_univ _)).2).trans (spAct_one (spF i)).symm
    | inr i => exact ((hkg i (Finset.mem_univ _)).1).trans (spAct_one (spE i)).symm
  have hk' : χ k = 1 := hk
  have h := congrArg χ hone
  simpa only [map_mul, map_one, hk', one_mul] using h

end SymplecticCharacters

private theorem split_from_invariant_line
    {G M A V : Type*} [Group G] [Group M] [Group A] [AddCommGroup V] [Module ℂ V]
    (p : M →* A) (ρ : M →* (V ≃ₗ[ℂ] V)) (d : G →* A)
    (cover : DoubleCoverData p ρ) (Θ : V →ₗ[ℂ] ℂ) (hΘne : Θ ≠ 0)
    (hline : ∀ m g, p m = d g → ∃ c : ℂ, Θ.comp (ρ m).toLinearMap = c • Θ)
    (hchars : ∀ (χ : G →* ℂˣ) g, χ g = 1) :
    ∃ s : G →* M, p.comp s = d := by
  classical
  let P : Subgroup (G × M) :=
    { carrier := {q | p q.2 = d q.1}
      one_mem' := by change p 1 = d 1; simp
      mul_mem' := by
        intro a b ha hb
        change p a.2 = d a.1 at ha
        change p b.2 = d b.1 at hb
        change p (a.2 * b.2) = d (a.1 * b.1)
        simp only [map_mul, ha, hb]
      inv_mem' := by
        intro a ha
        change p a.2 = d a.1 at ha
        change p (a.2⁻¹) = d (a.1⁻¹)
        simp only [map_inv, ha] }
  let r : P →* G := (MonoidHom.fst _ _).comp P.subtype
  let t : P →* M := (MonoidHom.snd _ _).comp P.subtype
  have hcompat (q : P) : p (t q) = d (r q) := q.property
  have hr : Function.Surjective r := by
    intro g
    obtain ⟨m, hm⟩ := cover.projection_surjective (d g)
    exact ⟨⟨(g, m), hm⟩, rfl⟩
  have hex : ∃ φ, Θ φ ≠ 0 := by
    by_contra! h
    exact hΘne (LinearMap.ext fun φ => by simpa using h φ)
  obtain ⟨φ₀, hφ₀⟩ := hex
  let a (q : P) : ℂ := Θ (ρ (t q) φ₀) / Θ φ₀
  have ha (q : P) (φ : V) : Θ (ρ (t q) φ) = a q * Θ φ := by
    obtain ⟨c, hc⟩ := hline (t q) (r q) (hcompat q)
    have hval (ψ : V) : Θ (ρ (t q) ψ) = c * Θ ψ :=
      congrArg (fun f : V →ₗ[ℂ] ℂ => f ψ) hc
    have hac : a q = c := (div_eq_iff hφ₀).2 (hval φ₀)
    rw [hac, hval]
  have ha_one : a 1 = 1 := by simp [a, hφ₀]
  have ha_mul (q q' : P) : a (q * q') = a q * a q' := by
    apply (mul_right_cancel₀ hφ₀)
    rw [← ha, map_mul, map_mul]
    change Θ (ρ (t q) (ρ (t q') φ₀)) = (a q * a q') * Θ φ₀
    rw [ha, ha, mul_assoc]
  have ha_ne (q : P) : a q ≠ 0 := by
    intro h
    have he := ha_mul q q⁻¹
    simp [ha_one, h] at he
  let α : P →* ℂˣ :=
    { toFun := fun q => Units.mk0 (a q) (ha_ne q)
      map_one' := Units.ext ha_one
      map_mul' := fun q q' => Units.ext (ha_mul q q') }
  have hα (q : P) : ((α q : ℂˣ) : ℂ) = a q := rfl
  let ε : P := ⟨(1, cover.centralSign),
    ((cover.kernel_eq _).2 (Or.inr rfl)).trans (map_one d).symm⟩
  have hrε : r ε = 1 := rfl
  have haε : a ε = -1 := by
    change Θ (ρ cover.centralSign φ₀) / Θ φ₀ = -1
    rw [cover.genuine, map_neg, neg_div, div_self hφ₀]
  have hker (q : P) (hq : r q = 1) : q = 1 ∨ q = ε := by
    have hp : p (t q) = 1 := by rw [hcompat, hq, map_one]
    rcases (cover.kernel_eq _).1 hp with hm | hm
    · left
      exact Subtype.ext (Prod.ext hq hm)
    · right
      exact Subtype.ext (Prod.ext hq hm)
  -- Squaring makes the theta character trivial on the central sign, so it
  -- descends through the projection to the rational symplectic group.
  let β : P →* ℂˣ :=
    { toFun := fun q => α q ^ 2
      map_one' := by simp
      map_mul' := fun q q' => by simp [mul_pow] }
  have hβε : β ε = 1 := by
    apply Units.ext
    change ((α ε : ℂˣ) : ℂ) ^ 2 = 1
    rw [hα, haε]
    norm_num
  have hβeq (q q' : P) (h : r q = r q') : β q = β q' := by
    have hk : r (q * q'⁻¹) = 1 := by simp [h]
    have hh : β (q * q'⁻¹) = 1 := by
      rcases hker _ hk with h₁ | hε
      · rw [h₁, map_one]
      · rw [hε, hβε]
    simpa [mul_inv_eq_one] using hh
  let lift (g : G) : P := (hr g).choose
  have hlift (g : G) : r (lift g) = g := (hr g).choose_spec
  let χ : G →* ℂˣ :=
    { toFun := fun g => β (lift g)
      map_one' := (hβeq (lift 1) 1 (by simp [hlift])).trans (map_one β)
      map_mul' := fun g g' => (hβeq (lift (g * g')) (lift g * lift g')
        (by simp [hlift])).trans (map_mul β _ _) }
  have ha_sq (q : P) : a q ^ 2 = 1 := by
    have hq : β q = χ (r q) := hβeq q _ (hlift (r q)).symm
    rw [hchars χ] at hq
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hq
  -- Each rational element has exactly one lift in the theta stabilizer.
  let K := α.ker
  have hKsurj : Function.Surjective (r.comp K.subtype) := by
    intro g
    let q := lift g
    have hq := (sq_eq_one_iff).1 (ha_sq q)
    rcases hq with hpos | hneg
    · refine ⟨⟨q, Units.ext hpos⟩, hlift g⟩
    · have hmem : ε * q ∈ K := by
        apply Units.ext
        change a (ε * q) = 1
        rw [ha_mul, haε, hneg]
        norm_num
      refine ⟨⟨ε * q, hmem⟩, ?_⟩
      change r (ε * q) = g
      rw [map_mul, hrε, one_mul, hlift]
  have hKinj : Function.Injective (r.comp K.subtype) := by
    intro x y hxy
    have hxy' : r (x : P) = r (y : P) := hxy
    have hk : r ((x : P) * (y : P)⁻¹) = 1 := by simp [hxy']
    have hx : α (x : P) = 1 := x.property
    have hy : α (y : P) = 1 := y.property
    rcases hker _ hk with h₁ | hε
    · exact Subtype.ext (mul_inv_eq_one.mp h₁)
    · have hbad : α ε = 1 := by rw [← hε, map_mul, map_inv, hx, hy]; simp
      have hh : (-1 : ℂ) = 1 := by rw [← haε, ← hα, hbad]; rfl
      norm_num at hh
  let e : K ≃* G := MulEquiv.ofBijective (r.comp K.subtype) ⟨hKinj, hKsurj⟩
  refine ⟨t.comp (K.subtype.comp e.symm.toMonoidHom), ?_⟩
  apply MonoidHom.ext
  intro g
  change p (t (e.symm g : P)) = d g
  rw [hcompat]
  exact congrArg d (e.apply_symm_apply g)

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_354822.main := by
  intro F _ _ _ _ n model hΘ
  obtain ⟨Θ, _, hΘne, hΘinv, hline⟩ := hΘ
  let S := model.toSchrodingerModel
  let p := projection S model.normalization
  let ρ := weil S model.normalization
  let d : Symplectic F n →* Symplectic (Adeles F) n := diagonal n
  refine split_from_invariant_line p ρ d model.cover Θ hΘne ?_
    (symplectic_character_trivial n)
  intro m g hm
  apply hline
  intro w φ
  let u : SymplecticVector F n := Multiplicative.toAdd w
  change Θ (ρ m (S.heisenberg (Multiplicative.ofAdd u) φ)) = Θ (ρ m φ)
  rw [model.covariance m g hm u φ]
  exact hΘinv _ _
