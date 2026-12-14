import OMAStatements.S_mo_444566
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_444566

section Helpers

variable (S : CorrespondenceRing)

theorem act_zero_right' (α : S.Corr) : S.act α 0 = 0 := by
  have h := S.act_add_right α 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem act_zero_left' (z : S.CH0) : S.act 0 z = 0 := by
  have h := S.act_add_left 0 0 z
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem act_neg_left' (α : S.Corr) (z : S.CH0) : S.act (-α) z = -S.act α z := by
  have h := S.act_add_left α (-α) z
  rw [add_neg_cancel, act_zero_left'] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem act_sub_left' (α β : S.Corr) (z : S.CH0) :
    S.act (α - β) z = S.act α z - S.act β z := by
  rw [sub_eq_add_neg, S.act_add_left, act_neg_left', ← sub_eq_add_neg]

theorem r_zero' : S.r 0 = 0 := by
  have h := S.r_add 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem r_neg' (α : S.Corr) : S.r (-α) = -S.r α := by
  have h := S.r_add α (-α)
  rw [add_neg_cancel, r_zero'] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem r_sub' (α β : S.Corr) : S.r (α - β) = S.r α - S.r β := by
  rw [sub_eq_add_neg, S.r_add, r_neg', ← sub_eq_add_neg]

theorem r_mul' (α β : S.Corr) : S.r (α * β) = S.act α (S.r β) := by
  rw [S.r_eq_act_eta, S.act_mul, ← S.r_eq_act_eta]

theorem act_congr' (α β : S.Corr) (h : S.r α = S.r β) (z : S.CH0) :
    S.act α z = S.act β z := by
  have h2 : S.r (α - β) = 0 := by rw [r_sub', h, sub_self]
  have h3 := S.moving_lemma (α - β) z h2
  rw [act_sub_left'] at h3
  exact sub_eq_zero.mp h3

theorem deg_zero' : S.deg 0 = 0 := by
  have h := S.deg_add 0 0
  rw [add_zero] at h
  omega

theorem deg_neg' (z : S.CH0) : S.deg (-z) = -S.deg z := by
  have h := S.deg_add z (-z)
  rw [add_neg_cancel, deg_zero'] at h
  omega

theorem deg_sub' (a b : S.CH0) : S.deg (a - b) = S.deg a - S.deg b := by
  rw [sub_eq_add_neg, S.deg_add, deg_neg']
  ring

/-- The canonical descended multiplication. -/
noncomputable def starC (x y : S.CH0) : S.CH0 := S.act (Classical.choose (S.r_surj x)) y

theorem starC_r (α β : S.Corr) : starC S (S.r α) (S.r β) = S.r (α * β) := by
  unfold starC
  rw [r_mul']
  exact act_congr' S _ _ (Classical.choose_spec (S.r_surj (S.r α))) _

theorem isDescended_starC : IsDescendedMul S (starC S) := by
  refine ⟨starC_r S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨α, rfl⟩ := S.r_surj x
    obtain ⟨β, rfl⟩ := S.r_surj y
    obtain ⟨γ, rfl⟩ := S.r_surj z
    rw [starC_r, starC_r, starC_r, starC_r, mul_assoc]
  · intro x
    obtain ⟨β, rfl⟩ := S.r_surj x
    rw [starC_r, one_mul]
  · intro x
    obtain ⟨β, rfl⟩ := S.r_surj x
    rw [starC_r, mul_one]
  · intro x y z
    obtain ⟨α, rfl⟩ := S.r_surj x
    obtain ⟨β, rfl⟩ := S.r_surj y
    obtain ⟨γ, rfl⟩ := S.r_surj z
    rw [← S.r_add, starC_r, starC_r, starC_r, add_mul, S.r_add]
  · intro x y z
    obtain ⟨α, rfl⟩ := S.r_surj x
    obtain ⟨β, rfl⟩ := S.r_surj y
    obtain ⟨γ, rfl⟩ := S.r_surj z
    rw [← S.r_add, starC_r, starC_r, starC_r, mul_add, S.r_add]
  · intro x y
    obtain ⟨α, rfl⟩ := S.r_surj x
    obtain ⟨β, rfl⟩ := S.r_surj y
    rw [starC_r, r_mul', S.deg_act]

variable {S}

theorem star_zero_left' {star : S.CH0 → S.CH0 → S.CH0} (h : IsDescendedMul S star)
    (y : S.CH0) : star 0 y = 0 := by
  have h1 := h.2.2.2.2.1 0 0 y
  rw [add_zero] at h1
  exact (add_eq_left.mp h1.symm)

theorem star_zero_right' {star : S.CH0 → S.CH0 → S.CH0} (h : IsDescendedMul S star)
    (y : S.CH0) : star y 0 = 0 := by
  have h1 := h.2.2.2.2.2.1 y 0 0
  rw [add_zero] at h1
  exact (add_eq_left.mp h1.symm)

theorem star_sub_left' {star : S.CH0 → S.CH0 → S.CH0} (h : IsDescendedMul S star)
    (x y z : S.CH0) : star (x - y) z = star x z - star y z := by
  have h1 := h.2.2.2.2.1 (x - y) y z
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

theorem star_sub_right' {star : S.CH0 → S.CH0 → S.CH0} (h : IsDescendedMul S star)
    (x y z : S.CH0) : star x (y - z) = star x y - star x z := by
  have h1 := h.2.2.2.2.2.1 x (y - z) z
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

theorem natMul_star_left {star : S.CH0 → S.CH0 → S.CH0} (h : IsDescendedMul S star)
    (m : Nat) (x y : S.CH0) : natMul m (star x y) = star (natMul m x) y := by
  induction m with
  | zero => simp only [natMul]; rw [star_zero_left' h]
  | succ n ih => simp only [natMul]; rw [ih, h.2.2.2.2.1]

theorem natMul_star_right {star : S.CH0 → S.CH0 → S.CH0} (h : IsDescendedMul S star)
    (m : Nat) (x y : S.CH0) : natMul m (star x y) = star x (natMul m y) := by
  induction m with
  | zero => simp only [natMul]; rw [star_zero_right' h]
  | succ n ih => simp only [natMul]; rw [ih, h.2.2.2.2.2.1]

end Helpers

theorem part1 : ∀ (S : CorrespondenceRing),
      (∀ α β, S.r α = 0 → S.r (α * β) = 0) ∧
      (∀ α β, S.r β = 0 → S.r (α * β) = 0) ∧
      (∃ star : S.CH0 → S.CH0 → S.CH0,
        IsDescendedMul S star ∧
        ∀ star', IsDescendedMul S star' → ∀ x y, star' x y = star x y) := by
  intro S
  refine ⟨?_, ?_, starC S, isDescended_starC S, ?_⟩
  · intro α β h
    rw [r_mul']
    exact S.moving_lemma α _ h
  · intro α β h
    rw [r_mul', h, act_zero_right']
  · intro star' h x y
    obtain ⟨α, rfl⟩ := S.r_surj x
    obtain ⟨β, rfl⟩ := S.r_surj y
    rw [h.1, starC_r]

theorem part2 : ∀ (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0),
      IsDescendedMul S star →
      (∀ x y, S.deg x = 0 → S.deg (star x y) = 0) ∧
      (∀ x y, S.deg y = 0 → S.deg (star x y) = 0) ∧
      (∀ m n x y, natMul m x = 0 → natMul n y = 0 →
        natMul m (star x y) = 0 ∧ natMul n (star x y) = 0) ∧
      (∀ (G : Type) [Group G] (B : BirGraph S G),
        (∀ f g, S.r (B.graph (f * g)) = S.r (B.graph f * B.graph g)) ∧
        (∀ f g, star (S.r (B.graph f)) (S.r (B.graph g)) = S.r (B.graph (f * g))) ∧
        (torsionClass S B 1 = 0) ∧
        (∀ f, S.deg (torsionClass S B f) = 0) ∧
        (∀ f g, torsionClass S B (f * g) =
          torsionClass S B f + torsionClass S B g +
          star (torsionClass S B f) (torsionClass S B g)) ∧
        (∀ f, torsionClass S B f + torsionClass S B f⁻¹ +
          star (torsionClass S B f) (torsionClass S B f⁻¹) = 0) ∧
        (∀ f, f * f = 1 →
          star (torsionClass S B f) (torsionClass S B f) =
          -(torsionClass S B f + torsionClass S B f)) ∧
        ((∀ x y, S.deg x = 0 → S.deg y = 0 → star x y = 0) →
          ∀ f g, torsionClass S B (f * g) =
            torsionClass S B f + torsionClass S B g)) := by
  intro S star h
  have hmul : ∀ f g : S.Corr, S.r (f * g) = S.act f (S.r g) := r_mul' S
  have hgm : ∀ (G : Type) [Group G] (B : BirGraph S G) (f g : G),
      S.r (B.graph (f * g)) = S.r (B.graph f * B.graph g) := by
    intro G _ B f g
    rw [B.r_graph_mul, hmul]
  have hcirc : ∀ (G : Type) [Group G] (B : BirGraph S G) (f g : G),
      torsionClass S B (f * g) =
          torsionClass S B f + torsionClass S B g +
          star (torsionClass S B f) (torsionClass S B g) := by
    intro G _ B f g
    unfold torsionClass
    rw [star_sub_left' h, star_sub_right' h, star_sub_right' h, h.1, h.1, h.1, h.1,
      hgm, one_mul, mul_one, mul_one]
    abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx
    rw [h.2.2.2.2.2.2, hx, zero_mul]
  · intro x y hy
    rw [h.2.2.2.2.2.2, hy, mul_zero]
  · intro m n x y hx hy
    refine ⟨?_, ?_⟩
    · rw [natMul_star_left h, hx, star_zero_left' h]
    · rw [natMul_star_right h, hy, star_zero_right' h]
  · intro G _ B
    have ht1 : torsionClass S B 1 = 0 := by
      unfold torsionClass
      rw [B.graph_one, sub_self]
    refine ⟨hgm G B, ?_, ht1, ?_, hcirc G B, ?_, ?_, ?_⟩
    · intro f g
      rw [h.1, hgm]
    · intro f
      unfold torsionClass
      rw [deg_sub', B.deg_graph, S.deg_eta, sub_self]
    · intro f
      rw [← hcirc, mul_inv_cancel, ht1]
    · intro f hf
      have := hcirc G B f f
      rw [hf, ht1] at this
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact this.symm
    · intro hz f g
      have hd : ∀ f, S.deg (torsionClass S B f) = 0 := by
        intro f
        unfold torsionClass
        rw [deg_sub', B.deg_graph, S.deg_eta, sub_self]
      rw [hcirc, hz _ _ (hd f) (hd g), add_zero]

/-- Model for part 3. -/
def S3 : CorrespondenceRing where
  Corr := Int × Int
  CH0 := Int
  instRing := inferInstance
  instAddCommGroup := inferInstance
  r := fun α => α.1
  r_add := fun _ _ => rfl
  r_surj := fun z => ⟨(z, 0), rfl⟩
  act := fun α z => α.1 * z
  act_one := fun z => one_mul z
  act_mul := fun α β z => mul_assoc α.1 β.1 z
  act_add_left := fun α β z => add_mul α.1 β.1 z
  act_add_right := fun α a b => mul_add α.1 a b
  r_eq_act_eta := fun α => (mul_one α.1).symm
  moving_lemma := fun α z h => by
    change α.1 * z = 0
    change α.1 = 0 at h
    rw [h, zero_mul]
  deg := fun z => z
  deg_add := fun _ _ => rfl
  deg_eta := rfl
  deg_act := fun α z => rfl

/-- Graph function for part 3. -/
def g3 (g : Multiplicative (ZMod 2)) : Int × Int := if g = 1 then (1, 1) else (1, 2)

theorem g3_mul : ∀ f g : Multiplicative (ZMod 2), (g3 (f * g)).1 = (g3 f).1 * (g3 g).1 := by
  unfold g3; decide

theorem g3_a : g3 (Multiplicative.ofAdd 1) = (1 : Int × Int) + ((0, 1) : Int × Int) := by
  unfold g3; decide

theorem g3_b : g3 (Multiplicative.ofAdd 1) * g3 (Multiplicative.ofAdd 1) =
    (1 : Int × Int) + (((0, 1) : Int × Int) + (0, 1) + (0, 1)) := by
  unfold g3; decide

theorem g3_c : g3 (Multiplicative.ofAdd 1) * g3 (Multiplicative.ofAdd 1) ≠
    g3 (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) := by
  unfold g3; decide

theorem g3_d : (g3 (Multiplicative.ofAdd 1) * g3 (Multiplicative.ofAdd 1)).1 =
    (g3 (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1)).1 := by
  unfold g3; decide

/-- Graph for part 3. -/
def B3 : BirGraph S3 (Multiplicative (ZMod 2)) where
  graph := g3
  graph_one := rfl
  deg_graph := by
    intro f
    show (g3 f).1 = 1
    revert f; unfold g3; decide
  r_graph_mul := by
    intro f g
    show (g3 (f * g)).1 = (g3 f).1 * (g3 g).1
    exact g3_mul f g

theorem part3 : ∃ (S : CorrespondenceRing) (ellSq : S.Corr) (G : Type) (_ : Group G)
      (B : BirGraph S G) (ι : G),
      ι * ι = 1 ∧
      B.graph ι = 1 + ellSq ∧
      B.graph ι * B.graph ι = 1 + (ellSq + ellSq + ellSq) ∧
      B.graph ι * B.graph ι ≠ B.graph (ι * ι) ∧
      S.r ellSq = 0 ∧
      S.r (B.graph ι * B.graph ι) = S.r (B.graph (ι * ι)) := by
  have hι : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  refine ⟨S3, ((0, 1) : Int × Int), Multiplicative (ZMod 2), inferInstance, B3,
    Multiplicative.ofAdd 1, hι, ?_, ?_, ?_, ?_, ?_⟩
  · exact g3_a
  · exact g3_b
  · exact g3_c
  · rfl
  · exact g3_d

/-- Model for part 4. -/
def S4 : CorrespondenceRing where
  Corr := Int × ZMod 3
  CH0 := Int × ZMod 3
  instRing := inferInstance
  instAddCommGroup := inferInstance
  r := fun α => α
  r_add := fun _ _ => rfl
  r_surj := fun z => ⟨z, rfl⟩
  act := fun α z => α * z
  act_one := fun z => one_mul z
  act_mul := fun α β z => mul_assoc α β z
  act_add_left := fun α β z => add_mul α β z
  act_add_right := fun α a b => mul_add α a b
  r_eq_act_eta := fun α => (mul_one α).symm
  moving_lemma := fun α z h => by
    change α * z = 0
    change α = 0 at h
    rw [h, zero_mul]
  deg := fun z => z.1
  deg_add := fun _ _ => rfl
  deg_eta := rfl
  deg_act := fun α z => rfl

/-- Graph function for part 4. -/
def g4 (g : Multiplicative (ZMod 2)) : Int × ZMod 3 := if g = 1 then (1, 1) else (1, 2)

theorem g4_mul : ∀ f g : Multiplicative (ZMod 2), g4 (f * g) = g4 f * g4 g := by
  unfold g4; decide

/-- Graph for part 4. -/
def B4 : BirGraph S4 (Multiplicative (ZMod 2)) where
  graph := g4
  graph_one := rfl
  deg_graph := by
    intro f
    show (g4 f).1 = 1
    revert f; unfold g4; decide
  r_graph_mul := by
    intro f g
    show g4 (f * g) = g4 f * g4 g
    exact g4_mul f g

/-- Star for part 4. -/
def star4 (x y : Int × ZMod 3) : Int × ZMod 3 := x * y

theorem part4 : ∃ (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0) (G : Type) (_ : Group G)
      (B : BirGraph S G) (f : G),
      IsDescendedMul S star ∧
      f * f = 1 ∧
      (∀ x, S.deg x = 0 → natMul 3 x = 0) ∧
      torsionClass S B f ≠ 0 ∧
      star (torsionClass S B f) (torsionClass S B f) ≠ 0 ∧
      torsionClass S B (f * f) ≠ torsionClass S B f + torsionClass S B f := by
  have hι : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have ht : torsionClass S4 B4 (Multiplicative.ofAdd 1) = ((0, 1) : Int × ZMod 3) := by
    show g4 (Multiplicative.ofAdd 1) - (1 : Int × ZMod 3) = _
    unfold g4; decide
  have ht1 : torsionClass S4 B4 1 = ((0, 0) : Int × ZMod 3) := by
    show g4 1 - (1 : Int × ZMod 3) = _
    unfold g4; decide
  refine ⟨S4, star4, Multiplicative (ZMod 2), inferInstance, B4,
    Multiplicative.ofAdd 1, ?_, hι, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y z; exact mul_assoc (G := Int × ZMod 3) x y z
    · intro x; exact one_mul (M := Int × ZMod 3) x
    · intro x; exact mul_one (M := Int × ZMod 3) x
    · intro x y z; exact add_mul (R := Int × ZMod 3) x y z
    · intro x y z; exact mul_add (R := Int × ZMod 3) x y z
    · intro x y; rfl
  · intro x hx
    obtain ⟨a, b⟩ := x
    change a = 0 at hx
    subst hx
    have key : ∀ c : ZMod 3,
        (((0 : Int × ZMod 3) + ((0 : Int), c)) + ((0 : Int), c)) + ((0 : Int), c) = 0 := by
      decide
    exact key b
  · rw [ht]; show ((0, 1) : Int × ZMod 3) ≠ 0; decide
  · rw [ht]; show star4 ((0, 1) : Int × ZMod 3) (0, 1) ≠ 0; unfold star4; decide
  · rw [hι, ht, ht1]; show ((0, 0) : Int × ZMod 3) ≠ (0, 1) + (0, 1); decide

theorem solution' : ((∀ (S : CorrespondenceRing),
      (∀ α β, S.r α = 0 → S.r (α * β) = 0) ∧
      (∀ α β, S.r β = 0 → S.r (α * β) = 0) ∧
      (∃ star : S.CH0 → S.CH0 → S.CH0,
        IsDescendedMul S star ∧
        ∀ star', IsDescendedMul S star' → ∀ x y, star' x y = star x y))) ∧
    (∀ (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0),
      IsDescendedMul S star →
      (∀ x y, S.deg x = 0 → S.deg (star x y) = 0) ∧
      (∀ x y, S.deg y = 0 → S.deg (star x y) = 0) ∧
      (∀ m n x y, natMul m x = 0 → natMul n y = 0 →
        natMul m (star x y) = 0 ∧ natMul n (star x y) = 0) ∧
      (∀ (G : Type) [Group G] (B : BirGraph S G),
        (∀ f g, S.r (B.graph (f * g)) = S.r (B.graph f * B.graph g)) ∧
        (∀ f g, star (S.r (B.graph f)) (S.r (B.graph g)) = S.r (B.graph (f * g))) ∧
        (torsionClass S B 1 = 0) ∧
        (∀ f, S.deg (torsionClass S B f) = 0) ∧
        (∀ f g, torsionClass S B (f * g) =
          torsionClass S B f + torsionClass S B g +
          star (torsionClass S B f) (torsionClass S B g)) ∧
        (∀ f, torsionClass S B f + torsionClass S B f⁻¹ +
          star (torsionClass S B f) (torsionClass S B f⁻¹) = 0) ∧
        (∀ f, f * f = 1 →
          star (torsionClass S B f) (torsionClass S B f) =
          -(torsionClass S B f + torsionClass S B f)) ∧
        ((∀ x y, S.deg x = 0 → S.deg y = 0 → star x y = 0) →
          ∀ f g, torsionClass S B (f * g) =
            torsionClass S B f + torsionClass S B g))) ∧
    (∃ (S : CorrespondenceRing) (ellSq : S.Corr) (G : Type) (_ : Group G)
      (B : BirGraph S G) (ι : G),
      ι * ι = 1 ∧
      B.graph ι = 1 + ellSq ∧
      B.graph ι * B.graph ι = 1 + (ellSq + ellSq + ellSq) ∧
      B.graph ι * B.graph ι ≠ B.graph (ι * ι) ∧
      S.r ellSq = 0 ∧
      S.r (B.graph ι * B.graph ι) = S.r (B.graph (ι * ι))) ∧
    (∃ (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0) (G : Type) (_ : Group G)
      (B : BirGraph S G) (f : G),
      IsDescendedMul S star ∧
      f * f = 1 ∧
      (∀ x, S.deg x = 0 → natMul 3 x = 0) ∧
      torsionClass S B f ≠ 0 ∧
      star (torsionClass S B f) (torsionClass S B f) ≠ 0 ∧
      torsionClass S B (f * f) ≠ torsionClass S B f + torsionClass S B f) :=
  ⟨part1, part2, part3, part4⟩

end OMA.S_mo_444566

theorem OMA.solution : type_of% @OMA.S_mo_444566.main := OMA.S_mo_444566.solution'
