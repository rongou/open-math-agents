import OMAStatements.S_mo_498432

/-!
# Proof of MathOverflow #498432: Non-Abelian Extensions and Compatible Lie Brackets on Direct Sums

Purely constructive proof (zero `Classical.choice`, zero warnings) of all four clauses of
`OMA.S_mo_498432.main`.
-/

namespace OMA.P_mo_498432

open OMA.S_mo_498432

/-! ### 1. Elementary Abelian Group, Bilinear, and Lie Algebra Lemmas -/

section BasicLemmas

variable {R : CommRingData} {g m k : LieAlg R}

private theorem add_zero (x : g.Carrier) : g.add x g.zero = x := by
  rw [g.add_comm, g.zero_add]

private theorem neg_add (x : g.Carrier) : g.add (g.neg x) x = g.zero := by
  rw [g.add_comm, g.add_neg]

private theorem add_right_cancel {x y z : g.Carrier} (h : g.add x z = g.add y z) : x = y := by
  have h1 := congrArg (fun t => g.add t (g.neg z)) h
  rw [g.add_assoc, g.add_assoc, g.add_neg, add_zero, add_zero] at h1
  exact h1

private theorem add_left_cancel {x y z : g.Carrier} (h : g.add z x = g.add z y) : x = y := by
  rw [g.add_comm z x, g.add_comm z y] at h
  exact add_right_cancel h

private theorem eq_neg_of_add_eq_zero {x y : g.Carrier} (h : g.add x y = g.zero) :
    x = g.neg y := by
  apply add_right_cancel (z := y)
  rw [h, neg_add]

private theorem neg_zero : g.neg g.zero = g.zero := by
  symm
  exact eq_neg_of_add_eq_zero (g.zero_add g.zero)

private theorem neg_neg (x : g.Carrier) : g.neg (g.neg x) = x := by
  symm
  exact eq_neg_of_add_eq_zero (g.add_neg x)

private theorem neg_add_rev (x y : g.Carrier) :
    g.neg (g.add x y) = g.add (g.neg x) (g.neg y) := by
  symm
  apply eq_neg_of_add_eq_zero
  rw [g.add_assoc, g.add_comm (g.neg y), g.add_assoc, g.add_neg, add_zero, neg_add]

private theorem add_left_comm (x y z : g.Carrier) :
    g.add x (g.add y z) = g.add y (g.add x z) := by
  rw [← g.add_assoc, g.add_comm x y, g.add_assoc]

private theorem add_add_add_comm (a b c d : g.Carrier) :
    g.add (g.add a b) (g.add c d) = g.add (g.add a c) (g.add b d) := by
  rw [g.add_assoc, g.add_assoc, add_left_comm b c d]

private theorem add3_comm (a₁ a₂ b₁ b₂ c₁ c₂ : g.Carrier) :
    g.add (g.add (g.add a₁ a₂) (g.add b₁ b₂)) (g.add c₁ c₂) =
    g.add (g.add (g.add a₁ b₁) c₁) (g.add (g.add a₂ b₂) c₂) := by
  rw [add_add_add_comm a₁ a₂ b₁ b₂, add_add_add_comm]

private theorem add4_comm (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : g.Carrier) :
    g.add (g.add (g.add a₁ a₂) (g.add b₁ b₂)) (g.add (g.add c₁ c₂) (g.add d₁ d₂)) =
    g.add (g.add (g.add a₁ b₁) (g.add c₁ d₁)) (g.add (g.add a₂ b₂) (g.add c₂ d₂)) := by
  rw [add_add_add_comm a₁ a₂ b₁ b₂, add_add_add_comm c₁ c₂ d₁ d₂, add_add_add_comm]

private theorem eq_of_add_neg_eq_zero {x y : g.Carrier} (h : g.add x (g.neg y) = g.zero) :
    x = y := by
  have h1 := eq_neg_of_add_eq_zero h
  rw [neg_neg] at h1
  exact h1

private theorem add_neg_eq_zero_of_eq {x y : g.Carrier} (h : x = y) :
    g.add x (g.neg y) = g.zero := by
  rw [h, g.add_neg]

private theorem smul_zero (r : R.Carrier) : g.smul r g.zero = g.zero := by
  have h := g.smul_add r g.zero g.zero
  rw [g.zero_add] at h
  have h2 : g.add (g.smul r g.zero) g.zero = g.add (g.smul r g.zero) (g.smul r g.zero) := by
    rw [add_zero]
    exact h
  exact (add_left_cancel h2).symm

private theorem smul_neg (r : R.Carrier) (x : g.Carrier) :
    g.smul r (g.neg x) = g.neg (g.smul r x) := by
  apply eq_neg_of_add_eq_zero
  rw [← g.smul_add, neg_add, smul_zero]

private theorem bracket_zero_left (y : g.Carrier) : g.bracket g.zero y = g.zero := by
  have h := g.bracket_add_left g.zero g.zero y
  rw [g.zero_add] at h
  have h2 : g.add (g.bracket g.zero y) g.zero = g.add (g.bracket g.zero y) (g.bracket g.zero y) := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private theorem bracket_zero_right (x : g.Carrier) : g.bracket x g.zero = g.zero := by
  have h := g.bracket_add_right x g.zero g.zero
  rw [g.zero_add] at h
  have h2 : g.add (g.bracket x g.zero) g.zero = g.add (g.bracket x g.zero) (g.bracket x g.zero) := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private theorem bracket_antisymm (x y : g.Carrier) :
    g.bracket x y = g.neg (g.bracket y x) := by
  apply eq_neg_of_add_eq_zero
  have h := g.bracket_self (g.add x y)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right,
      g.bracket_self, g.bracket_self, g.zero_add, add_zero] at h
  exact h

private theorem bracket_neg_left (x y : g.Carrier) :
    g.bracket (g.neg x) y = g.neg (g.bracket x y) := by
  apply eq_neg_of_add_eq_zero
  rw [← g.bracket_add_left, neg_add, bracket_zero_left]

private theorem bracket_neg_right (x y : g.Carrier) :
    g.bracket x (g.neg y) = g.neg (g.bracket x y) := by
  apply eq_neg_of_add_eq_zero
  rw [← g.bracket_add_right, neg_add, bracket_zero_right]

private theorem lin_map_zero (f : LinMap g m) : f.toFun g.zero = m.zero := by
  have h := f.map_add g.zero g.zero
  rw [g.zero_add] at h
  have h2 : m.add (f.toFun g.zero) m.zero = m.add (f.toFun g.zero) (f.toFun g.zero) := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private theorem bilin_zero_left (f : BilinMap g m k) (y : m.Carrier) :
    f.toFun g.zero y = k.zero := by
  have h := f.map_add_left g.zero g.zero y
  rw [g.zero_add] at h
  have h2 : k.add (f.toFun g.zero y) k.zero = k.add (f.toFun g.zero y) (f.toFun g.zero y) := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private theorem bilin_zero_right (f : BilinMap g m k) (x : g.Carrier) :
    f.toFun x m.zero = k.zero := by
  have h := f.map_add_right x m.zero m.zero
  rw [m.zero_add] at h
  have h2 : k.add (f.toFun x m.zero) k.zero = k.add (f.toFun x m.zero) (f.toFun x m.zero) := by
    rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private theorem bilin_neg_left (f : BilinMap g m k) (x : g.Carrier) (y : m.Carrier) :
    f.toFun (g.neg x) y = k.neg (f.toFun x y) := by
  apply eq_neg_of_add_eq_zero
  rw [← f.map_add_left, neg_add, bilin_zero_left]

private theorem bilin_neg_right (f : BilinMap g m k) (x : g.Carrier) (y : m.Carrier) :
    f.toFun x (m.neg y) = k.neg (f.toFun x y) := by
  apply eq_neg_of_add_eq_zero
  rw [← f.map_add_right, neg_add, bilin_zero_right]

private theorem alt_antisymm (f : AltBilinMap g m) (x y : g.Carrier) :
    f.toFun x y = m.neg (f.toFun y x) := by
  apply eq_neg_of_add_eq_zero
  have h := f.alt (g.add x y)
  rw [f.map_add_left, f.map_add_right, f.map_add_right, f.alt, f.alt,
      m.zero_add, add_zero] at h
  exact h

private def sumNeg (u : g.Carrier × m.Carrier) : g.Carrier × m.Carrier :=
  (g.neg u.1, m.neg u.2)

private theorem sumAdd_assoc (u v w : g.Carrier × m.Carrier) :
    sumAdd (sumAdd u v) w = sumAdd u (sumAdd v w) :=
  Prod.ext (g.add_assoc _ _ _) (m.add_assoc _ _ _)

private theorem sumAdd_comm (u v : g.Carrier × m.Carrier) :
    sumAdd u v = sumAdd v u :=
  Prod.ext (g.add_comm _ _) (m.add_comm _ _)

private theorem sumZero_add (u : g.Carrier × m.Carrier) :
    sumAdd (sumZero g m) u = u :=
  Prod.ext (g.zero_add _) (m.zero_add _)

private theorem sumAdd_zero (u : g.Carrier × m.Carrier) :
    sumAdd u (sumZero g m) = u :=
  Prod.ext (add_zero _) (add_zero _)

private theorem sumAdd_neg (u : g.Carrier × m.Carrier) :
    sumAdd u (sumNeg u) = sumZero g m :=
  Prod.ext (g.add_neg _) (m.add_neg _)

private theorem sumNeg_add (u : g.Carrier × m.Carrier) :
    sumAdd (sumNeg u) u = sumZero g m :=
  Prod.ext (neg_add _) (neg_add _)

private theorem sumAdd_left_cancel {u v w : g.Carrier × m.Carrier}
    (h : sumAdd w u = sumAdd w v) : u = v :=
  Prod.ext (add_left_cancel (congrArg Prod.fst h)) (add_left_cancel (congrArg Prod.snd h))

private theorem sumAdd_right_cancel {u v w : g.Carrier × m.Carrier}
    (h : sumAdd u w = sumAdd v w) : u = v :=
  Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))

private theorem sum_eq_neg_of_add_eq_zero {u v : g.Carrier × m.Carrier}
    (h : sumAdd u v = sumZero g m) : u = sumNeg v :=
  Prod.ext (eq_neg_of_add_eq_zero (congrArg Prod.fst h))
    (eq_neg_of_add_eq_zero (congrArg Prod.snd h))

private theorem sumAdd_add_add_comm (a b c d : g.Carrier × m.Carrier) :
    sumAdd (sumAdd a b) (sumAdd c d) = sumAdd (sumAdd a c) (sumAdd b d) :=
  Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

private theorem sumAdd3_comm (a₁ a₂ b₁ b₂ c₁ c₂ : g.Carrier × m.Carrier) :
    sumAdd (sumAdd (sumAdd a₁ a₂) (sumAdd b₁ b₂)) (sumAdd c₁ c₂) =
    sumAdd (sumAdd (sumAdd a₁ b₁) c₁) (sumAdd (sumAdd a₂ b₂) c₂) :=
  Prod.ext (add3_comm _ _ _ _ _ _) (add3_comm _ _ _ _ _ _)

private theorem br_zero_left (B : CompatBracket g m) (v : g.Carrier × m.Carrier) :
    B.br (sumZero g m) v = sumZero g m := by
  have h := B.br_add_left (sumZero g m) (sumZero g m) v
  rw [sumZero_add] at h
  have h2 : sumAdd (B.br (sumZero g m) v) (sumZero g m) =
      sumAdd (B.br (sumZero g m) v) (B.br (sumZero g m) v) := by
    rw [sumAdd_zero]; exact h
  exact (sumAdd_left_cancel h2).symm

private theorem br_zero_right (B : CompatBracket g m) (u : g.Carrier × m.Carrier) :
    B.br u (sumZero g m) = sumZero g m := by
  have h := B.br_add_right u (sumZero g m) (sumZero g m)
  rw [sumZero_add] at h
  have h2 : sumAdd (B.br u (sumZero g m)) (sumZero g m) =
      sumAdd (B.br u (sumZero g m)) (B.br u (sumZero g m)) := by
    rw [sumAdd_zero]; exact h
  exact (sumAdd_left_cancel h2).symm

private theorem br_antisymm (B : CompatBracket g m) (u v : g.Carrier × m.Carrier) :
    B.br u v = sumNeg (B.br v u) := by
  apply sum_eq_neg_of_add_eq_zero
  have h := B.br_self (sumAdd u v)
  rw [B.br_add_left, B.br_add_right, B.br_add_right, B.br_self, B.br_self,
      sumZero_add, sumAdd_zero] at h
  exact h

private theorem br_neg_left (B : CompatBracket g m) (u v : g.Carrier × m.Carrier) :
    B.br (sumNeg u) v = sumNeg (B.br u v) := by
  apply sum_eq_neg_of_add_eq_zero
  rw [← B.br_add_left, sumNeg_add, br_zero_left]

private theorem br_neg_right (B : CompatBracket g m) (u v : g.Carrier × m.Carrier) :
    B.br u (sumNeg v) = sumNeg (B.br u v) := by
  apply sum_eq_neg_of_add_eq_zero
  rw [← B.br_add_right, sumNeg_add, br_zero_right]

private theorem bilin_ext {f₁ f₂ : BilinMap g m k} (h : ∀ x y, f₁.toFun x y = f₂.toFun x y) :
    f₁ = f₂ := by
  cases f₁; cases f₂
  have hf : _ = _ := funext fun x => funext fun y => h x y
  congr

private theorem altBilin_ext {f₁ f₂ : AltBilinMap g m} (h : ∀ x y, f₁.toFun x y = f₂.toFun x y) :
    f₁ = f₂ := by
  cases f₁ with | mk b₁ _ =>
  cases f₂ with | mk b₂ _ =>
  have hb : b₁ = b₂ := bilin_ext h
  subst hb
  rfl

private theorem compatBracket_ext {B₁ B₂ : CompatBracket g m}
    (h : ∀ u v, B₁.br u v = B₂.br u v) : B₁ = B₂ := by
  cases B₁; cases B₂
  have hb : _ = _ := funext fun u => funext fun v => h u v
  congr

private theorem doubleDatum_ext {D₁ D₂ : DoubleTwistedDatum g m}
    (hα : ∀ x a, D₁.α.toFun x a = D₂.α.toFun x a)
    (hβ : ∀ a x, D₁.β.toFun a x = D₂.β.toFun a x)
    (hθ : ∀ x y, D₁.θ.toFun x y = D₂.θ.toFun x y)
    (hω : ∀ a b, D₁.ω.toFun a b = D₂.ω.toFun a b) : D₁ = D₂ := by
  cases D₁ with | mk r₁ _ =>
  cases D₂ with | mk r₂ _ =>
  cases r₁; cases r₂
  have h1 : _ = _ := bilin_ext hα
  have h2 : _ = _ := bilin_ext hβ
  have h3 : _ = _ := altBilin_ext hθ
  have h4 : _ = _ := altBilin_ext hω
  subst h1; subst h2; subst h3; subst h4
  rfl

end BasicLemmas

/-! ### 2. Clause 1: `CompatBracket g m ≃ DoubleTwistedDatum g m` -/

section Clause1

variable {R : CommRingData} {g m : LieAlg R}

/-- The explicit bracket on `g × m` constructed from a raw 4-tuple `(α, β, θ, ω)`. -/
private def rawBracket (D : RawDoubleDatum g m) (u v : g.Carrier × m.Carrier) :
    g.Carrier × m.Carrier :=
  (g.add (g.add (g.bracket u.1 v.1) (g.neg (D.β.toFun v.2 u.1)))
     (g.add (D.β.toFun u.2 v.1) (D.ω.toFun u.2 v.2)),
   m.add (m.add (D.θ.toFun u.1 v.1) (D.α.toFun u.1 v.2))
     (m.add (m.neg (D.α.toFun v.1 u.2)) (m.bracket u.2 v.2)))

private theorem rawBracket_add_left (D : RawDoubleDatum g m) (u v w : g.Carrier × m.Carrier) :
    rawBracket D (sumAdd u v) w = sumAdd (rawBracket D u w) (rawBracket D v w) := by
  apply Prod.ext
  · dsimp only [rawBracket, sumAdd]
    rw [g.bracket_add_left, D.β.map_add_right, neg_add_rev, D.β.map_add_left, D.ω.map_add_left]
    exact add4_comm _ _ _ _ _ _ _ _
  · dsimp only [rawBracket, sumAdd]
    rw [D.θ.map_add_left, D.α.map_add_left, D.α.map_add_right, neg_add_rev, m.bracket_add_left]
    exact add4_comm _ _ _ _ _ _ _ _

private theorem rawBracket_add_right (D : RawDoubleDatum g m) (u v w : g.Carrier × m.Carrier) :
    rawBracket D u (sumAdd v w) = sumAdd (rawBracket D u v) (rawBracket D u w) := by
  apply Prod.ext
  · dsimp only [rawBracket, sumAdd]
    rw [g.bracket_add_right, D.β.map_add_left, neg_add_rev, D.β.map_add_right, D.ω.map_add_right]
    exact add4_comm _ _ _ _ _ _ _ _
  · dsimp only [rawBracket, sumAdd]
    rw [D.θ.map_add_right, D.α.map_add_right, D.α.map_add_left, neg_add_rev, m.bracket_add_right]
    exact add4_comm _ _ _ _ _ _ _ _

private theorem rawBracket_smul_left (D : RawDoubleDatum g m) (r : R.Carrier)
    (u v : g.Carrier × m.Carrier) :
    rawBracket D (sumSmul r u) v = sumSmul r (rawBracket D u v) := by
  apply Prod.ext
  · dsimp only [rawBracket, sumSmul]
    rw [g.bracket_smul_left, D.β.map_smul_right, ← smul_neg, D.β.map_smul_left, D.ω.map_smul_left]
    rw [← g.smul_add, ← g.smul_add, ← g.smul_add]
  · dsimp only [rawBracket, sumSmul]
    rw [D.θ.map_smul_left, D.α.map_smul_left, D.α.map_smul_right, ← smul_neg, m.bracket_smul_left]
    rw [← m.smul_add, ← m.smul_add, ← m.smul_add]

private theorem rawBracket_smul_right (D : RawDoubleDatum g m) (r : R.Carrier)
    (u v : g.Carrier × m.Carrier) :
    rawBracket D u (sumSmul r v) = sumSmul r (rawBracket D u v) := by
  apply Prod.ext
  · dsimp only [rawBracket, sumSmul]
    rw [g.bracket_smul_right, D.β.map_smul_left, ← smul_neg, D.β.map_smul_right, D.ω.map_smul_right]
    rw [← g.smul_add, ← g.smul_add, ← g.smul_add]
  · dsimp only [rawBracket, sumSmul]
    rw [D.θ.map_smul_right, D.α.map_smul_right, D.α.map_smul_left, ← smul_neg, m.bracket_smul_right]
    rw [← m.smul_add, ← m.smul_add, ← m.smul_add]

private theorem rawBracket_self (D : RawDoubleDatum g m) (u : g.Carrier × m.Carrier) :
    rawBracket D u u = sumZero g m := by
  apply Prod.ext
  · dsimp only [rawBracket, sumZero]
    rw [g.bracket_self, D.ω.alt, g.zero_add, add_zero, neg_add]
  · dsimp only [rawBracket, sumZero]
    rw [D.θ.alt, m.bracket_self, m.zero_add, add_zero, m.add_neg]

private theorem rawBracket_gg (D : RawDoubleDatum g m) (x y : g.Carrier) :
    rawBracket D (x, m.zero) (y, m.zero) = (g.bracket x y, D.θ.toFun x y) := by
  apply Prod.ext
  · dsimp only [rawBracket]
    rw [bilin_zero_left, neg_zero, add_zero, bilin_zero_left, bilin_zero_left, g.zero_add, add_zero]
  · dsimp only [rawBracket]
    rw [bilin_zero_right, add_zero, bilin_zero_right, neg_zero, bracket_zero_left, m.zero_add, add_zero]

private theorem rawBracket_gm (D : RawDoubleDatum g m) (x : g.Carrier) (a : m.Carrier) :
    rawBracket D (x, m.zero) (g.zero, a) = (g.neg (D.β.toFun a x), D.α.toFun x a) := by
  apply Prod.ext
  · dsimp only [rawBracket]
    rw [bracket_zero_right, g.zero_add, bilin_zero_left, bilin_zero_left, g.zero_add, add_zero]
  · dsimp only [rawBracket]
    rw [bilin_zero_right, m.zero_add, bilin_zero_left, neg_zero, bracket_zero_left, m.zero_add, add_zero]

private theorem rawBracket_mg (D : RawDoubleDatum g m) (a : m.Carrier) (x : g.Carrier) :
    rawBracket D (g.zero, a) (x, m.zero) = (D.β.toFun a x, m.neg (D.α.toFun x a)) := by
  apply Prod.ext
  · dsimp only [rawBracket]
    rw [bracket_zero_left, bilin_zero_left, neg_zero, g.zero_add, g.zero_add, bilin_zero_right, add_zero]
  · dsimp only [rawBracket]
    rw [bilin_zero_left, bilin_zero_left, m.zero_add, m.zero_add, bracket_zero_right, add_zero]

private theorem rawBracket_mm (D : RawDoubleDatum g m) (a b : m.Carrier) :
    rawBracket D (g.zero, a) (g.zero, b) = (D.ω.toFun a b, m.bracket a b) := by
  apply Prod.ext
  · dsimp only [rawBracket]
    rw [bracket_zero_left, bilin_zero_right, neg_zero, g.zero_add, g.zero_add, bilin_zero_right, g.zero_add]
  · dsimp only [rawBracket]
    rw [bilin_zero_left, bilin_zero_left, m.zero_add, m.zero_add, bilin_zero_left, neg_zero, m.zero_add]

private theorem rawBracket_g_pair (D : RawDoubleDatum g m) (x : g.Carrier) (v : g.Carrier × m.Carrier) :
    rawBracket D (x, m.zero) v =
      (g.add (g.bracket x v.1) (g.neg (D.β.toFun v.2 x)),
       m.add (D.θ.toFun x v.1) (D.α.toFun x v.2)) := by
  apply Prod.ext
  · dsimp only [rawBracket]
    rw [bilin_zero_left, bilin_zero_left, g.zero_add, add_zero]
  · dsimp only [rawBracket]
    rw [bilin_zero_right, neg_zero, bracket_zero_left, m.zero_add, add_zero]

private theorem rawBracket_m_pair (D : RawDoubleDatum g m) (a : m.Carrier) (v : g.Carrier × m.Carrier) :
    rawBracket D (g.zero, a) v =
      (g.add (D.β.toFun a v.1) (D.ω.toFun a v.2),
       m.add (m.neg (D.α.toFun v.1 a)) (m.bracket a v.2)) := by
  apply Prod.ext
  · dsimp only [rawBracket]
    rw [bracket_zero_left, bilin_zero_right, neg_zero, g.zero_add, g.zero_add]
  · dsimp only [rawBracket]
    rw [bilin_zero_left, bilin_zero_left, m.zero_add, m.zero_add]

private def rawJac (D : RawDoubleDatum g m) (u v w : g.Carrier × m.Carrier) :
    g.Carrier × m.Carrier :=
  sumAdd (sumAdd (rawBracket D u (rawBracket D v w)) (rawBracket D v (rawBracket D w u)))
    (rawBracket D w (rawBracket D u v))

private theorem rawJac_add_1 (D : RawDoubleDatum g m) (u₁ u₂ v w : g.Carrier × m.Carrier) :
    rawJac D (sumAdd u₁ u₂) v w = sumAdd (rawJac D u₁ v w) (rawJac D u₂ v w) := by
  dsimp only [rawJac]
  rw [rawBracket_add_left D u₁ u₂, rawBracket_add_right D w u₁ u₂, rawBracket_add_right D v,
      rawBracket_add_left D u₁ u₂, rawBracket_add_right D w]
  exact sumAdd3_comm _ _ _ _ _ _

private theorem rawJac_add_2 (D : RawDoubleDatum g m) (u v₁ v₂ w : g.Carrier × m.Carrier) :
    rawJac D u (sumAdd v₁ v₂) w = sumAdd (rawJac D u v₁ w) (rawJac D u v₂ w) := by
  dsimp only [rawJac]
  rw [rawBracket_add_left D v₁ v₂, rawBracket_add_right D u,
      rawBracket_add_left D v₁ v₂, rawBracket_add_right D u v₁ v₂, rawBracket_add_right D w]
  exact sumAdd3_comm _ _ _ _ _ _

private theorem rawJac_add_3 (D : RawDoubleDatum g m) (u v w₁ w₂ : g.Carrier × m.Carrier) :
    rawJac D u v (sumAdd w₁ w₂) = sumAdd (rawJac D u v w₁) (rawJac D u v w₂) := by
  dsimp only [rawJac]
  rw [rawBracket_add_right D v w₁ w₂, rawBracket_add_right D u,
      rawBracket_add_left D w₁ w₂, rawBracket_add_right D v, rawBracket_add_left D w₁ w₂]
  exact sumAdd3_comm _ _ _ _ _ _

private theorem rawJac_cyc (D : RawDoubleDatum g m) (u v w : g.Carrier × m.Carrier) :
    rawJac D u v w = rawJac D v w u := by
  dsimp only [rawJac]
  rw [sumAdd_assoc, sumAdd_comm (rawBracket D u (rawBracket D v w))]

private theorem rawJac_ggg (D : RawDoubleDatum g m) (x y z : g.Carrier) :
    rawJac D (x, m.zero) (y, m.zero) (z, m.zero) = sumZero g m ↔
    (g.add (g.add (D.β.toFun (D.θ.toFun y z) x) (D.β.toFun (D.θ.toFun z x) y))
        (D.β.toFun (D.θ.toFun x y) z) = g.zero) ∧
    (m.add
        (m.add
          (m.add (D.θ.toFun x (g.bracket y z)) (D.α.toFun x (D.θ.toFun y z)))
          (m.add (D.θ.toFun y (g.bracket z x)) (D.α.toFun y (D.θ.toFun z x))))
        (m.add (D.θ.toFun z (g.bracket x y)) (D.α.toFun z (D.θ.toFun x y))) = m.zero) := by
  dsimp only [rawJac]
  rw [rawBracket_gg, rawBracket_gg, rawBracket_gg,
      rawBracket_g_pair, rawBracket_g_pair, rawBracket_g_pair]
  dsimp only [sumAdd, sumZero]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    refine ⟨?_, h2⟩
    rw [add3_comm, g.jacobi, g.zero_add, ← neg_add_rev, ← neg_add_rev] at h1
    have h1' := congrArg g.neg h1
    rw [neg_neg, neg_zero] at h1'
    exact h1'
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · dsimp only
      rw [add3_comm, g.jacobi, g.zero_add, ← neg_add_rev, ← neg_add_rev, h1, neg_zero]
    · exact h2

private theorem rawJac_ggm (D : RawDoubleDatum g m) (x y : g.Carrier) (a : m.Carrier) :
    rawJac D (x, m.zero) (y, m.zero) (g.zero, a) = sumZero g m ↔
    (g.add
        (g.add
          (g.add (g.bracket x (g.neg (D.β.toFun a y))) (g.neg (D.β.toFun (D.α.toFun y a) x)))
          (g.add (g.bracket y (D.β.toFun a x)) (D.β.toFun (D.α.toFun x a) y)))
        (g.add (D.β.toFun a (g.bracket x y)) (D.ω.toFun a (D.θ.toFun x y))) = g.zero) ∧
    (m.add
        (m.add
          (m.add (D.θ.toFun x (g.neg (D.β.toFun a y))) (D.α.toFun x (D.α.toFun y a)))
          (m.add (D.θ.toFun y (D.β.toFun a x)) (m.neg (D.α.toFun y (D.α.toFun x a)))))
        (m.add (m.neg (D.α.toFun (g.bracket x y) a)) (m.bracket a (D.θ.toFun x y))) = m.zero) := by
  dsimp only [rawJac]
  rw [rawBracket_gm, rawBracket_mg, rawBracket_gg,
      rawBracket_g_pair, rawBracket_g_pair, rawBracket_m_pair]
  dsimp only [sumAdd, sumZero]
  rw [bilin_neg_left D.β, neg_neg, bilin_neg_right D.α]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 h2

private theorem rawJac_gmm (D : RawDoubleDatum g m) (x : g.Carrier) (a b : m.Carrier) :
    rawJac D (x, m.zero) (g.zero, a) (g.zero, b) = sumZero g m ↔
    (g.add
        (g.add
          (g.add (g.bracket x (D.ω.toFun a b)) (g.neg (D.β.toFun (m.bracket a b) x)))
          (g.add (D.β.toFun a (D.β.toFun b x)) (D.ω.toFun a (m.neg (D.α.toFun x b)))))
        (g.add (g.neg (D.β.toFun b (D.β.toFun a x))) (D.ω.toFun b (D.α.toFun x a))) = g.zero) ∧
    (m.add
        (m.add
          (m.add (D.θ.toFun x (D.ω.toFun a b)) (D.α.toFun x (m.bracket a b)))
          (m.add (m.neg (D.α.toFun (D.β.toFun b x) a)) (m.bracket a (m.neg (D.α.toFun x b)))))
        (m.add (D.α.toFun (D.β.toFun a x) b) (m.bracket b (D.α.toFun x a))) = m.zero) := by
  dsimp only [rawJac]
  rw [rawBracket_mm, rawBracket_mg, rawBracket_gm,
      rawBracket_g_pair, rawBracket_m_pair, rawBracket_m_pair]
  dsimp only [sumAdd, sumZero]
  rw [bilin_neg_right D.β, bilin_neg_left D.α, neg_neg]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 h2

private theorem rawJac_mmm (D : RawDoubleDatum g m) (a b c : m.Carrier) :
    rawJac D (g.zero, a) (g.zero, b) (g.zero, c) = sumZero g m ↔
    (g.add
        (g.add
          (g.add (D.β.toFun a (D.ω.toFun b c)) (D.ω.toFun a (m.bracket b c)))
          (g.add (D.β.toFun b (D.ω.toFun c a)) (D.ω.toFun b (m.bracket c a))))
        (g.add (D.β.toFun c (D.ω.toFun a b)) (D.ω.toFun c (m.bracket a b))) = g.zero) ∧
    (m.add (m.add (D.α.toFun (D.ω.toFun b c) a) (D.α.toFun (D.ω.toFun c a) b))
        (D.α.toFun (D.ω.toFun a b) c) = m.zero) := by
  dsimp only [rawJac]
  rw [rawBracket_mm, rawBracket_mm, rawBracket_mm,
      rawBracket_m_pair, rawBracket_m_pair, rawBracket_m_pair]
  dsimp only [sumAdd, sumZero]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    refine ⟨h1, ?_⟩
    rw [add3_comm, m.jacobi, add_zero, ← neg_add_rev, ← neg_add_rev] at h2
    have h2' := congrArg m.neg h2
    rw [neg_neg, neg_zero] at h2'
    exact h2'
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · exact h1
    · dsimp only
      rw [add3_comm, m.jacobi, add_zero, ← neg_add_rev, ← neg_add_rev, h2, neg_zero]

private theorem rawJac_all_of_datum (D : DoubleTwistedDatum g m)
    (u v w : g.Carrier × m.Carrier) :
    rawJac D.toRawDoubleDatum u v w = sumZero g m := by
  have h1 := D.jacobi_cond.1
  have h2 := D.jacobi_cond.2.1
  have h3 := D.jacobi_cond.2.2.1
  have h4 := D.jacobi_cond.2.2.2.1
  have h5 := D.jacobi_cond.2.2.2.2.1
  have h6 := D.jacobi_cond.2.2.2.2.2.1
  have h7 := D.jacobi_cond.2.2.2.2.2.2.1
  have h8 := D.jacobi_cond.2.2.2.2.2.2.2
  have hggg : ∀ x y z, rawJac D.toRawDoubleDatum (x, m.zero) (y, m.zero) (z, m.zero) = sumZero g m :=
    fun x y z => (rawJac_ggg D.toRawDoubleDatum x y z).mpr ⟨h1 x y z, h2 x y z⟩
  have hggm : ∀ x y a, rawJac D.toRawDoubleDatum (x, m.zero) (y, m.zero) (g.zero, a) = sumZero g m :=
    fun x y a => (rawJac_ggm D.toRawDoubleDatum x y a).mpr ⟨h3 x y a, h4 x y a⟩
  have hgmm : ∀ x a b, rawJac D.toRawDoubleDatum (x, m.zero) (g.zero, a) (g.zero, b) = sumZero g m :=
    fun x a b => (rawJac_gmm D.toRawDoubleDatum x a b).mpr ⟨h5 x a b, h6 x a b⟩
  have hmmm : ∀ a b c, rawJac D.toRawDoubleDatum (g.zero, a) (g.zero, b) (g.zero, c) = sumZero g m :=
    fun a b c => (rawJac_mmm D.toRawDoubleDatum a b c).mpr ⟨h7 a b c, h8 a b c⟩
  have hu : u = sumAdd (u.1, m.zero) (g.zero, u.2) :=
    Prod.ext (add_zero u.1).symm (m.zero_add u.2).symm
  have hv : v = sumAdd (v.1, m.zero) (g.zero, v.2) :=
    Prod.ext (add_zero v.1).symm (m.zero_add v.2).symm
  have hw : w = sumAdd (w.1, m.zero) (g.zero, w.2) :=
    Prod.ext (add_zero w.1).symm (m.zero_add w.2).symm
  rw [hu, hv, hw]
  rw [rawJac_add_1, rawJac_add_2, rawJac_add_2,
      rawJac_add_3, rawJac_add_3, rawJac_add_3, rawJac_add_3]
  rw [hggg, hggm, hgmm, hmmm]
  rw [rawJac_cyc D.toRawDoubleDatum (u.1, m.zero) (g.zero, v.2) (w.1, m.zero),
      rawJac_cyc D.toRawDoubleDatum (g.zero, v.2) (w.1, m.zero) (u.1, m.zero), hggm]
  rw [rawJac_cyc D.toRawDoubleDatum (g.zero, u.2) (v.1, m.zero) (w.1, m.zero), hggm]
  rw [rawJac_cyc D.toRawDoubleDatum (g.zero, u.2) (v.1, m.zero) (g.zero, w.2), hgmm]
  rw [rawJac_cyc D.toRawDoubleDatum (g.zero, u.2) (g.zero, v.2) (w.1, m.zero),
      rawJac_cyc D.toRawDoubleDatum (g.zero, v.2) (w.1, m.zero) (g.zero, u.2), hgmm]
  rw [sumZero_add, sumZero_add, sumZero_add]

/-- Extract the raw 4-tuple `(α, β, θ, ω)` from a `CompatBracket g m`. -/
private def bracketToRaw (B : CompatBracket g m) : RawDoubleDatum g m where
  α :=
    { toFun := fun x a => (B.br (x, m.zero) (g.zero, a)).2
      map_add_left := fun x y a => by
        have h := congrArg Prod.snd (B.br_add_left (x, m.zero) (y, m.zero) (g.zero, a))
        dsimp only [sumAdd] at h
        rw [m.zero_add] at h
        exact h
      map_add_right := fun x a b => by
        have h := congrArg Prod.snd (B.br_add_right (x, m.zero) (g.zero, a) (g.zero, b))
        dsimp only [sumAdd] at h
        rw [g.zero_add] at h
        exact h
      map_smul_left := fun r x a => by
        have h := congrArg Prod.snd (B.br_smul_left r (x, m.zero) (g.zero, a))
        dsimp only [sumSmul] at h
        rw [smul_zero] at h
        exact h
      map_smul_right := fun r x a => by
        have h := congrArg Prod.snd (B.br_smul_right r (x, m.zero) (g.zero, a))
        dsimp only [sumSmul] at h
        rw [smul_zero] at h
        exact h }
  β :=
    { toFun := fun a x => (B.br (g.zero, a) (x, m.zero)).1
      map_add_left := fun a b x => by
        have h := congrArg Prod.fst (B.br_add_left (g.zero, a) (g.zero, b) (x, m.zero))
        dsimp only [sumAdd] at h
        rw [g.zero_add] at h
        exact h
      map_add_right := fun a x y => by
        have h := congrArg Prod.fst (B.br_add_right (g.zero, a) (x, m.zero) (y, m.zero))
        dsimp only [sumAdd] at h
        rw [m.zero_add] at h
        exact h
      map_smul_left := fun r a x => by
        have h := congrArg Prod.fst (B.br_smul_left r (g.zero, a) (x, m.zero))
        dsimp only [sumSmul] at h
        rw [smul_zero] at h
        exact h
      map_smul_right := fun r a x => by
        have h := congrArg Prod.fst (B.br_smul_right r (g.zero, a) (x, m.zero))
        dsimp only [sumSmul] at h
        rw [smul_zero] at h
        exact h }
  θ :=
    { toFun := fun x y => (B.br (x, m.zero) (y, m.zero)).2
      map_add_left := fun x y z => by
        have h := congrArg Prod.snd (B.br_add_left (x, m.zero) (y, m.zero) (z, m.zero))
        dsimp only [sumAdd] at h
        rw [m.zero_add] at h
        exact h
      map_add_right := fun x y z => by
        have h := congrArg Prod.snd (B.br_add_right (x, m.zero) (y, m.zero) (z, m.zero))
        dsimp only [sumAdd] at h
        rw [m.zero_add] at h
        exact h
      map_smul_left := fun r x y => by
        have h := congrArg Prod.snd (B.br_smul_left r (x, m.zero) (y, m.zero))
        dsimp only [sumSmul] at h
        rw [smul_zero] at h
        exact h
      map_smul_right := fun r x y => by
        have h := congrArg Prod.snd (B.br_smul_right r (x, m.zero) (y, m.zero))
        dsimp only [sumSmul] at h
        rw [smul_zero] at h
        exact h
      alt := fun x => congrArg Prod.snd (B.br_self (x, m.zero)) }
  ω :=
    { toFun := fun a b => (B.br (g.zero, a) (g.zero, b)).1
      map_add_left := fun a b c => by
        have h := congrArg Prod.fst (B.br_add_left (g.zero, a) (g.zero, b) (g.zero, c))
        dsimp only [sumAdd] at h
        rw [g.zero_add] at h
        exact h
      map_add_right := fun a b c => by
        have h := congrArg Prod.fst (B.br_add_right (g.zero, a) (g.zero, b) (g.zero, c))
        dsimp only [sumAdd] at h
        rw [g.zero_add] at h
        exact h
      map_smul_left := fun r a b => by
        have h := congrArg Prod.fst (B.br_smul_left r (g.zero, a) (g.zero, b))
        dsimp only [sumSmul] at h
        rw [smul_zero] at h
        exact h
      map_smul_right := fun r a b => by
        have h := congrArg Prod.fst (B.br_smul_right r (g.zero, a) (g.zero, b))
        dsimp only [sumSmul] at h
        rw [smul_zero] at h
        exact h
      alt := fun a => congrArg Prod.fst (B.br_self (g.zero, a)) }

private theorem rawBracket_bracketToRaw (B : CompatBracket g m) (u v : g.Carrier × m.Carrier) :
    rawBracket (bracketToRaw B) u v = B.br u v := by
  have hu : u = sumAdd (u.1, m.zero) (g.zero, u.2) :=
    Prod.ext (add_zero u.1).symm (m.zero_add u.2).symm
  have hv : v = sumAdd (v.1, m.zero) (g.zero, v.2) :=
    Prod.ext (add_zero v.1).symm (m.zero_add v.2).symm
  conv => rhs; rw [hu, hv, B.br_add_left, B.br_add_right, B.br_add_right]
  apply Prod.ext
  · dsimp only [rawBracket, bracketToRaw, sumAdd]
    rw [B.compat_g]
    have hgm := congrArg Prod.fst (br_antisymm B (u.1, m.zero) (g.zero, v.2))
    dsimp only [sumNeg] at hgm
    rw [hgm]
  · dsimp only [rawBracket, bracketToRaw, sumAdd]
    rw [B.compat_m]
    have hmg := congrArg Prod.snd (br_antisymm B (g.zero, u.2) (v.1, m.zero))
    dsimp only [sumNeg] at hmg
    rw [hmg]

private def bracketToDatum (B : CompatBracket g m) : DoubleTwistedDatum g m where
  toRawDoubleDatum := bracketToRaw B
  jacobi_cond := by
    have hJ : ∀ u v w, rawJac (bracketToRaw B) u v w = sumZero g m := by
      intro u v w
      dsimp only [rawJac]
      rw [rawBracket_bracketToRaw, rawBracket_bracketToRaw, rawBracket_bracketToRaw,
          rawBracket_bracketToRaw, rawBracket_bracketToRaw, rawBracket_bracketToRaw]
      exact B.br_jacobi u v w
    exact
      ⟨fun x y z => ((rawJac_ggg _ x y z).mp (hJ _ _ _)).1,
       fun x y z => ((rawJac_ggg _ x y z).mp (hJ _ _ _)).2,
       fun x y a => ((rawJac_ggm _ x y a).mp (hJ _ _ _)).1,
       fun x y a => ((rawJac_ggm _ x y a).mp (hJ _ _ _)).2,
       fun x a b => ((rawJac_gmm _ x a b).mp (hJ _ _ _)).1,
       fun x a b => ((rawJac_gmm _ x a b).mp (hJ _ _ _)).2,
       fun a b c => ((rawJac_mmm _ a b c).mp (hJ _ _ _)).1,
       fun a b c => ((rawJac_mmm _ a b c).mp (hJ _ _ _)).2⟩

private def datumToBracket (D : DoubleTwistedDatum g m) : CompatBracket g m where
  br := rawBracket D.toRawDoubleDatum
  br_add_left := rawBracket_add_left D.toRawDoubleDatum
  br_add_right := rawBracket_add_right D.toRawDoubleDatum
  br_smul_left := rawBracket_smul_left D.toRawDoubleDatum
  br_smul_right := rawBracket_smul_right D.toRawDoubleDatum
  br_self := rawBracket_self D.toRawDoubleDatum
  br_jacobi := rawJac_all_of_datum D
  compat_g x y := congrArg Prod.fst (rawBracket_gg D.toRawDoubleDatum x y)
  compat_m a b := congrArg Prod.snd (rawBracket_mm D.toRawDoubleDatum a b)

private def compatBracketEquivDatum : CompatBracket g m ≃ DoubleTwistedDatum g m where
  toFun := bracketToDatum
  invFun := datumToBracket
  left_inv B := compatBracket_ext (fun u v => rawBracket_bracketToRaw B u v)
  right_inv D := doubleDatum_ext
    (fun x a => congrArg Prod.snd (rawBracket_gm D.toRawDoubleDatum x a))
    (fun a x => congrArg Prod.fst (rawBracket_mg D.toRawDoubleDatum a x))
    (fun x y => congrArg Prod.snd (rawBracket_gg D.toRawDoubleDatum x y))
    (fun a b => congrArg Prod.fst (rawBracket_mm D.toRawDoubleDatum a b))

end Clause1

/-! ### 3. Clause 2: Non-Abelian Extensions, `H^2_nab(g, m)`, and Abelian Reduction -/

section Clause2

variable {R : CommRingData} {g m : LieAlg R}

private def zeroBilin (g₁ g₂ g₃ : LieAlg R) : BilinMap g₁ g₂ g₃ where
  toFun _ _ := g₃.zero
  map_add_left _ _ _ := (g₃.zero_add g₃.zero).symm
  map_add_right _ _ _ := (g₃.zero_add g₃.zero).symm
  map_smul_left r _ _ := (smul_zero r).symm
  map_smul_right r _ _ := (smul_zero r).symm

private def zeroAltBilin (g₁ g₂ : LieAlg R) : AltBilinMap g₁ g₂ where
  toBilinMap := zeroBilin g₁ g₁ g₂
  alt _ := rfl

private theorem nonAbExt_ext {E₁ E₂ : NonAbExt g m}
    (h : ∀ u v, E₁.br u v = E₂.br u v) : E₁ = E₂ := by
  cases E₁ with | mk b₁ _ _ =>
  cases E₂ with | mk b₂ _ _ =>
  have hb : b₁ = b₂ := compatBracket_ext h
  subst hb
  rfl

private theorem nonAbCocycle_ext {C₁ C₂ : NonAbCocycle g m}
    (hα : ∀ x a, C₁.α.toFun x a = C₂.α.toFun x a)
    (hθ : ∀ x y, C₁.θ.toFun x y = C₂.θ.toFun x y) : C₁ = C₂ := by
  cases C₁; cases C₂
  have h1 : _ = _ := bilin_ext hα
  have h2 : _ = _ := altBilin_ext hθ
  subst h1; subst h2
  rfl

private def nonAbExtToCocycle (E : NonAbExt g m) : NonAbCocycle g m :=
  let D := bracketToDatum E.toCompatBracket
  have hβ0 : ∀ a x, D.β.toFun a x = g.zero := fun a x => by
    have h := congrArg Prod.fst (br_antisymm E.toCompatBracket (g.zero, a) (x, m.zero))
    dsimp only [sumNeg] at h
    dsimp only [D, bracketToDatum, bracketToRaw]
    rw [h, E.ideal_g, neg_zero]
  have hω0 : ∀ a b, D.ω.toFun a b = g.zero := fun a b => E.ideal_m a b
  { α := D.α
    θ := D.θ
    α_deriv := fun x a b => by
      have h6 := D.jacobi_cond.2.2.2.2.2.1 x a b
      rw [hω0, hβ0, hβ0, bilin_zero_right, bilin_zero_left, bilin_zero_left,
          m.zero_add, neg_zero, m.zero_add, m.zero_add,
          bracket_neg_right, bracket_antisymm b (D.α.toFun x a),
          m.add_assoc, ← neg_add_rev, m.add_comm (m.bracket a (D.α.toFun x b))] at h6
      exact eq_of_add_neg_eq_zero h6
    α_curv := fun x y a => by
      have h4 := D.jacobi_cond.2.2.2.1 x y a
      rw [hβ0, hβ0, neg_zero, bilin_zero_right, bilin_zero_right,
          m.zero_add, m.zero_add, bracket_antisymm a (D.θ.toFun x y),
          ← neg_add_rev] at h4
      exact eq_of_add_neg_eq_zero h4
    θ_cocycle := D.jacobi_cond.2.1 }

private def cocycleToDatum (C : NonAbCocycle g m) : DoubleTwistedDatum g m where
  α := C.α
  β := zeroBilin m g g
  θ := C.θ
  ω := zeroAltBilin m g
  jacobi_cond := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _; dsimp only [zeroBilin]; rw [g.zero_add, g.zero_add]
    · exact C.θ_cocycle
    · intro x y _; dsimp only [zeroBilin, zeroAltBilin]
      rw [neg_zero, bracket_zero_right, bracket_zero_right, g.zero_add, g.zero_add, g.zero_add]
    · intro x y a; dsimp only [zeroBilin]
      rw [neg_zero, bilin_zero_right, bilin_zero_right, m.zero_add, m.zero_add,
          bracket_antisymm a (C.θ.toFun x y), ← neg_add_rev]
      exact add_neg_eq_zero_of_eq (C.α_curv x y a)
    · intro x _ _; dsimp only [zeroBilin, zeroAltBilin]
      rw [bracket_zero_right, neg_zero, g.zero_add, g.zero_add, g.zero_add]
    · intro x a b; dsimp only [zeroBilin, zeroAltBilin]
      rw [bilin_zero_right, bilin_zero_left, bilin_zero_left, neg_zero,
          m.zero_add, m.zero_add, m.zero_add, bracket_neg_right,
          bracket_antisymm b (C.α.toFun x a), m.add_assoc, ← neg_add_rev,
          m.add_comm (m.bracket a (C.α.toFun x b))]
      exact add_neg_eq_zero_of_eq (C.α_deriv x a b)
    · intro _ _ _; dsimp only [zeroBilin, zeroAltBilin]
      rw [g.zero_add, g.zero_add, g.zero_add]
    · intro _ _ _; dsimp only [zeroAltBilin, zeroBilin]
      rw [bilin_zero_left, bilin_zero_left, bilin_zero_left, m.zero_add, m.zero_add]

private def cocycleToNonAbExt (C : NonAbCocycle g m) : NonAbExt g m where
  toCompatBracket := datumToBracket (cocycleToDatum C)
  ideal_g x a := by
    have h := congrArg Prod.fst (rawBracket_gm (cocycleToDatum C).toRawDoubleDatum x a)
    dsimp only [datumToBracket, cocycleToDatum, zeroBilin] at h
    rw [neg_zero] at h
    exact h
  ideal_m a b := congrArg Prod.fst (rawBracket_mm (cocycleToDatum C).toRawDoubleDatum a b)

private def nonAbExtEquivCocycle : NonAbExt g m ≃ NonAbCocycle g m where
  toFun := nonAbExtToCocycle
  invFun := cocycleToNonAbExt
  left_inv E := by
    apply nonAbExt_ext
    intro u v
    have hEq : (cocycleToDatum (nonAbExtToCocycle E)) = bracketToDatum E.toCompatBracket := by
      apply doubleDatum_ext
      · intro _ _; rfl
      · intro a x
        dsimp only [cocycleToDatum, zeroBilin, bracketToDatum, bracketToRaw]
        have h := congrArg Prod.fst (br_antisymm E.toCompatBracket (g.zero, a) (x, m.zero))
        dsimp only [sumNeg] at h
        rw [h, E.ideal_g, neg_zero]
      · intro _ _; rfl
      · intro a b; exact (E.ideal_m a b).symm
    change rawBracket (cocycleToDatum (nonAbExtToCocycle E)).toRawDoubleDatum u v = E.br u v
    rw [hEq]
    exact rawBracket_bracketToRaw E.toCompatBracket u v
  right_inv C := by
    apply nonAbCocycle_ext
    · intro x a
      exact congrArg Prod.snd (rawBracket_gm (cocycleToDatum C).toRawDoubleDatum x a)
    · intro x y
      exact congrArg Prod.snd (rawBracket_gg (cocycleToDatum C).toRawDoubleDatum x y)

private theorem cocycleToNonAbExt_br (C : NonAbCocycle g m) (u v : g.Carrier × m.Carrier) :
    (cocycleToNonAbExt C).br u v =
      (g.bracket u.1 v.1,
       m.add (m.add (C.θ.toFun u.1 v.1) (C.α.toFun u.1 v.2))
         (m.add (m.neg (C.α.toFun v.1 u.2)) (m.bracket u.2 v.2))) := by
  apply Prod.ext
  · dsimp only [cocycleToNonAbExt, datumToBracket, rawBracket, cocycleToDatum, zeroBilin, zeroAltBilin]
    rw [neg_zero, add_zero, g.zero_add, add_zero]
  · rfl

private theorem nonAbExtEquiv_iff_cocycleEquiv (C₁ C₂ : NonAbCocycle g m) :
    NonAbExtEquiv (cocycleToNonAbExt C₁) (cocycleToNonAbExt C₂) ↔
    NonAbCocycleEquiv C₁ C₂ := by
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, ?_, ?_⟩
    · intro x a
      have h := congrArg Prod.snd (hχ (x, m.zero) (g.zero, a))
      dsimp only at h
      rw [cocycleToNonAbExt_br, cocycleToNonAbExt_br] at h
      dsimp only at h
      rw [bracket_zero_right, lin_map_zero, add_zero,
          bilin_zero_right, m.zero_add, bilin_zero_left, neg_zero, bracket_zero_left,
          m.zero_add, add_zero, m.zero_add, add_zero,
          bilin_zero_right, m.zero_add, bilin_zero_left, neg_zero, m.zero_add] at h
      exact h
    · intro x y
      have h := congrArg Prod.snd (hχ (x, m.zero) (y, m.zero))
      dsimp only at h
      rw [cocycleToNonAbExt_br, cocycleToNonAbExt_br] at h
      dsimp only at h
      rw [bilin_zero_right, add_zero, bilin_zero_right, neg_zero, bracket_zero_left,
          m.zero_add, add_zero, m.zero_add, m.zero_add,
          ← m.add_assoc (m.add (C₂.θ.toFun x y) (C₂.α.toFun x (χ.toFun y))),
          m.add_assoc (C₂.θ.toFun x y)] at h
      exact h
  · rintro ⟨χ, hα, hθ⟩
    refine ⟨χ, ?_⟩
    intro u v
    apply Prod.ext
    · dsimp only
      rw [cocycleToNonAbExt_br, cocycleToNonAbExt_br]
    · dsimp only
      rw [cocycleToNonAbExt_br, cocycleToNonAbExt_br]
      dsimp only
      rw [C₂.α.map_add_right, C₂.α.map_add_right, neg_add_rev,
          m.bracket_add_left, m.bracket_add_right, m.bracket_add_right]
      rw [hα u.1 v.2, hα v.1 u.2, neg_add_rev]
      have hsw : m.neg (m.bracket (χ.toFun v.1) u.2) = m.bracket u.2 (χ.toFun v.1) := by
        rw [bracket_antisymm (χ.toFun v.1) u.2, neg_neg]
      rw [hsw]
      have hlhs :
          m.add
            (m.add
              (m.add (C₁.θ.toFun u.1 v.1) (m.add (C₂.α.toFun u.1 v.2) (m.bracket (χ.toFun u.1) v.2)))
              (m.add (m.add (m.neg (C₂.α.toFun v.1 u.2)) (m.bracket u.2 (χ.toFun v.1)))
                (m.bracket u.2 v.2)))
            (χ.toFun (g.bracket u.1 v.1)) =
          m.add
            (m.add (C₁.θ.toFun u.1 v.1) (χ.toFun (g.bracket u.1 v.1)))
            (m.add
              (m.add (C₂.α.toFun u.1 v.2) (m.neg (C₂.α.toFun v.1 u.2)))
              (m.add (m.add (m.bracket u.2 v.2) (m.bracket u.2 (χ.toFun v.1)))
                (m.bracket (χ.toFun u.1) v.2))) := by
        rw [m.add_comm _ (χ.toFun (g.bracket u.1 v.1)),
            ← m.add_assoc (χ.toFun (g.bracket u.1 v.1)),
            ← m.add_assoc (χ.toFun (g.bracket u.1 v.1)),
            m.add_comm (χ.toFun (g.bracket u.1 v.1)) (C₁.θ.toFun u.1 v.1),
            m.add_assoc (m.add (C₁.θ.toFun u.1 v.1) (χ.toFun (g.bracket u.1 v.1)))]
        congr 1
        rw [m.add_assoc (C₂.α.toFun u.1 v.2),
            m.add_comm (m.bracket (χ.toFun u.1) v.2),
            m.add_assoc (m.neg (C₂.α.toFun v.1 u.2)),
            ← m.add_assoc (C₂.α.toFun u.1 v.2),
            ← m.add_assoc (C₂.α.toFun u.1 v.2) (m.neg (C₂.α.toFun v.1 u.2)),
            m.add_assoc (m.add (C₂.α.toFun u.1 v.2) (m.neg (C₂.α.toFun v.1 u.2))),
            m.add_comm (m.bracket u.2 (χ.toFun v.1)) (m.bracket u.2 v.2)]
      rw [hlhs, hθ u.1 v.1]
      generalize C₂.θ.toFun u.1 v.1 = t
      generalize C₂.α.toFun u.1 v.2 = a1
      generalize C₂.α.toFun u.1 (χ.toFun v.1) = a2
      generalize m.neg (C₂.α.toFun v.1 u.2) = b1
      generalize m.neg (C₂.α.toFun v.1 (χ.toFun u.1)) = b2
      generalize m.add (m.bracket u.2 v.2) (m.bracket u.2 (χ.toFun v.1)) = c1
      generalize m.bracket (χ.toFun u.1) v.2 = c2
      generalize m.bracket (χ.toFun u.1) (χ.toFun v.1) = c3
      rw [add_add_add_comm (m.add t (m.add a2 b2)) c3 (m.add a1 b1) (m.add c1 c2),
          m.add_assoc t (m.add a2 b2) (m.add a1 b1),
          add_add_add_comm a2 b2 a1 b1, m.add_comm a2 a1, m.add_comm b2 b1,
          ← m.add_assoc t (m.add a1 a2) (m.add b1 b2),
          m.add_assoc (m.add t (m.add a1 a2)) (m.add b1 b2),
          m.add_comm c3 (m.add c1 c2), m.add_assoc c1 c2 c3]

private def extClassEquivH2Nab : ExtClass g m ≃ H2Nab g m where
  toFun := Quot.lift
    (fun E => Quot.mk (@NonAbCocycleEquiv R g m) (nonAbExtToCocycle E))
    (fun E₁ E₂ h => by
      apply Quot.sound
      rw [← nonAbExtEquiv_iff_cocycleEquiv]
      change NonAbExtEquiv (nonAbExtEquivCocycle.invFun (nonAbExtEquivCocycle.toFun E₁))
        (nonAbExtEquivCocycle.invFun (nonAbExtEquivCocycle.toFun E₂))
      rw [nonAbExtEquivCocycle.left_inv E₁, nonAbExtEquivCocycle.left_inv E₂]
      exact h)
  invFun := Quot.lift
    (fun C => Quot.mk (@NonAbExtEquiv R g m) (cocycleToNonAbExt C))
    (fun C₁ C₂ h => by
      apply Quot.sound
      exact (nonAbExtEquiv_iff_cocycleEquiv C₁ C₂).mpr h)
  left_inv := Quot.ind fun E => congrArg (Quot.mk _) (nonAbExtEquivCocycle.left_inv E)
  right_inv := Quot.ind fun C => congrArg (Quot.mk _) (nonAbExtEquivCocycle.right_inv C)

private theorem abelian_reduction (hab : ∀ a b : m.Carrier, m.bracket a b = m.zero) :
    ∃ e : NonAbCocycle g m ≃ CECocycle g m,
      ∀ C₁ C₂, NonAbCocycleEquiv C₁ C₂ ↔ CECocycleEquiv (e C₁) (e C₂) := by
  let e : NonAbCocycle g m ≃ CECocycle g m :=
    { toFun := fun C =>
        { α := C.α
          θ := C.θ
          α_act := fun x y a => by
            have h := C.α_curv x y a
            rw [hab, add_zero] at h
            exact h
          θ_cocycle := C.θ_cocycle }
      invFun := fun C =>
        { α := C.α
          θ := C.θ
          α_deriv := fun x a b => by rw [hab, hab, hab, m.zero_add]; exact bilin_zero_right C.α x
          α_curv := fun x y a => by rw [hab, add_zero]; exact C.α_act x y a
          θ_cocycle := C.θ_cocycle }
      left_inv := fun C => nonAbCocycle_ext (fun _ _ => rfl) (fun _ _ => rfl)
      right_inv := fun C => by
        cases C
        rfl }
  refine ⟨e, fun C₁ C₂ => ?_⟩
  constructor
  · rintro ⟨χ, hα, hθ⟩
    refine ⟨fun x a => ?_, ⟨χ, fun x y => ?_⟩⟩
    · have h := hα x a; rw [hab, add_zero] at h; exact h
    · have h := hθ x y; rw [hab, add_zero] at h; exact h
  · rintro ⟨hα, ⟨χ, hθ⟩⟩
    refine ⟨χ, fun x a => ?_, fun x y => ?_⟩
    · rw [hab, add_zero]; exact hα x a
    · rw [hab, add_zero]; exact hθ x y

end Clause2

/-! ### 4. Clause 3: `SubalgCompatBracket g m ≃ MatchedPair g m` -/

section Clause3

variable {R : CommRingData} {g m : LieAlg R}

private theorem subalgBracket_ext {B₁ B₂ : SubalgCompatBracket g m}
    (h : ∀ u v, B₁.br u v = B₂.br u v) : B₁ = B₂ := by
  cases B₁ with | mk b₁ _ _ =>
  cases B₂ with | mk b₂ _ _ =>
  have hb : b₁ = b₂ := compatBracket_ext h
  subst hb
  rfl

private theorem matchedPair_ext {M₁ M₂ : MatchedPair g m}
    (hα : ∀ x a, M₁.α.toFun x a = M₂.α.toFun x a)
    (hβ : ∀ a x, M₁.β.toFun a x = M₂.β.toFun a x) : M₁ = M₂ := by
  cases M₁; cases M₂
  have h1 : _ = _ := bilin_ext hα
  have h2 : _ = _ := bilin_ext hβ
  subst h1; subst h2
  rfl

private def subalgToMatchedPair (B : SubalgCompatBracket g m) : MatchedPair g m :=
  let D := bracketToDatum B.toCompatBracket
  have hθ0 : ∀ x y, D.θ.toFun x y = m.zero := fun x y => B.subalg_g x y
  have hω0 : ∀ a b, D.ω.toFun a b = g.zero := fun a b => B.subalg_m a b
  { α := D.α
    β := D.β
    α_act := fun x y a => by
      have h4 := D.jacobi_cond.2.2.2.1 x y a
      rw [hθ0, hθ0, hθ0, m.zero_add, m.zero_add, bracket_zero_right, add_zero] at h4
      exact eq_of_add_neg_eq_zero h4
    β_act := fun a b x => by
      have h5 := D.jacobi_cond.2.2.2.2.1 x a b
      rw [hω0, hω0, hω0, bracket_zero_right, g.zero_add, add_zero, add_zero,
          g.add_comm (g.neg (D.β.toFun (m.bracket a b) x)), g.add_assoc,
          g.add_comm (g.neg (D.β.toFun (m.bracket a b) x)), ← g.add_assoc] at h5
      exact eq_of_add_neg_eq_zero h5
    compat_α := fun x a b => by
      have h6 := D.jacobi_cond.2.2.2.2.2.1 x a b
      rw [hθ0, m.zero_add, bracket_neg_right, bracket_antisymm b (D.α.toFun x a)] at h6
      have h6' :
          m.add (D.α.toFun x (m.bracket a b))
            (m.neg
              (m.add (m.add (m.bracket (D.α.toFun x a) b) (m.bracket a (D.α.toFun x b)))
                (m.add (D.α.toFun (D.β.toFun b x) a) (m.neg (D.α.toFun (D.β.toFun a x) b))))) =
          m.zero := by
        rw [neg_add_rev, neg_add_rev, neg_add_rev, neg_neg]
        rw [← h6, m.add_assoc (D.α.toFun x (m.bracket a b))]
        congr 1
        rw [add_add_add_comm (m.neg (D.α.toFun (D.β.toFun b x) a)),
            m.add_comm (m.add (m.neg (D.α.toFun (D.β.toFun b x) a)) _),
            m.add_comm (m.neg (m.bracket a (D.α.toFun x b)))]
      exact eq_of_add_neg_eq_zero h6'
    compat_β := fun a x y => by
      have h3 := D.jacobi_cond.2.2.1 x y a
      rw [hω0, add_zero, bracket_neg_right, bracket_antisymm y (D.β.toFun a x)] at h3
      have h3' :
          g.add (D.β.toFun a (g.bracket x y))
            (g.neg
              (g.add (g.add (g.bracket (D.β.toFun a x) y) (g.bracket x (D.β.toFun a y)))
                (g.add (D.β.toFun (D.α.toFun y a) x) (g.neg (D.β.toFun (D.α.toFun x a) y))))) =
          g.zero := by
        rw [neg_add_rev, neg_add_rev, neg_add_rev, neg_neg]
        rw [← h3, g.add_comm _ (D.β.toFun a (g.bracket x y))]
        congr 1
        rw [add_add_add_comm (g.neg (g.bracket x (D.β.toFun a y))),
            g.add_comm (g.neg (g.bracket x (D.β.toFun a y)))]
      exact eq_of_add_neg_eq_zero h3' }

private def matchedPairToDatum (M : MatchedPair g m) : DoubleTwistedDatum g m where
  α := M.α
  β := M.β
  θ := zeroAltBilin g m
  ω := zeroAltBilin m g
  jacobi_cond := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _; dsimp only [zeroAltBilin, zeroBilin]
      rw [bilin_zero_left, bilin_zero_left, bilin_zero_left, g.zero_add, g.zero_add]
    · intro _ _ _; dsimp only [zeroAltBilin, zeroBilin]
      rw [bilin_zero_right, bilin_zero_right, bilin_zero_right,
          m.zero_add, m.zero_add, m.zero_add]
    · intro x y a; dsimp only [zeroAltBilin, zeroBilin]
      rw [add_zero, bracket_neg_right, bracket_antisymm y (M.β.toFun a x)]
      have h := add_neg_eq_zero_of_eq (M.compat_β a x y)
      rw [neg_add_rev, neg_add_rev, neg_add_rev, neg_neg] at h
      rw [← h, g.add_comm _ (M.β.toFun a (g.bracket x y))]
      congr 1
      rw [add_add_add_comm (g.neg (g.bracket x (M.β.toFun a y))),
          g.add_comm (g.neg (g.bracket x (M.β.toFun a y)))]
    · intro x y a; dsimp only [zeroAltBilin, zeroBilin]
      rw [m.zero_add, m.zero_add, bracket_zero_right, add_zero]
      exact add_neg_eq_zero_of_eq (M.α_act x y a)
    · intro x a b; dsimp only [zeroAltBilin, zeroBilin]
      rw [bracket_zero_right, g.zero_add, add_zero, add_zero,
          g.add_comm (g.neg (M.β.toFun (m.bracket a b) x)), g.add_assoc,
          g.add_comm (g.neg (M.β.toFun (m.bracket a b) x)), ← g.add_assoc]
      exact add_neg_eq_zero_of_eq (M.β_act a b x)
    · intro x a b; dsimp only [zeroAltBilin, zeroBilin]
      rw [m.zero_add, bracket_neg_right, bracket_antisymm b (M.α.toFun x a)]
      have h := add_neg_eq_zero_of_eq (M.compat_α x a b)
      rw [neg_add_rev, neg_add_rev, neg_add_rev, neg_neg] at h
      rw [← h, m.add_assoc (M.α.toFun x (m.bracket a b))]
      congr 1
      rw [add_add_add_comm (m.neg (M.α.toFun (M.β.toFun b x) a)),
          m.add_comm (m.add (m.neg (M.α.toFun (M.β.toFun b x) a)) _),
          m.add_comm (m.neg (m.bracket a (M.α.toFun x b)))]
    · intro _ _ _; dsimp only [zeroAltBilin, zeroBilin]
      rw [bilin_zero_right, bilin_zero_right, bilin_zero_right,
          g.zero_add, g.zero_add, g.zero_add]
    · intro _ _ _; dsimp only [zeroAltBilin, zeroBilin]
      rw [bilin_zero_left, bilin_zero_left, bilin_zero_left, m.zero_add, m.zero_add]

private def matchedPairToSubalg (M : MatchedPair g m) : SubalgCompatBracket g m where
  toCompatBracket := datumToBracket (matchedPairToDatum M)
  subalg_g x y := congrArg Prod.snd (rawBracket_gg (matchedPairToDatum M).toRawDoubleDatum x y)
  subalg_m a b := congrArg Prod.fst (rawBracket_mm (matchedPairToDatum M).toRawDoubleDatum a b)

private def subalgEquivMatchedPair : SubalgCompatBracket g m ≃ MatchedPair g m where
  toFun := subalgToMatchedPair
  invFun := matchedPairToSubalg
  left_inv B := by
    apply subalgBracket_ext
    intro u v
    have hEq : matchedPairToDatum (subalgToMatchedPair B) = bracketToDatum B.toCompatBracket := by
      apply doubleDatum_ext
      · intro _ _; rfl
      · intro _ _; rfl
      · intro x y; exact (B.subalg_g x y).symm
      · intro a b; exact (B.subalg_m a b).symm
    change rawBracket (matchedPairToDatum (subalgToMatchedPair B)).toRawDoubleDatum u v = B.br u v
    rw [hEq]
    exact rawBracket_bracketToRaw B.toCompatBracket u v
  right_inv M := by
    apply matchedPair_ext
    · intro x a
      exact congrArg Prod.snd (rawBracket_gm (matchedPairToDatum M).toRawDoubleDatum x a)
    · intro a x
      exact congrArg Prod.fst (rawBracket_mg (matchedPairToDatum M).toRawDoubleDatum a x)

end Clause3

/-! ### 5. Clause 4: Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- Pure `Bool`-valued gauge invariant on `NonAbCocycle abelZ2 abelZ1`: checks whether
`α = 0` (by evaluating on the basis `(1, 0), (0, 1)` and `1`) and `θ((1, 0), (0, 1)) = 1`. -/
private def heisInv (C : NonAbCocycle abelZ2 abelZ1) : Bool :=
  (C.α.toFun (1, 0) 1 == 0) && (C.α.toFun (0, 1) 1 == 0) && (C.θ.toFun (1, 0) (0, 1) == 1)

private theorem abelZ2_bilin_zero_of_basis (f : BilinMap abelZ2 abelZ1 abelZ1)
    (h1 : f.toFun (1, 0) 1 = 0) (h2 : f.toFun (0, 1) 1 = 0) (x : Int × Int) (a : Int) :
    f.toFun x a = 0 := by
  have hx : x = abelZ2.add (abelZ2.smul x.1 (1, 0)) (abelZ2.smul x.2 (0, 1)) := by
    apply Prod.ext
    · dsimp only; rw [Int.mul_one, Int.mul_zero, Int.add_zero]
    · dsimp only; rw [Int.mul_zero, Int.mul_one, Int.zero_add]
  have ha : a = abelZ1.smul a 1 := by dsimp only; rw [Int.mul_one]
  conv => lhs; rw [hx, ha]
  rw [f.map_add_left, f.map_smul_left, f.map_smul_left,
      f.map_smul_right, f.map_smul_right, h1, h2]
  dsimp only
  simp only [Int.mul_zero]
  rfl

private theorem heisInv_respect (C₁ C₂ : NonAbCocycle abelZ2 abelZ1)
    (h : NonAbCocycleEquiv C₁ C₂) : heisInv C₁ = heisInv C₂ := by
  rcases h with ⟨χ, hα, hθ⟩
  have hα_eq : ∀ x a, C₁.α.toFun x a = C₂.α.toFun x a := fun x a => by
    have h1 := hα x a
    dsimp only at h1
    rw [Int.add_zero] at h1
    exact h1
  have hα1 : C₁.α.toFun (1, 0) 1 = C₂.α.toFun (1, 0) 1 := hα_eq (1, 0) 1
  have hα2 : C₁.α.toFun (0, 1) 1 = C₂.α.toFun (0, 1) 1 := hα_eq (0, 1) 1
  dsimp only [heisInv]
  rw [hα1, hα2]
  cases hb1 : (C₂.α.toFun (1, 0) 1 == 0)
  · rfl
  · cases hb2 : (C₂.α.toFun (0, 1) 1 == 0)
    · rfl
    · have hz1 : C₂.α.toFun (1, 0) 1 = 0 := eq_of_beq hb1
      have hz2 : C₂.α.toFun (0, 1) 1 = 0 := eq_of_beq hb2
      have hα0 : ∀ x a, C₂.α.toFun x a = 0 := abelZ2_bilin_zero_of_basis C₂.α hz1 hz2
      have hθ12 := hθ (1, 0) (0, 1)
      have hχ0 : χ.toFun (0, 0) = 0 := lin_map_zero χ
      dsimp only at hθ12
      rw [hχ0, hα0, hα0] at hθ12
      simp only [Int.add_zero, Int.neg_zero] at hθ12
      rw [hθ12]

private theorem witness_heisenberg_nontrivial :
    Quot.mk (@NonAbCocycleEquiv intRing abelZ2 abelZ1) heisenbergCocycle ≠
    Quot.mk (@NonAbCocycleEquiv intRing abelZ2 abelZ1) (trivialNonAbCocycle abelZ2 abelZ1) := by
  intro h
  have hinv := congrArg (Quot.lift heisInv heisInv_respect) h
  dsimp only [heisInv, heisenbergCocycle, trivialNonAbCocycle] at hinv
  cases hinv

private theorem witness_curvedAff_not_action :
    ∃ x y a,
      aff1Z.add (curvedAffCocycle.α.toFun x (curvedAffCocycle.α.toFun y a))
        (aff1Z.neg (curvedAffCocycle.α.toFun y (curvedAffCocycle.α.toFun x a))) ≠
      curvedAffCocycle.α.toFun (abelZ2.bracket x y) a := by
  refine ⟨(1, 0), (0, 1), (1, 0), ?_⟩
  intro h
  have h2 := congrArg Prod.snd h
  dsimp only [curvedAffCocycle] at h2
  cases h2

private theorem witness_matchedPair_nontrivial :
    nontrivialMatchedPairZ.α.toFun 1 1 ≠ 0 ∧ nontrivialMatchedPairZ.β.toFun 1 1 ≠ 0 := by
  constructor
  · intro h; cases h
  · intro h; cases h

private theorem witness_obstructed_not_datum : ¬ IsDoubleTwistedDatum obstructedRawDatum := by
  intro h
  have h1 := h.1 (1, 0, 0) (0, 1, 0) (0, 0, 1)
  have h3 := congrArg (fun t => t.2.2) h1
  dsimp only [obstructedRawDatum, obstructedMatchedPair, obstructedCocycle] at h3
  cases h3

end Witnesses

/-! ### 6. Main Proof Assembly -/

private theorem main_proof :
    (∀ (R : CommRingData) (g m : LieAlg R),
      Nonempty (CompatBracket g m ≃ DoubleTwistedDatum g m)) ∧
    (∀ (R : CommRingData) (g m : LieAlg R),
      Nonempty (NonAbExt g m ≃ NonAbCocycle g m) ∧
      Nonempty (ExtClass g m ≃ H2Nab g m) ∧
      ((∀ a b : m.Carrier, m.bracket a b = m.zero) →
        ∃ e : NonAbCocycle g m ≃ CECocycle g m,
          ∀ C₁ C₂, NonAbCocycleEquiv C₁ C₂ ↔ CECocycleEquiv (e C₁) (e C₂))) ∧
    (∀ (R : CommRingData) (g m : LieAlg R),
      Nonempty (SubalgCompatBracket g m ≃ MatchedPair g m)) ∧
    (Quot.mk (@NonAbCocycleEquiv intRing abelZ2 abelZ1) heisenbergCocycle ≠
      Quot.mk (@NonAbCocycleEquiv intRing abelZ2 abelZ1) (trivialNonAbCocycle abelZ2 abelZ1)) ∧
    (∃ x y a,
      aff1Z.add (curvedAffCocycle.α.toFun x (curvedAffCocycle.α.toFun y a))
        (aff1Z.neg (curvedAffCocycle.α.toFun y (curvedAffCocycle.α.toFun x a))) ≠
      curvedAffCocycle.α.toFun (abelZ2.bracket x y) a) ∧
    (nontrivialMatchedPairZ.α.toFun 1 1 ≠ 0 ∧ nontrivialMatchedPairZ.β.toFun 1 1 ≠ 0) ∧
    (¬ IsDoubleTwistedDatum obstructedRawDatum) :=
  ⟨fun _ _ _ => ⟨compatBracketEquivDatum⟩,
   fun _ _ _ => ⟨⟨nonAbExtEquivCocycle⟩, ⟨extClassEquivH2Nab⟩, abelian_reduction⟩,
   fun _ _ _ => ⟨subalgEquivMatchedPair⟩,
   witness_heisenberg_nontrivial,
   witness_curvedAff_not_action,
   witness_matchedPair_nontrivial,
   witness_obstructed_not_datum⟩

end OMA.P_mo_498432

theorem OMA.solution : type_of% @OMA.S_mo_498432.main :=
  OMA.P_mo_498432.main_proof
