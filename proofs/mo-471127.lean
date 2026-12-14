import OMAStatements.S_mo_471127

namespace OMA.S_mo_471127

section AbGrpHelpers

variable {A : RawAbGrp}

private theorem ab_add_zero (hA : IsAbGrp A) (x : A.car) : A.add x A.zero = x := by
  rw [hA.add_comm, hA.zero_add]

private theorem ab_neg_add (hA : IsAbGrp A) (x : A.car) : A.add (A.neg x) x = A.zero := by
  rw [hA.add_comm, hA.add_neg]

private theorem ab_add_left_cancel (hA : IsAbGrp A) {a b c : A.car}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← hA.add_assoc, ← hA.add_assoc, ab_neg_add hA, hA.zero_add, hA.zero_add] at h1
  exact h1

private theorem ab_eq_neg_of_add_eq_zero (hA : IsAbGrp A) {a b : A.car}
    (h : A.add a b = A.zero) : b = A.neg a := by
  apply ab_add_left_cancel hA (a := a)
  rw [h, hA.add_neg]

private theorem ab_neg_zero (hA : IsAbGrp A) : A.neg A.zero = A.zero :=
  (ab_eq_neg_of_add_eq_zero hA (hA.zero_add A.zero)).symm

private theorem ab_neg_neg (hA : IsAbGrp A) (x : A.car) : A.neg (A.neg x) = x :=
  (ab_eq_neg_of_add_eq_zero hA (ab_neg_add hA x)).symm

private theorem ab_neg_add_distrib (hA : IsAbGrp A) (a b : A.car) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_eq_neg_of_add_eq_zero hA
  rw [hA.add_assoc, ← hA.add_assoc b, hA.add_comm b (A.neg a), hA.add_assoc (A.neg a),
      hA.add_neg, ab_add_zero hA, hA.add_neg]

private theorem ab_add_add_add_comm (hA : IsAbGrp A) (a b c d : A.car) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [hA.add_assoc, ← hA.add_assoc b, hA.add_comm b c, hA.add_assoc c, ← hA.add_assoc]

private theorem ab_sub_self (hA : IsAbGrp A) (x : A.car) : abSub A x x = A.zero :=
  hA.add_neg x

private theorem ab_neg_sub (hA : IsAbGrp A) (a b : A.car) :
    A.neg (abSub A a b) = abSub A b a := by
  unfold abSub
  rw [ab_neg_add_distrib hA, ab_neg_neg hA, hA.add_comm]

private theorem ab_sub_add_sub (hA : IsAbGrp A) (a b c : A.car) :
    A.add (abSub A b a) (abSub A c b) = abSub A c a := by
  unfold abSub
  rw [hA.add_comm (A.add b (A.neg a)), hA.add_assoc c, ← hA.add_assoc (A.neg b),
      ab_neg_add hA, hA.zero_add]

private theorem ab_sub_add_distrib (hA : IsAbGrp A) (a b c d : A.car) :
    A.add (abSub A a b) (abSub A c d) = abSub A (A.add a c) (A.add b d) := by
  unfold abSub
  rw [ab_neg_add_distrib hA, ab_add_add_add_comm hA]

private theorem ab_eq_of_sub_eq_zero (hA : IsAbGrp A) {a b : A.car}
    (h : abSub A b a = A.zero) : a = b := by
  have h1 := congrArg (fun z => A.add z a) h
  dsimp [abSub] at h1
  rw [hA.add_assoc, ab_neg_add hA, ab_add_zero hA, hA.zero_add] at h1
  exact h1.symm

private theorem abFinSum_add (hA : IsAbGrp A) (f g : Nat → A.car) :
    ∀ k : Nat, abFinSum A (fun j => A.add (f j) (g j)) k =
      A.add (abFinSum A f k) (abFinSum A g k)
  | 0 => (hA.zero_add A.zero).symm
  | k + 1 => by
      dsimp [abFinSum]
      rw [abFinSum_add hA f g k, ab_add_add_add_comm hA]

private theorem abFinSum_sub (hA : IsAbGrp A) (f g : Nat → A.car) :
    ∀ k : Nat, abFinSum A (fun j => abSub A (f j) (g j)) k =
      abSub A (abFinSum A f k) (abFinSum A g k)
  | 0 => (ab_sub_self hA A.zero).symm
  | k + 1 => by
      dsimp [abFinSum]
      rw [abFinSum_sub hA f g k, ab_sub_add_distrib hA]

private theorem abFinSum_congr (f g : Nat → A.car) (h : ∀ j, f j = g j) :
    ∀ k : Nat, abFinSum A f k = abFinSum A g k
  | 0 => rfl
  | k + 1 => by
      dsimp [abFinSum]
      rw [abFinSum_congr f g h k, h k]

private theorem abFinSum_telescope_fwd (hA : IsAbGrp A) (f : Nat → A.car) :
    ∀ k : Nat, abFinSum A (fun j => abSub A (f (j + 1)) (f j)) k = abSub A (f k) (f 0)
  | 0 => (ab_sub_self hA (f 0)).symm
  | k + 1 => by
      dsimp [abFinSum]
      rw [abFinSum_telescope_fwd hA f k, ab_sub_add_sub hA]

private theorem abFinSum_telescope_bwd (hA : IsAbGrp A) (f : Nat → A.car) :
    ∀ k : Nat, abFinSum A (fun j => abSub A (f j) (f (j + 1))) k = abSub A (f 0) (f k)
  | 0 => (ab_sub_self hA (f 0)).symm
  | k + 1 => by
      dsimp [abFinSum]
      rw [abFinSum_telescope_bwd hA f k, hA.add_comm, ab_sub_add_sub hA]

end AbGrpHelpers

section Part1

private def grpIsoId (G : RawGrp) : GrpIso G G where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul := fun _ _ => rfl

private def grpIsoSymm {G₁ G₂ : RawGrp} (σ : GrpIso G₁ G₂) : GrpIso G₂ G₁ where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv
  map_mul := fun y₁ y₂ => by
    have h1 := σ.map_mul (σ.invFun y₁) (σ.invFun y₂)
    rw [σ.right_inv, σ.right_inv] at h1
    have h2 := congrArg σ.invFun h1
    rw [σ.left_inv] at h2
    exact h2.symm

private def grpIsoTrans {G₁ G₂ G₃ : RawGrp} (σ₁ : GrpIso G₁ G₂) (σ₂ : GrpIso G₂ G₃) :
    GrpIso G₁ G₃ where
  toFun := fun x => σ₂.toFun (σ₁.toFun x)
  invFun := fun z => σ₁.invFun (σ₂.invFun z)
  left_inv := fun x => by rw [σ₂.left_inv, σ₁.left_inv]
  right_inv := fun z => by rw [σ₁.right_inv, σ₂.right_inv]
  map_mul := fun x y => by rw [σ₁.map_mul, σ₂.map_mul]

private theorem coboundary_zero (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A)
    (a b c : G.car) :
    coboundary G A (fun _ _ => A.zero) a b c = A.zero := by
  dsimp [coboundary]
  rw [ab_sub_self hA, hA.zero_add]

private theorem coboundary_neg (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A)
    (η : G.car → G.car → A.car) (a b c : G.car) :
    coboundary G A (fun x y => A.neg (η x y)) a b c = A.neg (coboundary G A η a b c) := by
  dsimp [coboundary, abSub]
  rw [ab_neg_add_distrib hA, ab_neg_add_distrib hA, ab_neg_add_distrib hA]

private theorem coboundary_add (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A)
    (η₁ η₂ : G.car → G.car → A.car) (a b c : G.car) :
    coboundary G A (fun x y => A.add (η₁ x y) (η₂ x y)) a b c =
      A.add (coboundary G A η₁ a b c) (coboundary G A η₂ a b c) := by
  dsimp [coboundary]
  rw [← ab_sub_add_distrib hA, ← ab_sub_add_distrib hA, ab_add_add_add_comm hA]

private theorem coboundary_pullback {G₁ G₂ : RawGrp} (A : RawAbGrp) (σ : GrpIso G₁ G₂)
    (η : G₂.car → G₂.car → A.car) (a b c : G₁.car) :
    coboundary G₁ A (fun x y => η (σ.toFun x) (σ.toFun y)) a b c =
      coboundary G₂ A η (σ.toFun a) (σ.toFun b) (σ.toFun c) := by
  dsimp [coboundary]
  rw [σ.map_mul, σ.map_mul]

private theorem gauge_refl (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A)
    (ω : G.car → G.car → G.car → A.car) : GaugeEquiv G A ω ω :=
  ⟨fun _ _ => A.zero, fun a b c => by rw [ab_sub_self hA, coboundary_zero G A hA]⟩

private theorem gauge_symm (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A)
    {ω₁ ω₂ : G.car → G.car → G.car → A.car}
    (h : GaugeEquiv G A ω₁ ω₂) : GaugeEquiv G A ω₂ ω₁ := by
  rcases h with ⟨η, hη⟩
  refine ⟨fun x y => A.neg (η x y), fun a b c => ?_⟩
  rw [coboundary_neg G A hA, ← hη a b c, ab_neg_sub hA]

private theorem gauge_trans (G : RawGrp) (A : RawAbGrp) (hA : IsAbGrp A)
    {ω₁ ω₂ ω₃ : G.car → G.car → G.car → A.car}
    (h₁ : GaugeEquiv G A ω₁ ω₂) (h₂ : GaugeEquiv G A ω₂ ω₃) : GaugeEquiv G A ω₁ ω₃ := by
  rcases h₁ with ⟨η₁, hη₁⟩
  rcases h₂ with ⟨η₂, hη₂⟩
  refine ⟨fun x y => A.add (η₁ x y) (η₂ x y), fun a b c => ?_⟩
  rw [coboundary_add G A hA, ← hη₁ a b c, ← hη₂ a b c, ab_sub_add_sub hA]

private theorem monoidal_refl (A : RawAbGrp) (hA : IsAbGrp A) (C : PointedFusion A) :
    MonoidalEquiv C C :=
  ⟨grpIsoId C.G, gauge_refl C.G A hA C.ω⟩

private theorem monoidal_symm (A : RawAbGrp) (hA : IsAbGrp A)
    {C₁ C₂ : PointedFusion A} (h : MonoidalEquiv C₁ C₂) : MonoidalEquiv C₂ C₁ := by
  rcases h with ⟨σ, η, hη⟩
  refine ⟨grpIsoSymm σ, fun x y => A.neg (η (σ.invFun x) (σ.invFun y)), fun a b c => ?_⟩
  have h1 := hη (σ.invFun a) (σ.invFun b) (σ.invFun c)
  dsimp [pullback3] at h1 ⊢
  rw [σ.right_inv, σ.right_inv, σ.right_inv] at h1
  rw [coboundary_neg C₂.G A hA]
  have hpb := coboundary_pullback A (grpIsoSymm σ) η a b c
  dsimp [grpIsoSymm] at hpb ⊢
  rw [hpb, ← h1, ab_neg_sub hA]

private theorem monoidal_trans (A : RawAbGrp) (hA : IsAbGrp A)
    {C₁ C₂ C₃ : PointedFusion A}
    (h₁ : MonoidalEquiv C₁ C₂) (h₂ : MonoidalEquiv C₂ C₃) : MonoidalEquiv C₁ C₃ := by
  rcases h₁ with ⟨σ₁, η₁, hη₁⟩
  rcases h₂ with ⟨σ₂, η₂, hη₂⟩
  refine ⟨grpIsoTrans σ₁ σ₂,
    fun x y => A.add (η₁ x y) (η₂ (σ₁.toFun x) (σ₁.toFun y)), fun a b c => ?_⟩
  rw [coboundary_add C₁.G A hA, coboundary_pullback A σ₁ η₂ a b c,
      ← hη₁ a b c, ← hη₂ (σ₁.toFun a) (σ₁.toFun b) (σ₁.toFun c)]
  dsimp [pullback3, grpIsoTrans]
  exact (ab_sub_add_sub hA _ _ _).symm

private theorem cyclicTrace_gauge_inv (n : Nat) (hn : 0 < n) (A : RawAbGrp) (hA : IsAbGrp A)
    (ω₁ ω₂ : Fin n → Fin n → Fin n → A.car)
    (h : GaugeEquiv (cyclicGrp n hn) A ω₁ ω₂) :
    cyclicTrace n hn A ω₁ = cyclicTrace n hn A ω₂ := by
  rcases h with ⟨η, hη⟩
  apply ab_eq_of_sub_eq_zero hA
  unfold cyclicTrace
  rw [← abFinSum_sub hA]
  let oneF : Fin n := ⟨1 % n, Nat.mod_lt _ hn⟩
  let g : Nat → A.car := fun j => η ⟨j % n, Nat.mod_lt _ hn⟩ oneF
  let hfn : Nat → A.car := fun j => η oneF ⟨j % n, Nat.mod_lt _ hn⟩
  have hstep : ∀ j : Nat,
      abSub A (ω₂ oneF ⟨j % n, Nat.mod_lt _ hn⟩ oneF) (ω₁ oneF ⟨j % n, Nat.mod_lt _ hn⟩ oneF) =
        A.add (abSub A (g j) (g (j + 1))) (abSub A (hfn (j + 1)) (hfn j)) := by
    intro j
    rw [hη oneF ⟨j % n, Nat.mod_lt _ hn⟩ oneF]
    dsimp [coboundary, g, hfn, cyclicGrp, oneF]
    have hm1 : (1 % n + j % n) % n = (j + 1) % n := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_comm]
    have hm2 : (j % n + 1 % n) % n = (j + 1) % n := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
    have hf1 : (⟨(1 % n + j % n) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(j + 1) % n, Nat.mod_lt _ hn⟩ := Fin.ext hm1
    have hf2 : (⟨(j % n + 1 % n) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(j + 1) % n, Nat.mod_lt _ hn⟩ := Fin.ext hm2
    rw [hf1, hf2]
  rw [abFinSum_congr _ _ hstep n, abFinSum_add hA,
      abFinSum_telescope_bwd hA g n, abFinSum_telescope_fwd hA hfn n]
  have hmod : (⟨n % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0 % n, Nat.mod_lt _ hn⟩ :=
    Fin.ext (show n % n = 0 % n by rw [Nat.mod_self, Nat.zero_mod])
  have hg0 : g n = g 0 := congrArg (fun z => η z oneF) hmod
  have hh0 : hfn n = hfn 0 := congrArg (fun z => η oneF z) hmod
  rw [hg0, hh0, ab_sub_self hA, ab_sub_self hA, hA.zero_add]

private theorem proof_part1 : part1_hierarchy_and_invariants := by
  refine ⟨?_, ?_, ?_, ?_, ?_, cyclicTrace_gauge_inv⟩
  · intro G A hA
    exact ⟨gauge_refl G A hA, fun _ _ => gauge_symm G A hA, fun _ _ _ => gauge_trans G A hA⟩
  · intro A hA
    exact ⟨monoidal_refl A hA, fun _ _ => monoidal_symm A hA, fun _ _ _ => monoidal_trans A hA⟩
  · intro A
    exact ⟨fun C => ⟨grpIsoId C.G⟩,
      fun _ _ ⟨σ⟩ => ⟨grpIsoSymm σ⟩,
      fun _ _ _ ⟨σ₁⟩ ⟨σ₂⟩ => ⟨grpIsoTrans σ₁ σ₂⟩⟩
  · intro G A ω₁ ω₂ h
    exact ⟨grpIsoId G, h⟩
  · intro A C₁ C₂ ⟨σ, _⟩
    exact ⟨σ⟩

end Part1

section Part2

private theorem cyclicGrp_isGrp (n : Nat) (hn : 0 < n) : IsGrp (cyclicGrp n hn) where
  mul_assoc a b c := Fin.ext (by
    dsimp [cyclicGrp]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  one_mul a := Fin.ext (by
    dsimp [cyclicGrp]
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  mul_one a := Fin.ext (by
    dsimp [cyclicGrp]
    exact Nat.mod_eq_of_lt a.isLt)
  inv_mul a := Fin.ext (by
    dsimp [cyclicGrp]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self])
  mul_inv a := Fin.ext (by
    dsimp [cyclicGrp]
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self])

private theorem cyclicAbGrp_isAbGrp (n : Nat) (hn : 0 < n) : IsAbGrp (cyclicAbGrp n hn) where
  add_assoc a b c := Fin.ext (by
    dsimp [cyclicAbGrp]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  zero_add a := Fin.ext (by
    dsimp [cyclicAbGrp]
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_neg a := Fin.ext (by
    dsimp [cyclicAbGrp]
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self])
  add_comm a b := Fin.ext (by
    dsimp [cyclicAbGrp]
    rw [Nat.add_comm])

private theorem z2_auto_eq_id (σ : GrpIso (cyclicGrp 2 (by decide)) (cyclicGrp 2 (by decide))) :
    ∀ x : Fin 2, σ.toFun x = x := by
  have h0 : σ.toFun ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
    have hm := σ.map_mul ⟨0, by decide⟩ ⟨0, by decide⟩
    have hmul : (cyclicGrp 2 (by decide)).mul ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
    rw [hmul] at hm
    cases hval : σ.toFun ⟨0, by decide⟩ with
    | mk v hv =>
        rw [hval] at hm
        match v, hv with
        | 0, _ => rfl
        | 1, _ =>
            have hvaleq : 1 = (1 + 1) % 2 := congrArg Fin.val hm
            exact False.elim ((by decide : 1 ≠ (1 + 1) % 2) hvaleq)
  have h1 : σ.toFun ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
    cases hval : σ.toFun ⟨1, by decide⟩ with
    | mk v hv =>
        match v, hv with
        | 0, _ =>
            have heq : σ.toFun ⟨1, by decide⟩ = σ.toFun ⟨0, by decide⟩ := Eq.trans hval h0.symm
            have hcon := congrArg σ.invFun heq
            rw [σ.left_inv, σ.left_inv] at hcon
            cases hcon
        | 1, _ => rfl
  intro ⟨x, hx⟩
  match x, hx with
  | 0, _ => exact h0
  | 1, _ => exact h1

private theorem z2_not_gauge :
    ¬ GaugeEquiv (cyclicGrp 2 (by decide)) (cyclicAbGrp 2 (by decide)) vecZ2Triv.ω vecZ2Semion.ω := by
  intro h
  have htr := cyclicTrace_gauge_inv 2 (by decide) (cyclicAbGrp 2 (by decide))
    (cyclicAbGrp_isAbGrp 2 (by decide)) vecZ2Triv.ω vecZ2Semion.ω h
  cases htr

private theorem z2_not_monoidal : ¬ MonoidalEquiv vecZ2Triv vecZ2Semion := by
  intro ⟨σ, hgauge⟩
  have hid := z2_auto_eq_id σ
  have hpb : pullback3 σ.toFun vecZ2Semion.ω = vecZ2Semion.ω := by
    funext a b c
    dsimp [pullback3]
    rw [hid a, hid b, hid c]
  rw [hpb] at hgauge
  exact z2_not_gauge hgauge

private def sigmaZ5 : GrpIso (cyclicGrp 5 (by decide)) (cyclicGrp 5 (by decide)) where
  toFun := fun x => ⟨(2 * x.val) % 5, Nat.mod_lt _ (by decide)⟩
  invFun := fun y => ⟨(3 * y.val) % 5, Nat.mod_lt _ (by decide)⟩
  left_inv := by decide
  right_inv := by decide
  map_mul := by decide

private def etaZ5 (a b : Fin 5) : Fin 5 :=
  match a.val, b.val with
  | 1, 2 => ⟨3, by decide⟩
  | 1, 4 => ⟨2, by decide⟩
  | 2, 1 => ⟨3, by decide⟩
  | 2, 2 => ⟨1, by decide⟩
  | 2, 3 => ⟨2, by decide⟩
  | 2, 4 => ⟨4, by decide⟩
  | 3, 1 => ⟨3, by decide⟩
  | 3, 2 => ⟨3, by decide⟩
  | 3, 3 => ⟨1, by decide⟩
  | 3, 4 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

private theorem z5_monoidal : MonoidalEquiv vecZ5_1 vecZ5_4 :=
  monoidal_symm (cyclicAbGrp 5 (by decide)) (cyclicAbGrp_isAbGrp 5 (by decide))
    ⟨sigmaZ5, etaZ5, by decide⟩

private theorem z5_not_gauge :
    ¬ GaugeEquiv (cyclicGrp 5 (by decide)) (cyclicAbGrp 5 (by decide)) vecZ5_1.ω vecZ5_4.ω := by
  intro h
  have htr := cyclicTrace_gauge_inv 5 (by decide) (cyclicAbGrp 5 (by decide))
    (cyclicAbGrp_isAbGrp 5 (by decide)) vecZ5_1.ω vecZ5_4.ω h
  cases htr

private theorem proof_part2 : part2_strict_separations := by
  refine ⟨⟨cyclicGrp_isGrp 2 (by decide), fun a b c d => by revert a b c d; decide⟩,
    ⟨cyclicGrp_isGrp 2 (by decide), fun a b c d => by revert a b c d; decide⟩,
    ⟨grpIsoId (cyclicGrp 2 (by decide))⟩,
    z2_not_monoidal,
    z2_not_gauge,
    ⟨cyclicGrp_isGrp 5 (by decide), fun a b c d => by revert a b c d; decide⟩,
    ⟨cyclicGrp_isGrp 5 (by decide), fun a b c d => by revert a b c d; decide⟩,
    z5_monoidal,
    z5_not_gauge⟩

end Part2

end OMA.S_mo_471127

theorem OMA.solution : type_of% @OMA.S_mo_471127.main :=
  ⟨OMA.S_mo_471127.proof_part1, OMA.S_mo_471127.proof_part2⟩
