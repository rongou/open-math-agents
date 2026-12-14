import OMAStatements.S_mo_165755

namespace OMA.P_mo_165755

open OMA.S_mo_165755

section RingModHelpers

variable {K M : Type} (R : CommRingData K) (Mod : ModData R M)

private theorem r_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_mul_one (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_zero (a : K) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h1 : R.add (R.mul a R.zero) R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [r_add_zero]; exact h
  exact (r_add_left_cancel R h1).symm

private theorem r_zero_mul (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h := R.left_distrib a b (R.neg b)
  rw [R.add_neg, r_mul_zero] at h
  have h1 : R.add (R.mul a b) (R.mul a (R.neg b)) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [R.add_neg]; exact h.symm
  exact r_add_left_cancel R h1

private theorem r_neg_one_mul (a : K) : R.mul (R.neg R.one) a = R.neg a := by
  rw [R.mul_comm, r_mul_neg, r_mul_one]

private theorem m_add_zero (x : M) : Mod.add x Mod.zero = x := by
  rw [Mod.add_comm, Mod.zero_add]

private theorem m_neg_add (x : M) : Mod.add (Mod.neg x) x = Mod.zero := by
  rw [Mod.add_comm, Mod.add_neg]

private theorem m_add_left_cancel {x y z : M} (h : Mod.add x y = Mod.add x z) : y = z := by
  have h1 := congrArg (Mod.add (Mod.neg x)) h
  rw [← Mod.add_assoc, ← Mod.add_assoc, m_neg_add, Mod.zero_add, Mod.zero_add] at h1
  exact h1

private theorem m_smul_zero (a : K) : Mod.smul a Mod.zero = Mod.zero := by
  have h := Mod.smul_add a Mod.zero Mod.zero
  rw [Mod.zero_add] at h
  have h1 : Mod.add (Mod.smul a Mod.zero) Mod.zero =
      Mod.add (Mod.smul a Mod.zero) (Mod.smul a Mod.zero) := by
    rw [m_add_zero]; exact h
  exact (m_add_left_cancel R Mod h1).symm

private theorem m_zero_smul (x : M) : Mod.smul R.zero x = Mod.zero := by
  have h := Mod.add_smul R.zero R.zero x
  rw [R.zero_add] at h
  have h1 : Mod.add (Mod.smul R.zero x) Mod.zero =
      Mod.add (Mod.smul R.zero x) (Mod.smul R.zero x) := by
    rw [m_add_zero]; exact h
  exact (m_add_left_cancel R Mod h1).symm

private theorem m_neg_smul (a : K) (x : M) : Mod.smul (R.neg a) x = Mod.neg (Mod.smul a x) := by
  have h := Mod.add_smul a (R.neg a) x
  rw [R.add_neg, m_zero_smul] at h
  have h1 : Mod.add (Mod.smul a x) (Mod.smul (R.neg a) x) =
      Mod.add (Mod.smul a x) (Mod.neg (Mod.smul a x)) := by
    rw [Mod.add_neg]; exact h.symm
  exact m_add_left_cancel R Mod h1

private theorem m_neg_one_smul (x : M) : Mod.smul (R.neg R.one) x = Mod.neg x := by
  rw [m_neg_smul, Mod.smul_one]

private theorem add_map_zero {M₂ M₃ : Type} (Mod₂ : ModData R M₂) (Mod₃ : ModData R M₃)
    (D : M₂ → M₃) (hD : ∀ x y, D (Mod₂.add x y) = Mod₃.add (D x) (D y)) :
    D Mod₂.zero = Mod₃.zero := by
  have h := hD Mod₂.zero Mod₂.zero
  rw [Mod₂.zero_add] at h
  have h1 : Mod₃.add (D Mod₂.zero) Mod₃.zero = Mod₃.add (D Mod₂.zero) (D Mod₂.zero) := by
    rw [m_add_zero]; exact h
  exact (m_add_left_cancel R Mod₃ h1).symm

end RingModHelpers

section GrpCharHelpers

private theorem grp_mul_left_cancel {n : Nat} (G : FinGrp n) {a b c : Fin n}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_mul {n : Nat} (G : FinGrp n) (a b : Fin n) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_left_cancel G (a := G.mul a b)
  rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv, G.one_mul, G.mul_inv]

private theorem grp_inv_inv {n : Nat} (G : FinGrp n) (a : Fin n) :
    G.inv (G.inv a) = a := by
  apply grp_mul_left_cancel G (a := G.inv a)
  rw [G.mul_inv, G.inv_mul]

private theorem char_inv_mul {K : Type} {R : CommRingData K} {n : Nat} {G : FinGrp n}
    (φ : CharData R G) (g : Fin n) :
    R.mul (φ.val (G.inv g)) (φ.val g) = R.one := by
  rw [← φ.val_mul, G.inv_mul, φ.val_one]

end GrpCharHelpers

section MsumHelpers

variable {K M : Type} {R : CommRingData K} (Mod : ModData R M)

private theorem msum_congr {n : Nat} {f g : Fin n → M} (h : ∀ i, f i = g i) :
    msum Mod f = msum Mod g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [msum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem msum_add {n : Nat} (f g : Fin n → M) :
    msum Mod (fun i => Mod.add (f i) (g i)) = Mod.add (msum Mod f) (msum Mod g) := by
  induction n with
  | zero =>
    dsimp [msum]; exact (Mod.zero_add Mod.zero).symm
  | succ m ih =>
    dsimp [msum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [Mod.add_assoc, ← Mod.add_assoc (msum Mod (fun i => g i.castSucc)) (f (Fin.last m)),
        Mod.add_comm (msum Mod (fun i => g i.castSucc)) (f (Fin.last m)),
        Mod.add_assoc, ← Mod.add_assoc]

private theorem msum_smul {n : Nat} (c : K) (f : Fin n → M) :
    msum Mod (fun i => Mod.smul c (f i)) = Mod.smul c (msum Mod f) := by
  induction n with
  | zero =>
    dsimp [msum]; exact (m_smul_zero R Mod c).symm
  | succ m ih =>
    dsimp [msum]
    rw [ih (fun i => f i.castSucc), Mod.smul_add]

private theorem msum_const {n : Nat} (x : M) :
    msum Mod (fun _ : Fin n => x) = Mod.smul (natK R n) x := by
  induction n with
  | zero =>
    dsimp [msum, natK]; exact (m_zero_smul R Mod x).symm
  | succ m ih =>
    dsimp [msum, natK]
    rw [ih, Mod.add_smul, Mod.smul_one]

private theorem msum_act {n m : Nat} {G : FinGrp n} (A : RightModAction Mod G)
    (f : Fin m → M) (g : Fin n) :
    A.act (msum Mod f) g = msum Mod (fun i => A.act (f i) g) := by
  induction m with
  | zero =>
    dsimp [msum]
    have h := A.act_add Mod.zero Mod.zero g
    rw [Mod.zero_add] at h
    have h1 : Mod.add (A.act Mod.zero g) Mod.zero =
        Mod.add (A.act Mod.zero g) (A.act Mod.zero g) := by
      rw [m_add_zero]; exact h
    exact (m_add_left_cancel R Mod h1).symm
  | succ k ih =>
    dsimp [msum]
    rw [A.act_add, ih (fun i => f i.castSucc)]

private theorem msum_map {M₂ M₃ : Type} (Mod₂ : ModData R M₂) (Mod₃ : ModData R M₃)
    (D : M₂ → M₃) (hD : ∀ x y, D (Mod₂.add x y) = Mod₃.add (D x) (D y))
    {n : Nat} (f : Fin n → M₂) :
    D (msum Mod₂ f) = msum Mod₃ (fun i => D (f i)) := by
  induction n with
  | zero =>
    dsimp [msum]; exact add_map_zero R Mod₂ Mod₃ D hD
  | succ m ih =>
    dsimp [msum]
    rw [hD, ih (fun i => f i.castSucc)]

/-- Injection `Fin m → Fin (m + 1)` skipping index `k`. -/
private def skip {m : Nat} (k : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem skip_ne {m : Nat} (k : Fin (m + 1)) (i : Fin m) : skip k i ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [skip] at hv
  split at hv <;> (dsimp at hv; omega)

/-- Partial inverse of `skip k` on elements distinct from `k`. -/
private def unskip {m : Nat} (k : Fin (m + 1)) (x : Fin (m + 1)) (hx : x ≠ k) : Fin m :=
  if h : x.val < k.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ k.val := fun heq => hx (Fin.ext heq)
    omega⟩

private theorem skip_unskip {m : Nat} (k x : Fin (m + 1)) (hx : x ≠ k) :
    skip k (unskip k x hx) = x := by
  apply Fin.ext
  have hne : x.val ≠ k.val := fun heq => hx (Fin.ext heq)
  refine Decidable.byCases (p := x.val < k.val) (fun h => ?_) (fun h => ?_)
  · simp [unskip, skip, h]
  · have hgt : ¬ (x.val - 1 < k.val) := by omega
    simp [unskip, skip, h, hgt]
    omega

private theorem unskip_skip {m : Nat} (k : Fin (m + 1)) (i : Fin m) (h : skip k i ≠ k) :
    unskip k (skip k i) h = i := by
  apply Fin.ext
  refine Decidable.byCases (p := i.val < k.val) (fun hlt => ?_) (fun hlt => ?_)
  · simp [skip, unskip, hlt]
  · have hgt : ¬ (i.val + 1 < k.val) := by omega
    simp [skip, unskip, hlt, hgt]

private theorem msum_split_at {m : Nat} (k : Fin (m + 1)) (f : Fin (m + 1) → M) :
    msum Mod f = Mod.add (msum Mod (fun i : Fin m => f (skip k i))) (f k) := by
  induction m with
  | zero =>
    dsimp [msum]
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    rw [hk]; rfl
  | succ m ih =>
    refine Decidable.byCases (p := k.val = m + 1) (fun hlast => ?_) (fun hlast => ?_)
    · have hk : k = Fin.last (m + 1) := Fin.ext hlast
      rw [hk]
      change Mod.add (msum Mod (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) =
        Mod.add (msum Mod (fun i : Fin (m + 1) => f (skip (Fin.last (m + 1)) i))) (f (Fin.last (m + 1)))
      congr 1
      apply msum_congr
      intro i
      congr 1
      apply Fin.ext
      simp [skip, Fin.last, Fin.castSucc, i.isLt]
    · have hlt : k.val < m + 1 := by omega
      let k' : Fin (m + 1) := ⟨k.val, hlt⟩
      have hk' : k'.castSucc = k := Fin.ext rfl
      change Mod.add (msum Mod (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) =
        Mod.add (Mod.add (msum Mod (fun i : Fin m => f (skip k i.castSucc))) (f (skip k (Fin.last m)))) (f k)
      rw [ih k' (fun i => f i.castSucc)]
      rw [Mod.add_assoc, Mod.add_comm (f k'.castSucc) (f (Fin.last (m + 1))), ← Mod.add_assoc, hk']
      congr 1
      have h1 : msum Mod (fun i : Fin m => f (skip k' i).castSucc) =
          msum Mod (fun i : Fin m => f (skip k i.castSucc)) := by
        apply msum_congr
        intro i
        congr 1
        apply Fin.ext
        dsimp [skip, k', Fin.castSucc]
        split <;> rfl
      have h2 : skip k (Fin.last m) = Fin.last (m + 1) := by
        apply Fin.ext
        have hnot : ¬ (m < k.val) := by omega
        simp [skip, Fin.last, hnot]
      rw [h1, h2]

private theorem msum_perm {n : Nat} (f : Fin n → M) (π σ : Fin n → Fin n)
    (hπσ : ∀ i, π (σ i) = i) (hσπ : ∀ i, σ (π i) = i) :
    msum Mod (fun i => f (π i)) = msum Mod f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let k : Fin (m + 1) := π (Fin.last m)
    rw [msum_split_at Mod k f]
    dsimp [msum]
    congr 1
    have hπ_ne : ∀ i : Fin m, π i.castSucc ≠ k := by
      intro i h
      have h1 := congrArg σ h
      rw [hσπ, hσπ] at h1
      have hv := congrArg Fin.val h1
      dsimp [Fin.castSucc, Fin.last] at hv
      omega
    have hσ_lt : ∀ j : Fin m, (σ (skip k j)).val < m := by
      intro j
      have hne : σ (skip k j) ≠ Fin.last m := by
        intro h
        have h1 := congrArg π h
        rw [hπσ] at h1
        exact skip_ne k j h1
      have hv : (σ (skip k j)).val ≠ m := fun heq => hne (Fin.ext heq)
      have hlt := (σ (skip k j)).isLt
      omega
    let π' : Fin m → Fin m := fun i => unskip k (π i.castSucc) (hπ_ne i)
    let σ' : Fin m → Fin m := fun j => ⟨(σ (skip k j)).val, hσ_lt j⟩
    have hunskip_congr : ∀ (x y : Fin (m + 1)) (hxy : x = y) (hx : x ≠ k) (hy : y ≠ k),
        unskip k x hx = unskip k y hy := by
      intro x y hxy hx hy; subst hxy; rfl
    have hπ'σ' : ∀ j : Fin m, π' (σ' j) = j := by
      intro j
      dsimp [π', σ']
      rw [hunskip_congr _ _ (hπσ (skip k j)) _ (skip_ne k j), unskip_skip]
    have hσ'π' : ∀ i : Fin m, σ' (π' i) = i := by
      intro i
      apply Fin.ext
      dsimp [σ', π']
      rw [skip_unskip k (π i.castSucc) (hπ_ne i), hσπ]
      rfl
    have hcongr : msum Mod (fun i : Fin m => f (π i.castSucc)) =
        msum Mod (fun i : Fin m => f (skip k (π' i))) := by
      apply msum_congr
      intro i
      dsimp [π']
      rw [skip_unskip k (π i.castSucc) (hπ_ne i)]
    rw [hcongr]
    exact ih (fun j => f (skip k j)) π' σ' hπ'σ' hσ'π'

end MsumHelpers

section Part1

theorem part1 (K E : Type) (R : CommRingData K) (ModE : ModData R E) (k : Nat) :
    IsTensorial ModE k id ∧
    (∀ T₁ T₂, IsTensorial ModE k T₁ → IsTensorial ModE k T₂ →
      IsTensorial ModE k (fun v => T₁ (T₂ v))) ∧
    (∀ T, IsTensorial ModE k T → IsTensorial ModE (k + 1) (stabMap T)) ∧
    (∀ (T₁ T₂ : (Fin k → E) → (Fin k → E)) (v : Fin (k + 1) → E),
      stabMap (fun w => T₁ (T₂ w)) v = stabMap T₁ (stabMap T₂ v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα; exact hα
  · intro T₁ T₂ hT₁ hT₂ α hα
    exact hT₂ (fun v => α (T₁ v)) (hT₁ α hα)
  · intro T hT α hα
    have hstab_last : ∀ (v : Fin (k + 1) → E) (z : E),
        stabMap T (fun j => if j = Fin.last k then z else v j) =
          fun j => if j = Fin.last k then z else stabMap T v j := by
      intro v z
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [stabMap]
      · intro i
        have hne : i.castSucc ≠ Fin.last k := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [Fin.castSucc, Fin.last] at hv
          omega
        simp only [stabMap, Fin.lastCases_castSucc, hne, ite_false]
        congr 1
        funext l
        have hne' : l.castSucc ≠ Fin.last k := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [Fin.castSucc, Fin.last] at hv
          omega
        simp [hne']
    have hβ_mult : ∀ (e : E),
        IsMultilinear ModE k (fun w => α (Fin.lastCases e w)) := by
      intro e
      constructor
      · intro w i x y
        have hupd : ∀ z : E,
            Fin.lastCases e (fun j => if j = i then z else w j) =
              fun j => if j = i.castSucc then z else Fin.lastCases e w j := by
          intro z
          funext j
          refine Fin.lastCases ?_ ?_ j
          · have hne : Fin.last k ≠ i.castSucc := by
              intro h
              have hv := congrArg Fin.val h
              dsimp [Fin.castSucc, Fin.last] at hv
              omega
            simp [hne]
          · intro l
            refine Decidable.byCases (p := l = i) (fun hli => ?_) (fun hli => ?_)
            · subst hli; simp
            · have hne : l.castSucc ≠ i.castSucc := fun h => hli (Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h))
              simp [hli, hne]
        dsimp only; rw [hupd (ModE.add x y), hupd x, hupd y]
        exact hα.1 (Fin.lastCases e w) i.castSucc x y
      · intro w i a x
        have hupd : ∀ z : E,
            Fin.lastCases e (fun j => if j = i then z else w j) =
              fun j => if j = i.castSucc then z else Fin.lastCases e w j := by
          intro z
          funext j
          refine Fin.lastCases ?_ ?_ j
          · have hne : Fin.last k ≠ i.castSucc := by
              intro h
              have hv := congrArg Fin.val h
              dsimp [Fin.castSucc, Fin.last] at hv
              omega
            simp [hne]
          · intro l
            refine Decidable.byCases (p := l = i) (fun hli => ?_) (fun hli => ?_)
            · subst hli; simp
            · have hne : l.castSucc ≠ i.castSucc := fun h => hli (Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h))
              simp [hli, hne]
        dsimp only; rw [hupd (ModE.smul a x), hupd x]
        exact hα.2 (Fin.lastCases e w) i.castSucc a x
    have hstab_cast : ∀ (v : Fin (k + 1) → E) (i : Fin k) (z : E),
        stabMap T (fun j => if j = i.castSucc then z else v j) =
          Fin.lastCases (v (Fin.last k)) (T (fun l => if l = i then z else v l.castSucc)) := by
      intro v i z
      funext j
      refine Fin.lastCases ?_ ?_ j
      · have hne : Fin.last k ≠ i.castSucc := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [Fin.castSucc, Fin.last] at hv
          omega
        simp [stabMap, hne]
      · intro l
        simp only [stabMap, Fin.lastCases_castSucc]
        congr 1
        funext r
        refine Decidable.byCases (p := r = i) (fun hri => ?_) (fun hri => ?_)
        · subst hri; simp
        · have hne : r.castSucc ≠ i.castSucc := fun h => hri (Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) h))
          simp [hri, hne]
    constructor
    · intro v i x y
      refine Fin.lastCases ?_ ?_ i
      · dsimp only; rw [hstab_last v (ModE.add x y), hstab_last v x, hstab_last v y]
        exact hα.1 (stabMap T v) (Fin.last k) x y
      · intro i₀
        dsimp only; rw [hstab_cast v i₀ (ModE.add x y), hstab_cast v i₀ x, hstab_cast v i₀ y]
        exact (hT _ (hβ_mult (v (Fin.last k)))).1 (fun l => v l.castSucc) i₀ x y
    · intro v i a x
      refine Fin.lastCases ?_ ?_ i
      · dsimp only; rw [hstab_last v (ModE.smul a x), hstab_last v x]
        exact hα.2 (stabMap T v) (Fin.last k) a x
      · intro i₀
        dsimp only; rw [hstab_cast v i₀ (ModE.smul a x), hstab_cast v i₀ x]
        exact (hT _ (hβ_mult (v (Fin.last k)))).2 (fun l => v l.castSucc) i₀ a x
  · intro T₁ T₂ v
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [stabMap]
    · intro i
      simp only [stabMap, Fin.lastCases_castSucc]

end Part1

section Part2

variable {K M : Type} {R : CommRingData K} (Mod : ModData R M)
variable {n : Nat} (G : FinGrp n) (A : RightModAction Mod G) (φ : CharData R G) (invN : K)

private theorem reynolds_act (x : M) (h : Fin n) :
    reynolds Mod G A φ invN (A.act x h) = Mod.smul (φ.val h) (reynolds Mod G A φ invN x) := by
  dsimp [reynolds]
  have h1 : msum Mod (fun g => Mod.smul (φ.val (G.inv g)) (A.act (A.act x h) g)) =
      msum Mod (fun g => Mod.smul (φ.val h) (Mod.smul (φ.val (G.inv g)) (A.act x g))) := by
    have hperm := msum_perm Mod
      (fun g => Mod.smul (φ.val (G.inv g)) (A.act (A.act x h) g))
      (fun g => G.mul (G.inv h) g)
      (fun g => G.mul h g)
      (fun g => by rw [← G.mul_assoc, G.inv_mul, G.one_mul])
      (fun g => by rw [← G.mul_assoc, G.mul_inv, G.one_mul])
    rw [← hperm]
    apply msum_congr
    intro g
    rw [A.act_mul, ← G.mul_assoc, G.mul_inv, G.one_mul,
        grp_inv_mul, grp_inv_inv, φ.val_mul, R.mul_comm, Mod.smul_mul]
  rw [h1, msum_smul, ← Mod.smul_mul, R.mul_comm invN, Mod.smul_mul]

private theorem isCharInv_reynolds (x : M) :
    IsCharInv A φ (reynolds Mod G A φ invN x) := by
  intro h
  dsimp [reynolds]
  rw [A.act_smul, msum_act]
  have h1 : msum Mod (fun g => A.act (Mod.smul (φ.val (G.inv g)) (A.act x g)) h) =
      msum Mod (fun g => Mod.smul (φ.val h) (Mod.smul (φ.val (G.inv g)) (A.act x g))) := by
    have hperm := msum_perm Mod
      (fun g => A.act (Mod.smul (φ.val (G.inv g)) (A.act x g)) h)
      (fun g => G.mul g (G.inv h))
      (fun g => G.mul g h)
      (fun g => by rw [G.mul_assoc, G.mul_inv, G.mul_one])
      (fun g => by rw [G.mul_assoc, G.inv_mul, G.mul_one])
    rw [← hperm]
    apply msum_congr
    intro g
    rw [A.act_smul, A.act_mul, G.mul_assoc, G.inv_mul, G.mul_one,
        grp_inv_mul, grp_inv_inv, φ.val_mul, Mod.smul_mul]
  rw [h1, msum_smul, ← Mod.smul_mul, R.mul_comm invN, Mod.smul_mul]

private theorem reynolds_of_isCharInv (hinv : R.mul invN (natK R n) = R.one)
    (x : M) (hx : IsCharInv A φ x) :
    reynolds Mod G A φ invN x = x := by
  dsimp [reynolds]
  have h1 : msum Mod (fun g => Mod.smul (φ.val (G.inv g)) (A.act x g)) =
      msum Mod (fun _ : Fin n => x) := by
    apply msum_congr
    intro g
    rw [hx g, ← Mod.smul_mul, char_inv_mul φ g, Mod.smul_one]
  rw [h1, msum_const, ← Mod.smul_mul, hinv, Mod.smul_one]

private theorem reynolds_add (x y : M) :
    reynolds Mod G A φ invN (Mod.add x y) =
      Mod.add (reynolds Mod G A φ invN x) (reynolds Mod G A φ invN y) := by
  dsimp [reynolds]
  have h1 : msum Mod (fun g => Mod.smul (φ.val (G.inv g)) (A.act (Mod.add x y) g)) =
      Mod.add (msum Mod (fun g => Mod.smul (φ.val (G.inv g)) (A.act x g)))
              (msum Mod (fun g => Mod.smul (φ.val (G.inv g)) (A.act y g))) := by
    rw [← msum_add]
    apply msum_congr
    intro g
    rw [A.act_add, Mod.smul_add]
  rw [h1, Mod.smul_add]

private theorem reynolds_smul (c : K) (x : M) :
    reynolds Mod G A φ invN (Mod.smul c x) =
      Mod.smul c (reynolds Mod G A φ invN x) := by
  dsimp [reynolds]
  have h1 : msum Mod (fun g => Mod.smul (φ.val (G.inv g)) (A.act (Mod.smul c x) g)) =
      Mod.smul c (msum Mod (fun g => Mod.smul (φ.val (G.inv g)) (A.act x g))) := by
    rw [← msum_smul]
    apply msum_congr
    intro g
    rw [A.act_smul, ← Mod.smul_mul, R.mul_comm _ c, Mod.smul_mul]
  rw [h1, ← Mod.smul_mul, R.mul_comm invN c, Mod.smul_mul]

private theorem reynolds_orthog (ψ : CharData R G) (g₀ : Fin n) (dinv : K)
    (hdinv : R.mul dinv (R.add (φ.val g₀) (R.neg (ψ.val g₀))) = R.one) (x : M) :
    reynolds Mod G A φ invN (reynolds Mod G A ψ invN x) = Mod.zero := by
  let y := reynolds Mod G A ψ invN x
  let z := reynolds Mod G A φ invN y
  have hy : A.act y g₀ = Mod.smul (ψ.val g₀) y := isCharInv_reynolds Mod G A ψ invN x g₀
  have h1 := congrArg (reynolds Mod G A φ invN) hy
  rw [reynolds_act, reynolds_smul] at h1
  have hdiff : Mod.smul (R.add (φ.val g₀) (R.neg (ψ.val g₀))) z = Mod.zero := by
    rw [Mod.add_smul, m_neg_smul, h1, Mod.add_neg]
  have h2 := congrArg (Mod.smul dinv) hdiff
  rw [← Mod.smul_mul, hdinv, Mod.smul_one, m_smul_zero] at h2
  exact h2

theorem part2 (hinv : R.mul invN (natK R n) = R.one) :
    (∀ x, IsCharInv A φ (reynolds Mod G A φ invN x)) ∧
    (∀ x, IsCharInv A φ x → reynolds Mod G A φ invN x = x) ∧
    (∀ x, reynolds Mod G A φ invN (reynolds Mod G A φ invN x) = reynolds Mod G A φ invN x) ∧
    (∀ x y, reynolds Mod G A φ invN (Mod.add x y) =
      Mod.add (reynolds Mod G A φ invN x) (reynolds Mod G A φ invN y)) ∧
    (∀ c x, reynolds Mod G A φ invN (Mod.smul c x) =
      Mod.smul c (reynolds Mod G A φ invN x)) ∧
    (∀ x g, reynolds Mod G A φ invN (A.act x g) =
      Mod.smul (φ.val g) (reynolds Mod G A φ invN x)) ∧
    (∀ (ψ : CharData R G) (g₀ : Fin n) (dinv : K),
      R.mul dinv (R.add (φ.val g₀) (R.neg (ψ.val g₀))) = R.one →
      ∀ x, reynolds Mod G A φ invN (reynolds Mod G A ψ invN x) = Mod.zero) := by
  refine ⟨isCharInv_reynolds Mod G A φ invN,
    reynolds_of_isCharInv Mod G A φ invN hinv,
    fun x => reynolds_of_isCharInv Mod G A φ invN hinv _ (isCharInv_reynolds Mod G A φ invN x),
    reynolds_add Mod G A φ invN,
    reynolds_smul Mod G A φ invN,
    reynolds_act Mod G A φ invN,
    fun ψ g₀ dinv hdinv x => reynolds_orthog Mod G A φ invN ψ g₀ dinv hdinv x⟩

end Part2

section Part3

theorem part3 (K M₁ M₂ M₃ : Type) (R : CommRingData K)
    (Mod₂ : ModData R M₂) (Mod₃ : ModData R M₃)
    (n₂ n₃ : Nat) (G₂ : FinGrp n₂) (G₃ : FinGrp n₃)
    (A₂ : RightModAction Mod₂ G₂) (A₃ : RightModAction Mod₃ G₃)
    (φ₂ : CharData R G₂) (φ₃ : CharData R G₃)
    (inv₂ inv₃ half : K)
    (ι : Fin n₂ → Fin n₃)
    (D₁ : M₁ → M₂) (D₂ : M₂ → M₃)
    (hinv₂ : R.mul inv₂ (natK R n₂) = R.one)
    (_hinv₃ : R.mul inv₃ (natK R n₃) = R.one)
    (hhalf : R.mul (R.add R.one R.one) half = R.one)
    (hD₂_add : ∀ x y, D₂ (Mod₂.add x y) = Mod₃.add (D₂ x) (D₂ y))
    (hD₂_smul : ∀ c x, D₂ (Mod₂.smul c x) = Mod₃.smul c (D₂ x))
    (hφ : ∀ g, φ₃.val (ι g) = φ₂.val g)
    (hD₂_act : ∀ y g, D₂ (A₂.act y g) = A₃.act (D₂ y) (ι g)) :
    (∀ y, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ y)) =
      reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y)) ∧
    (∀ (τ : Fin n₃), φ₃.val τ = R.neg R.one →
      ∀ x : M₁, A₃.act (D₂ (D₁ x)) τ = D₂ (D₁ x) →
        reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ (D₁ x))) = Mod₃.zero) := by
  have habs : ∀ y, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ y)) =
      reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y) := by
    intro y
    change reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (Mod₂.smul inv₂ (msum Mod₂ (fun g => Mod₂.smul (φ₂.val (G₂.inv g)) (A₂.act y g))))) = _
    rw [hD₂_smul, reynolds_smul]
    rw [msum_map Mod₂ Mod₃ D₂ hD₂_add]
    rw [msum_map Mod₃ Mod₃ (reynolds Mod₃ G₃ A₃ φ₃ inv₃) (reynolds_add Mod₃ G₃ A₃ φ₃ inv₃)]
    have hsum : msum Mod₃ (fun g => reynolds Mod₃ G₃ A₃ φ₃ inv₃
        (D₂ (Mod₂.smul (φ₂.val (G₂.inv g)) (A₂.act y g)))) =
        msum Mod₃ (fun _ : Fin n₂ => reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y)) := by
      apply msum_congr
      intro g
      rw [hD₂_smul, reynolds_smul, hD₂_act, reynolds_act, hφ, ← Mod₃.smul_mul,
          char_inv_mul φ₂ g, Mod₃.smul_one]
    rw [hsum, msum_const, ← Mod₃.smul_mul, hinv₂, Mod₃.smul_one]
  refine ⟨habs, ?_⟩
  intro τ hτ x hsym
  rw [habs (D₁ x)]
  let z := reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x))
  have h1 : Mod₃.neg z = z := by
    have h0 := congrArg (reynolds Mod₃ G₃ A₃ φ₃ inv₃) hsym
    rw [reynolds_act, hτ, m_neg_one_smul] at h0
    exact h0
  have h2z : Mod₃.smul (R.add R.one R.one) z = Mod₃.zero := by
    rw [Mod₃.add_smul, Mod₃.smul_one]
    exact (congrArg (Mod₃.add z) h1.symm).trans (Mod₃.add_neg z)
  have h3 := congrArg (Mod₃.smul half) h2z
  rw [← Mod₃.smul_mul, R.mul_comm half, hhalf, Mod₃.smul_one, m_smul_zero] at h3
  exact h3

end Part3

section Part4

theorem part4 (K : Type) (R : CommRingData K) (half : K)
    (hhalf : R.mul half (R.add R.one R.one) = R.one)
    (h10 : R.one ≠ R.zero) :
    let P_sgn := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Sgn R) half
    let P_triv := reynolds (tensor2Mod R) s2Grp (tensor2Action R) (s2Triv R) half
    let hess : K → K → K := fun u v => R.mul u v
    P_sgn hess = (tensor2Mod R).zero ∧
    P_triv hess = hess ∧
    P_triv hess R.one R.one ≠ R.zero ∧
    (∀ α, P_sgn (P_triv α) = (tensor2Mod R).zero) ∧
    (∀ α, (tensor2Mod R).add (P_sgn α) (P_triv α) = α) := by
  intro P_sgn P_triv hess
  have hPsgn : ∀ (α : K → K → K) (u v : K),
      P_sgn α u v = R.mul half (R.add (α u v) (R.neg (α v u))) := by
    intro α u v
    dsimp [P_sgn, reynolds, msum, tensor2Mod, tensor2Action, s2Grp, s2Sgn]
    rw [R.zero_add, R.one_mul, r_neg_one_mul]
  have hPtriv : ∀ (α : K → K → K) (u v : K),
      P_triv α u v = R.mul half (R.add (α u v) (α v u)) := by
    intro α u v
    dsimp [P_triv, reynolds, msum, tensor2Mod, tensor2Action, s2Grp, s2Triv]
    rw [R.zero_add, R.one_mul, R.one_mul]
  have h4a : P_sgn hess = (tensor2Mod R).zero := by
    funext u v
    rw [hPsgn]
    dsimp [hess, tensor2Mod]
    rw [R.mul_comm v u, R.add_neg, r_mul_zero]
  have h4b : P_triv hess = hess := by
    funext u v
    rw [hPtriv]
    dsimp [hess]
    rw [R.mul_comm v u]
    have h2 : R.add (R.mul u v) (R.mul u v) = R.mul (R.add R.one R.one) (R.mul u v) := by
      rw [r_right_distrib, R.one_mul]
    rw [h2, ← R.mul_assoc, hhalf, R.one_mul]
  have h4b_nz : P_triv hess R.one R.one ≠ R.zero := by
    rw [h4b]
    dsimp [hess]
    rw [R.one_mul]
    exact h10
  have h4c1 : ∀ α, P_sgn (P_triv α) = (tensor2Mod R).zero := by
    intro α
    funext u v
    rw [hPsgn, hPtriv, hPtriv]
    dsimp [tensor2Mod]
    rw [R.add_comm (α v u) (α u v), R.add_neg, r_mul_zero]
  have h4c2 : ∀ α, (tensor2Mod R).add (P_sgn α) (P_triv α) = α := by
    intro α
    funext u v
    dsimp [tensor2Mod]
    rw [hPsgn, hPtriv, ← R.left_distrib]
    have hsum : R.add (R.add (α u v) (R.neg (α v u))) (R.add (α u v) (α v u)) =
        R.mul (R.add R.one R.one) (α u v) := by
      rw [R.add_assoc, ← R.add_assoc (R.neg (α v u)) (α u v) (α v u),
          R.add_comm (R.neg (α v u)) (α u v), R.add_assoc, r_neg_add, r_add_zero,
          r_right_distrib, R.one_mul]
    rw [hsum, ← R.mul_assoc, hhalf, R.one_mul]
  exact ⟨h4a, h4b, h4b_nz, h4c1, h4c2⟩

end Part4

end OMA.P_mo_165755

theorem OMA.solution : type_of% @OMA.S_mo_165755.main :=
  ⟨OMA.P_mo_165755.part1,
   fun _ _ _ Mod _ G A φ invN hinv => OMA.P_mo_165755.part2 Mod G A φ invN hinv,
   OMA.P_mo_165755.part3,
   OMA.P_mo_165755.part4⟩
