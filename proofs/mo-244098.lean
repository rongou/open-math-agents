import OMAStatements.S_mo_244098

open scoped BigOperators

namespace MO244098

section WeylAlgebra

/-- A module over the n-th Weyl algebra over a field K, given by commuting coordinate
operators X_i and derivation operators D_i with [D_i, X_j] = delta_{ij}. -/
structure WeylMod (n : ℕ) (K : Type*) [Field K] (M : Type*) [AddCommGroup M] [Module K M] where
  X : Fin n → M →ₗ[K] M
  D : Fin n → M →ₗ[K] M
  comm_XX : ∀ i j, (X i).comp (X j) = (X j).comp (X i)
  comm_DD : ∀ i j, (D i).comp (D j) = (D j).comp (D i)
  comm_DX : ∀ i j, (D i).comp (X j) - (X j).comp (D i) = if i = j then LinearMap.id else 0

/-- A WeylMod is holonomic if it admits an exhaustive increasing filtration by
finite-dimensional K-subspaces stable under X_i, D_i (shifting degree by 1)
with dimension bounded by C * (k + 1)^n. -/
def IsHolonomic {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (W : WeylMod n K M) : Prop :=
  ∃ (F : ℕ → Submodule K M) (C : ℕ),
    (∀ k, F k ≤ F (k + 1)) ∧
    (∀ m : M, ∃ k, m ∈ F k) ∧
    (∀ i k, (F k).map (W.X i) ≤ F (k + 1)) ∧
    (∀ i k, (F k).map (W.D i) ≤ F (k + 1)) ∧
    (∀ k, Module.Finite K (F k)) ∧
    (∀ k, Module.finrank K (F k) ≤ C * (k + 1) ^ n)

lemma end_pow_succ_apply {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : M →ₗ[K] M) (k : ℕ) (v : M) : (T ^ (k + 1)) v = T ((T ^ k) v) := by
  rw [pow_succ']; rfl

lemma end_pow_succ_apply' {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : M →ₗ[K] M) (k : ℕ) (v : M) : (T ^ (k + 1)) v = (T ^ k) (T v) := by
  rw [pow_succ]; rfl

lemma end_pow_add_apply {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : M →ₗ[K] M) (a b : ℕ) (v : M) : (T ^ (a + b)) v = (T ^ a) ((T ^ b) v) := by
  rw [pow_add]; rfl

lemma end_pow_comm_apply {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (T : M →ₗ[K] M) (a b : ℕ) (v : M) : (T ^ a) ((T ^ b) v) = (T ^ b) ((T ^ a) v) := by
  rw [← end_pow_add_apply, ← end_pow_add_apply, add_comm]

lemma pow_comm_apply {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {A B : M →ₗ[K] M} (h : A.comp B = B.comp A) (k : ℕ) (u : M) : (A ^ k) (B u) = B ((A ^ k) u) :=
  LinearMap.congr_fun ((Commute.pow_left h k).eq) u

lemma end_pow_injective {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {T : M →ₗ[K] M} (hT : Function.Injective T) : ∀ k : ℕ, Function.Injective (T ^ k) := by
  intro k
  induction k with
  | zero => exact Function.injective_id
  | succ k ih =>
    intro a b hab
    rw [end_pow_succ_apply, end_pow_succ_apply] at hab
    exact ih (hT hab)

lemma filtration_mono {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {F : ℕ → Submodule K M} (hmono : ∀ k, F k ≤ F (k + 1)) : Monotone F :=
  monotone_nat_of_le_succ hmono

lemma map_pow_le {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {F : ℕ → Submodule K M} (T : M →ₗ[K] M)
    (hT : ∀ k, (F k).map T ≤ F (k + 1)) :
    ∀ r k, (F k).map (T ^ r) ≤ F (k + r) := by
  intro r
  induction r with
  | zero =>
    intro k
    simp only [pow_zero, Nat.add_zero]
    exact le_of_eq (Submodule.map_id (F k))
  | succ r ih =>
    intro k
    rintro _ ⟨v, hv, rfl⟩
    rw [end_pow_succ_apply, ← Nat.add_assoc]
    exact hT (k + r) ⟨(T ^ r) v, ih k ⟨v, hv, rfl⟩, rfl⟩

lemma comm_D_X_pow {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {x d : M →ₗ[K] M} (h : d.comp x - x.comp d = LinearMap.id) :
    ∀ k (v : M), d ((x ^ (k + 1)) v) = (x ^ (k + 1)) (d v) + ((k + 1 : ℕ) : K) • (x ^ k) v := by
  have h1 : ∀ u : M, d (x u) = x (d u) + u := by
    intro u
    have hu := LinearMap.congr_fun h u
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at hu
    exact eq_add_of_sub_eq' hu
  intro k
  induction k with
  | zero =>
    intro v
    simp [h1 v]
  | succ k ih =>
    intro v
    rw [end_pow_succ_apply x (k + 1) v, h1, ih v, map_add, map_smul,
      ← end_pow_succ_apply x (k + 1) (d v), ← end_pow_succ_apply x k v, add_assoc]
    congr 1
    rw [show ((k + 1 + 1 : ℕ) : K) = ((k + 1 : ℕ) : K) + 1 by push_cast; ring, add_smul, one_smul]

lemma comm_X_D_pow {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {x d : M →ₗ[K] M} (h : d.comp x - x.comp d = LinearMap.id) :
    ∀ k (v : M), x ((d ^ (k + 1)) v) = (d ^ (k + 1)) (x v) - ((k + 1 : ℕ) : K) • (d ^ k) v := by
  have h1 : ∀ u : M, x (d u) = d (x u) - u := by
    intro u
    have hu := LinearMap.congr_fun h u
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at hu
    exact eq_sub_of_add_eq' (add_comm (x (d u)) u ▸ eq_add_of_sub_eq' hu).symm
  intro k
  induction k with
  | zero =>
    intro v
    simp [h1 v]
  | succ k ih =>
    intro v
    rw [end_pow_succ_apply d (k + 1) v, h1, ih v, map_sub, map_smul,
      ← end_pow_succ_apply d (k + 1) (x v), ← end_pow_succ_apply d k v, sub_sub]
    congr 1
    rw [show ((k + 1 + 1 : ℕ) : K) = ((k + 1 : ℕ) : K) + 1 by push_cast; ring, add_smul, one_smul]

lemma X_pow_D_pow_of_X_eq_zero {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {x d : M →ₗ[K] M} (h : d.comp x - x.comp d = LinearMap.id)
    {v : M} (hv : x v = 0) :
    (∀ r : ℕ, (x ^ r) ((d ^ r) v) = ((-1 : K) ^ r * (r.factorial : K)) • v) ∧
    (∀ r j : ℕ, j < r → (x ^ r) ((d ^ j) v) = 0) := by
  have hstep : ∀ k : ℕ, x ((d ^ (k + 1)) v) = -(((k + 1 : ℕ) : K) • (d ^ k) v) := by
    intro k
    rw [comm_X_D_pow h k v, hv, map_zero, zero_sub]
  have hdiag : ∀ r : ℕ, (x ^ r) ((d ^ r) v) = ((-1 : K) ^ r * (r.factorial : K)) • v := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [end_pow_succ_apply' x r, hstep, map_neg, map_smul, ih, smul_smul, ← neg_smul]
      congr 1
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
  refine ⟨hdiag, ?_⟩
  intro r j hj
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    cases j with
    | zero =>
      rw [end_pow_succ_apply' x r, pow_zero, Module.End.one_apply, hv, map_zero]
    | succ j =>
      rw [end_pow_succ_apply' x r, hstep, map_neg, map_smul, ih j (by omega), smul_zero, neg_zero]

/-- Base case n = 0: bounded-rank exhaustive filtration implies Module.Finite. -/
lemma holonomic_zero_finite {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (W : WeylMod 0 K M) (hW : IsHolonomic W) : Module.Finite K M := by
  rcases hW with ⟨F, C, hmono, hexh, _, _, hfin, hrank⟩
  have hmono' : Monotone F := filtration_mono hmono
  have hbdd : ∀ k, Module.finrank K (F k) ≤ C := by
    intro k; simpa using hrank k
  have hS : (Set.range (fun k => Module.finrank K (F k))).Nonempty := ⟨_, 0, rfl⟩
  have hB : BddAbove (Set.range (fun k => Module.finrank K (F k))) :=
    ⟨C, by rintro _ ⟨k, rfl⟩; exact hbdd k⟩
  let m := sSup (Set.range (fun k => Module.finrank K (F k)))
  have hm_mem : m ∈ Set.range (fun k => Module.finrank K (F k)) := Nat.sSup_mem hS hB
  rcases hm_mem with ⟨k0, hk0⟩
  dsimp only at hk0
  have hmax : ∀ k, Module.finrank K (F k) ≤ m := fun k => le_csSup hB ⟨k, rfl⟩
  have htop : F k0 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rcases hexh v with ⟨k, hvk⟩
    let N := max k0 k
    have hle1 : F k0 ≤ F N := hmono' (le_max_left k0 k)
    have hle2 : F k ≤ F N := hmono' (le_max_right k0 k)
    have : Module.Finite K (F N) := hfin N
    have hfr_eq : Module.finrank K (F k0) = Module.finrank K (F N) := by
      apply le_antisymm
      · exact Submodule.finrank_mono hle1
      · rw [hk0]; exact hmax N
    have heq : F k0 = F N := Submodule.eq_of_le_of_finrank_eq hle1 hfr_eq
    rw [heq]
    exact hle2 hvk
  have : Module.Finite K (F k0) := hfin k0
  rw [htop] at this
  exact Module.Finite.equiv (Submodule.topEquiv (R := K) (M := M))

/-- Transport IsHolonomic along a K-linear equivalence intertwining the WeylMod operators. -/
lemma isHolonomic_of_equiv {n : ℕ} {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (W₁ : WeylMod n K M₁) (W₂ : WeylMod n K M₂) (e : M₁ ≃ₗ[K] M₂)
    (hX : ∀ i v, e (W₁.X i v) = W₂.X i (e v))
    (hD : ∀ i v, e (W₁.D i v) = W₂.D i (e v))
    (h₁ : IsHolonomic W₁) : IsHolonomic W₂ := by
  rcases h₁ with ⟨F, C, hmono, hexh, hFX, hFD, hfin, hrank⟩
  refine ⟨fun k => (F k).map e.toLinearMap, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact Submodule.map_mono (hmono k)
  · intro m₂
    rcases hexh (e.symm m₂) with ⟨k, hk⟩
    exact ⟨k, e.symm m₂, hk, e.apply_symm_apply m₂⟩
  · intro i k
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨W₁.X i v, hFX i k ⟨v, hv, rfl⟩, hX i v⟩
  · intro i k
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨W₁.D i v, hFD i k ⟨v, hv, rfl⟩, hD i v⟩
  · intro k
    have : Module.Finite K (F k) := hfin k
    exact Module.Finite.map (F k) e.toLinearMap
  · intro k
    have : Module.Finite K (F k) := hfin k
    exact (Submodule.finrank_map_le e.toLinearMap (F k)).trans (hrank k)

/-- Fourier twist on the last coordinate: X_last' = D_last, D_last' = -X_last. -/
def WeylMod.fourierLast {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (W : WeylMod (n + 1) K M) : WeylMod (n + 1) K M where
  X i := if i = Fin.last n then W.D (Fin.last n) else W.X i
  D i := if i = Fin.last n then -(W.X (Fin.last n)) else W.D i
  comm_XX i j := by
    by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n
    · subst hi; subst hj; simp
    · subst hi; simp only [↓reduceIte, hj]
      have h := W.comm_DX (Fin.last n) j
      simp only [Ne.symm hj, ↓reduceIte] at h
      exact sub_eq_zero.mp h
    · subst hj; simp only [hi, ↓reduceIte]
      have h := W.comm_DX (Fin.last n) i
      simp only [Ne.symm hi, ↓reduceIte] at h
      exact (sub_eq_zero.mp h).symm
    · simp only [hi, hj, ↓reduceIte]; exact W.comm_XX i j
  comm_DD i j := by
    by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n
    · subst hi; subst hj; simp
    · subst hi; simp only [↓reduceIte, hj, LinearMap.neg_comp, LinearMap.comp_neg]
      congr 1
      have h := W.comm_DX j (Fin.last n)
      simp only [hj, ↓reduceIte] at h
      exact (sub_eq_zero.mp h).symm
    · subst hj; simp only [hi, ↓reduceIte, LinearMap.neg_comp, LinearMap.comp_neg]
      congr 1
      have h := W.comm_DX i (Fin.last n)
      simp only [hi, ↓reduceIte] at h
      exact sub_eq_zero.mp h
    · simp only [hi, hj, ↓reduceIte]; exact W.comm_DD i j
  comm_DX i j := by
    by_cases hi : i = Fin.last n <;> by_cases hj : j = Fin.last n
    · subst hi; subst hj; simp only [↓reduceIte, LinearMap.neg_comp, LinearMap.comp_neg]
      have h := W.comm_DX (Fin.last n) (Fin.last n)
      simp only [↓reduceIte] at h
      rw [← h]; abel
    · subst hi; simp only [↓reduceIte, hj, LinearMap.neg_comp, LinearMap.comp_neg, Ne.symm hj]
      rw [W.comm_XX (Fin.last n) j]; abel
    · subst hj; simp only [hi, ↓reduceIte]
      rw [W.comm_DD i (Fin.last n)]; abel
    · simp only [hi, hj, ↓reduceIte]; exact W.comm_DX i j

lemma IsHolonomic.fourierLast {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {W : WeylMod (n + 1) K M} (hW : IsHolonomic W) : IsHolonomic W.fourierLast := by
  rcases hW with ⟨F, C, hmono, hexh, hFX, hFD, hfin, hrank⟩
  refine ⟨F, C, hmono, hexh, ?_, ?_, hfin, hrank⟩
  · intro i k
    change (F k).map (if i = Fin.last n then W.D (Fin.last n) else W.X i) ≤ F (k + 1)
    split_ifs
    · exact hFD (Fin.last n) k
    · exact hFX i k
  · intro i k
    change (F k).map (if i = Fin.last n then -(W.X (Fin.last n)) else W.D i) ≤ F (k + 1)
    split_ifs
    · rintro _ ⟨v, hv, rfl⟩
      simp only [LinearMap.neg_apply]
      exact (F (k + 1)).neg_mem (hFX (Fin.last n) k ⟨v, hv, rfl⟩)
    · exact hFD i k

/-- Induced WeylMod on a quotient by a stable submodule. -/
def WeylMod.quotient {m : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (W : WeylMod m K M) (S : Submodule K M)
    (hX : ∀ i, S.map (W.X i) ≤ S) (hD : ∀ i, S.map (W.D i) ≤ S) :
    WeylMod m K (M ⧸ S) where
  X i := Submodule.mapQ S S (W.X i) (fun v hv => hX i ⟨v, hv, rfl⟩)
  D i := Submodule.mapQ S S (W.D i) (fun v hv => hD i ⟨v, hv, rfl⟩)
  comm_XX i j := LinearMap.ext fun u => Submodule.Quotient.induction_on S u fun v => by
    simp only [LinearMap.comp_apply, Submodule.mapQ_apply]
    congr 1; exact LinearMap.congr_fun (W.comm_XX i j) v
  comm_DD i j := LinearMap.ext fun u => Submodule.Quotient.induction_on S u fun v => by
    simp only [LinearMap.comp_apply, Submodule.mapQ_apply]
    congr 1; exact LinearMap.congr_fun (W.comm_DD i j) v
  comm_DX i j := LinearMap.ext fun u => Submodule.Quotient.induction_on S u fun v => by
    have h := LinearMap.congr_fun (W.comm_DX i j) v
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply, Submodule.mapQ_apply] at h ⊢
      rw [← Submodule.Quotient.mk_sub, h]
    · simp only [hij, ↓reduceIte, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.zero_apply, Submodule.mapQ_apply] at h ⊢
      rw [← Submodule.Quotient.mk_sub, h, Submodule.Quotient.mk_zero]

lemma IsHolonomic.quotient {m : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {W : WeylMod m K M} {S : Submodule K M}
    (hX : ∀ i, S.map (W.X i) ≤ S) (hD : ∀ i, S.map (W.D i) ≤ S)
    (hW : IsHolonomic W) : IsHolonomic (W.quotient S hX hD) := by
  rcases hW with ⟨F, C, hmono, hexh, hFX, hFD, hfin, hrank⟩
  refine ⟨fun k => (F k).map S.mkQ, C, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact Submodule.map_mono (hmono k)
  · intro u
    refine Submodule.Quotient.induction_on S u fun v => ?_
    rcases hexh v with ⟨k, hk⟩
    exact ⟨k, v, hk, rfl⟩
  · intro i k
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨W.X i v, hFX i k ⟨v, hv, rfl⟩, rfl⟩
  · intro i k
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨W.D i v, hFD i k ⟨v, hv, rfl⟩, rfl⟩
  · intro k
    have : Module.Finite K (F k) := hfin k
    exact Module.Finite.map (F k) S.mkQ
  · intro k
    have : Module.Finite K (F k) := hfin k
    exact (Submodule.finrank_map_le S.mkQ (F k)).trans (hrank k)

/-- Restricting a WeylMod (n+1) to its first n coordinates. -/
def WeylMod.init {n : ℕ} {K N : Type*} [Field K] [AddCommGroup N] [Module K N]
    (W : WeylMod (n + 1) K N) : WeylMod n K N where
  X i := W.X i.castSucc
  D i := W.D i.castSucc
  comm_XX i j := W.comm_XX i.castSucc j.castSucc
  comm_DD i j := W.comm_DD i.castSucc j.castSucc
  comm_DX i j := by
    have h := W.comm_DX i.castSucc j.castSucc
    simpa [Fin.castSucc_inj] using h

/-- Restricting a WeylMod n to a stable submodule. -/
def WeylMod.submodule {n : ℕ} {K N : Type*} [Field K] [AddCommGroup N] [Module K N]
    (W : WeylMod n K N) (S : Submodule K N)
    (hX : ∀ i, S.map (W.X i) ≤ S) (hD : ∀ i, S.map (W.D i) ≤ S) :
    WeylMod n K S where
  X i := (W.X i).restrict (fun v hv => hX i ⟨v, hv, rfl⟩)
  D i := (W.D i).restrict (fun v hv => hD i ⟨v, hv, rfl⟩)
  comm_XX i j := LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (LinearMap.congr_fun (W.comm_XX i j) v)
  comm_DD i j := LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (LinearMap.congr_fun (W.comm_DD i j) v)
  comm_DX i j := LinearMap.ext fun ⟨v, hv⟩ => Subtype.ext (by
    have h := LinearMap.congr_fun (W.comm_DX i j) v
    by_cases hij : i = j <;> simpa [hij] using h)

-- Steps 3-5: Quotient by range (W.X last) preserves holonomicity over CharZero fields.
section QuotientByXLast

/-- The x_last-torsion submodule of M. -/
def xTorsion {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (W : WeylMod (n + 1) K M) : Submodule K M where
  carrier := { v | ∃ r : ℕ, (W.X (Fin.last n) ^ r) v = 0 }
  add_mem' := by
    rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, ?_⟩
    rw [map_add]
    have h1 : (W.X (Fin.last n) ^ (r + s)) a = 0 := by
      rw [add_comm r s, end_pow_add_apply, hr, map_zero]
    have h2 : (W.X (Fin.last n) ^ (r + s)) b = 0 := by
      rw [end_pow_add_apply, hs, map_zero]
    rw [h1, h2, add_zero]
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by
    rintro c a ⟨r, hr⟩
    exact ⟨r, by rw [map_smul, hr, smul_zero]⟩

lemma xTorsion_map_X {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (W : WeylMod (n + 1) K M) (i : Fin (n + 1)) :
    (xTorsion W).map (W.X i) ≤ xTorsion W := by
  rintro _ ⟨v, ⟨r, hr⟩, rfl⟩
  exact ⟨r, by rw [pow_comm_apply (W.comm_XX _ i), hr, map_zero]⟩

lemma xTorsion_map_D {n : ℕ} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (W : WeylMod (n + 1) K M) (i : Fin (n + 1)) :
    (xTorsion W).map (W.D i) ≤ xTorsion W := by
  rintro _ ⟨v, ⟨r, hr⟩, rfl⟩
  by_cases hi : i = Fin.last n
  · subst hi
    refine ⟨r + 1, ?_⟩
    have hcomm := comm_D_X_pow (by simpa using W.comm_DX (Fin.last n) (Fin.last n)) r v
    have h1 : (W.X (Fin.last n) ^ (r + 1)) v = 0 := by
      rw [end_pow_succ_apply, hr, map_zero]
    rw [h1, map_zero, hr, smul_zero, add_zero] at hcomm
    exact hcomm.symm
  · refine ⟨r, ?_⟩
    have hcomm1 : (W.X (Fin.last n)).comp (W.D i) = (W.D i).comp (W.X (Fin.last n)) := by
      have h := W.comm_DX i (Fin.last n)
      simp only [hi, ↓reduceIte] at h
      exact (sub_eq_zero.mp h).symm
    rw [pow_comm_apply hcomm1, hr, map_zero]

lemma xTorsion_le_range_X {n : ℕ} {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (W : WeylMod (n + 1) K M) :
    xTorsion W ≤ LinearMap.range (W.X (Fin.last n)) := by
  let x := W.X (Fin.last n)
  let d := W.D (Fin.last n)
  have hdx : d.comp x - x.comp d = LinearMap.id := by
    simpa using W.comm_DX (Fin.last n) (Fin.last n)
  rintro t ⟨r, hr⟩
  induction r generalizing t with
  | zero =>
    change t = 0 at hr
    exact ⟨0, by rw [map_zero, hr]⟩
  | succ r ih =>
    let u : M := (x ^ r) t
    have hu : x u = 0 := by
      change x ((x ^ r) t) = 0
      rw [← end_pow_succ_apply]; exact hr
    have hdiag := (X_pow_D_pow_of_X_eq_zero hdx hu).1 r
    have hcoeff_ne : ((-1 : K) ^ r * (r.factorial : K)) ≠ 0 := by
      apply mul_ne_zero (pow_ne_zero r (by norm_num))
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    let c : K := ((-1 : K) ^ r * (r.factorial : K))⁻¹
    let t1 : M := t - c • (d ^ r) u
    have ht1 : (x ^ r) t1 = 0 := by
      change (x ^ r) (t - c • (d ^ r) u) = 0
      rw [map_sub, map_smul, hdiag, smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul, sub_self]
    rcases ih ht1 with ⟨s1, hs1⟩
    have hr1_ne : (((r + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have hstep : x ((-(((r + 1 : ℕ) : K)⁻¹)) • (d ^ (r + 1)) u) = (d ^ r) u := by
      rw [map_smul, comm_X_D_pow hdx r u, hu, map_zero, zero_sub, smul_neg, neg_smul, neg_neg,
        smul_smul, inv_mul_cancel₀ hr1_ne, one_smul]
    refine ⟨s1 + c • ((-(((r + 1 : ℕ) : K)⁻¹)) • (d ^ (r + 1)) u), ?_⟩
    rw [map_add, map_smul, hs1, hstep]
    change (t - c • (d ^ r) u) + c • (d ^ r) u = t
    abel

/-- Explicit localization setoid of an x-torsion-free module at injective x. -/
def locSetoid {K N : Type*} [Field K] [AddCommGroup N] [Module K N]
    (x : N →ₗ[K] N) (hx : Function.Injective x) : Setoid (ℕ × N) where
  r p q := (x ^ q.1) p.2 = (x ^ p.1) q.2
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := by
      rintro ⟨r, a⟩ ⟨s, b⟩ ⟨t, c⟩ hab hbc
      change (x ^ s) a = (x ^ r) b at hab
      change (x ^ t) b = (x ^ s) c at hbc
      change (x ^ t) a = (x ^ r) c
      apply end_pow_injective hx s
      calc (x ^ s) ((x ^ t) a) = (x ^ t) ((x ^ s) a) := end_pow_comm_apply x s t a
        _ = (x ^ t) ((x ^ r) b) := by rw [hab]
        _ = (x ^ r) ((x ^ t) b) := end_pow_comm_apply x t r b
        _ = (x ^ r) ((x ^ s) c) := by rw [hbc]
        _ = (x ^ s) ((x ^ r) c) := end_pow_comm_apply x r s c
  }

lemma range_X_last_stable_X {n : ℕ} {K N : Type*} [Field K] [AddCommGroup N] [Module K N]
    (W : WeylMod (n + 1) K N) (i : Fin n) :
    (LinearMap.range (W.X (Fin.last n))).map (W.init.X i) ≤ LinearMap.range (W.X (Fin.last n)) := by
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine ⟨W.X i.castSucc v, ?_⟩
  exact LinearMap.congr_fun (W.comm_XX (Fin.last n) i.castSucc) v

lemma range_X_last_stable_D {n : ℕ} {K N : Type*} [Field K] [AddCommGroup N] [Module K N]
    (W : WeylMod (n + 1) K N) (i : Fin n) :
    (LinearMap.range (W.X (Fin.last n))).map (W.init.D i) ≤ LinearMap.range (W.X (Fin.last n)) := by
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine ⟨W.D i.castSucc v, ?_⟩
  have hc := W.comm_DX i.castSucc (Fin.last n)
  simp only [Fin.castSucc_ne_last, ↓reduceIte] at hc
  exact (LinearMap.congr_fun (sub_eq_zero.mp hc) v).symm

/-- Main induction step for torsion-free W: if W.X last is injective and W is holonomic,
then N / range (W.X last) with the induced WeylMod n action is holonomic. -/
lemma isHolonomic_quotient_X_last_of_injective {n : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup N] [Module K N]
    (W : WeylMod (n + 1) K N) (hW : IsHolonomic W)
    (hx : Function.Injective (W.X (Fin.last n))) :
    IsHolonomic (W.init.quotient (LinearMap.range (W.X (Fin.last n)))
      (range_X_last_stable_X W) (range_X_last_stable_D W)) := by
  let x := W.X (Fin.last n)
  let d := W.D (Fin.last n)
  let st : Setoid (ℕ × N) := locSetoid x hx
  let Loc := Quotient st
  have hcomm_X : ∀ i : Fin (n + 1), ∀ k (v : N), (x ^ k) (W.X i v) = W.X i ((x ^ k) v) :=
    fun i => pow_comm_apply (W.comm_XX _ i)
  have hcomm_D_lt : ∀ i : Fin n, ∀ k (v : N),
      (x ^ k) (W.D i.castSucc v) = W.D i.castSucc ((x ^ k) v) := by
    intro i
    have h := W.comm_DX i.castSucc (Fin.last n)
    simp only [Fin.castSucc_ne_last, ↓reduceIte] at h
    exact pow_comm_apply (sub_eq_zero.mp h).symm
  have hdx : d.comp x - x.comp d = LinearMap.id := by
    simpa using W.comm_DX (Fin.last n) (Fin.last n)
  have hD_pow : ∀ (k : ℕ) (v : N), x (d ((x ^ k) v)) = x ((x ^ k) (d v)) + (k : K) • (x ^ k) v := by
    intro k v
    cases k with
    | zero => simp
    | succ k =>
      rw [comm_D_X_pow hdx k v, map_add, map_smul, ← end_pow_succ_apply, ← end_pow_succ_apply]
  -- AddCommGroup and Module K on Loc
  let addLoc : Loc → Loc → Loc :=
    Quotient.lift₂ (fun p q => ⟦(p.1 + q.1, (x ^ q.1) p.2 + (x ^ p.1) q.2)⟧) (by
      rintro ⟨r1, a1⟩ ⟨r2, a2⟩ ⟨s1, b1⟩ ⟨s2, b2⟩ h1 h2
      apply Quotient.sound
      change (x ^ s1) a1 = (x ^ r1) b1 at h1
      change (x ^ s2) a2 = (x ^ r2) b2 at h2
      change (x ^ (s1 + s2)) ((x ^ r2) a1 + (x ^ r1) a2) =
        (x ^ (r1 + r2)) ((x ^ s2) b1 + (x ^ s1) b2)
      rw [map_add, map_add]
      congr 1
      · calc (x ^ (s1 + s2)) ((x ^ r2) a1)
            = (x ^ s2) ((x ^ r2) ((x ^ s1) a1)) := by
              rw [add_comm s1 s2, end_pow_add_apply, end_pow_comm_apply x s1 r2]
          _ = (x ^ s2) ((x ^ r2) ((x ^ r1) b1)) := by rw [h1]
          _ = (x ^ (r1 + r2)) ((x ^ s2) b1) := by
              rw [end_pow_comm_apply x r2 r1, end_pow_comm_apply x s2 r1,
                end_pow_comm_apply x s2 r2, ← end_pow_add_apply]
      · calc (x ^ (s1 + s2)) ((x ^ r1) a2)
            = (x ^ s1) ((x ^ r1) ((x ^ s2) a2)) := by
              rw [end_pow_add_apply, end_pow_comm_apply x s2 r1]
          _ = (x ^ s1) ((x ^ r1) ((x ^ r2) b2)) := by rw [h2]
          _ = (x ^ (r1 + r2)) ((x ^ s1) b2) := by
              rw [end_pow_comm_apply x s1 r1, end_pow_comm_apply x s1 r2, ← end_pow_add_apply])
  let negLoc : Loc → Loc :=
    Quotient.lift (fun p => ⟦(p.1, -p.2)⟧) (by
      rintro ⟨r, a⟩ ⟨s, b⟩ h
      apply Quotient.sound
      change (x ^ s) a = (x ^ r) b at h
      change (x ^ s) (-a) = (x ^ r) (-b)
      rw [map_neg, map_neg, h])
  let zeroLoc : Loc := ⟦(0, 0)⟧
  let smulLoc : K → Loc → Loc := fun c =>
    Quotient.lift (fun p => ⟦(p.1, c • p.2)⟧) (by
      rintro ⟨r, a⟩ ⟨s, b⟩ h
      apply Quotient.sound
      change (x ^ s) a = (x ^ r) b at h
      change (x ^ s) (c • a) = (x ^ r) (c • b)
      rw [map_smul, map_smul, h])
  let : AddCommGroup Loc := {
    add := addLoc
    zero := zeroLoc
    neg := negLoc
    nsmul := @nsmulRec Loc ⟨zeroLoc⟩ ⟨addLoc⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := @zsmulRec Loc ⟨zeroLoc⟩ ⟨addLoc⟩ ⟨negLoc⟩ (@nsmulRec Loc ⟨zeroLoc⟩ ⟨addLoc⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    add_assoc := fun u v w =>
      Quotient.inductionOn₃ u v w fun ⟨r, a⟩ ⟨s, b⟩ ⟨t, c⟩ => by
        apply Quotient.sound
        change (x ^ (r + (s + t))) ((x ^ t) ((x ^ s) a + (x ^ r) b) + (x ^ (r + s)) c) =
          (x ^ ((r + s) + t)) ((x ^ (s + t)) a + (x ^ r) ((x ^ t) b + (x ^ s) c))
        rw [add_assoc]
        congr 1
        simp only [map_add, end_pow_add_apply, end_pow_comm_apply]
        exact add_assoc _ _ _
    zero_add := fun u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ r) ((x ^ r) 0 + (x ^ 0) a) = (x ^ (0 + r)) a; simp)
    add_zero := fun u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ r) ((x ^ 0) a + (x ^ r) 0) = (x ^ (r + 0)) a; simp)
    neg_add_cancel := fun u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ 0) ((x ^ r) (-a) + (x ^ r) a) = (x ^ (r + r)) 0; simp [map_neg])
    add_comm := fun u v => Quotient.inductionOn₂ u v fun ⟨r, a⟩ ⟨s, b⟩ => Quotient.sound (by
      change (x ^ (s + r)) ((x ^ s) a + (x ^ r) b) = (x ^ (r + s)) ((x ^ r) b + (x ^ s) a)
      rw [add_comm s r, add_comm ((x ^ s) a)])
  }
  let : Module K Loc := {
    smul := smulLoc
    one_smul := fun u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ r) ((1 : K) • a) = (x ^ r) a; simp)
    mul_smul := fun c1 c2 u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ r) ((c1 * c2) • a) = (x ^ r) (c1 • c2 • a); rw [mul_smul])
    smul_zero := fun c => Quotient.sound (by
      change (x ^ 0) (c • (0 : N)) = (x ^ 0) 0; simp)
    smul_add := fun c u v => Quotient.inductionOn₂ u v fun ⟨r, a⟩ ⟨s, b⟩ => Quotient.sound (by
      change (x ^ (r + s)) (c • ((x ^ s) a + (x ^ r) b)) =
        (x ^ (r + s)) ((x ^ s) (c • a) + (x ^ r) (c • b))
      simp [map_smul])
    add_smul := fun c1 c2 u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ (r + r)) ((c1 + c2) • a) = (x ^ r) ((x ^ r) (c1 • a) + (x ^ r) (c2 • a))
      rw [end_pow_add_apply, ← map_add, add_smul, map_add, map_smul, map_smul])
    zero_smul := fun u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ 0) ((0 : K) • a) = (x ^ r) 0; simp)
  }
  -- WeylMod (n + 1) K Loc
  let mkX (i : Fin (n + 1)) : Loc →ₗ[K] Loc := {
    toFun := Quotient.lift (fun p => ⟦(p.1, W.X i p.2)⟧) (by
      rintro ⟨r, a⟩ ⟨s, b⟩ h
      apply Quotient.sound
      change (x ^ s) a = (x ^ r) b at h
      change (x ^ s) (W.X i a) = (x ^ r) (W.X i b)
      rw [hcomm_X, hcomm_X, h])
    map_add' := fun u v => Quotient.inductionOn₂ u v fun ⟨r, a⟩ ⟨s, b⟩ => Quotient.sound (by
      change (x ^ (r + s)) (W.X i ((x ^ s) a + (x ^ r) b)) =
        (x ^ (r + s)) ((x ^ s) (W.X i a) + (x ^ r) (W.X i b))
      simp [map_add, hcomm_X])
    map_smul' := fun c u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ r) (W.X i (c • a)) = (x ^ r) (c • W.X i a); simp)
  }
  let mkD_lt (i : Fin n) : Loc →ₗ[K] Loc := {
    toFun := Quotient.lift (fun p => ⟦(p.1, W.D i.castSucc p.2)⟧) (by
      rintro ⟨r, a⟩ ⟨s, b⟩ h
      apply Quotient.sound
      change (x ^ s) a = (x ^ r) b at h
      change (x ^ s) (W.D i.castSucc a) = (x ^ r) (W.D i.castSucc b)
      rw [hcomm_D_lt, hcomm_D_lt, h])
    map_add' := fun u v => Quotient.inductionOn₂ u v fun ⟨r, a⟩ ⟨s, b⟩ => Quotient.sound (by
      change (x ^ (r + s)) (W.D i.castSucc ((x ^ s) a + (x ^ r) b)) =
        (x ^ (r + s)) ((x ^ s) (W.D i.castSucc a) + (x ^ r) (W.D i.castSucc b))
      simp [map_add, hcomm_D_lt])
    map_smul' := fun c u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ r) (W.D i.castSucc (c • a)) = (x ^ r) (c • W.D i.castSucc a); simp)
  }
  let mkD_last : Loc →ₗ[K] Loc := {
    toFun := Quotient.lift (fun p => ⟦(p.1 + 1, x (d p.2) - (p.1 : K) • p.2)⟧) (by
      rintro ⟨r, a⟩ ⟨s, b⟩ h
      apply Quotient.sound
      change (x ^ s) a = (x ^ r) b at h
      change (x ^ (s + 1)) (x (d a) - (r : K) • a) = (x ^ (r + 1)) (x (d b) - (s : K) • b)
      have hL : (x ^ (s + 1)) (x (d a) - (r : K) • a) =
          x (x (d ((x ^ s) a))) - ((r + s : ℕ) : K) • x ((x ^ s) a) := by
        rw [map_sub, map_smul, end_pow_succ_apply, end_pow_succ_apply, hcomm_X (Fin.last n) s (d a)]
        have hs := congr_arg x (hD_pow s a)
        rw [map_add, map_smul] at hs
        rw [hs, Nat.cast_add, add_smul]; abel
      have hR : (x ^ (r + 1)) (x (d b) - (s : K) • b) =
          x (x (d ((x ^ r) b))) - ((s + r : ℕ) : K) • x ((x ^ r) b) := by
        rw [map_sub, map_smul, end_pow_succ_apply, end_pow_succ_apply, hcomm_X (Fin.last n) r (d b)]
        have hr := congr_arg x (hD_pow r b)
        rw [map_add, map_smul] at hr
        rw [hr, Nat.cast_add, add_smul]; abel
      rw [hL, hR, h, add_comm r s])
    map_add' := fun u v => Quotient.inductionOn₂ u v fun ⟨r, a⟩ ⟨s, b⟩ => Quotient.sound (by
      change (x ^ ((r + 1) + (s + 1))) (x (d ((x ^ s) a + (x ^ r) b)) - ((r + s : ℕ) : K) •
          ((x ^ s) a + (x ^ r) b)) =
        (x ^ (r + s + 1)) ((x ^ (s + 1)) (x (d a) - (r : K) • a) +
          (x ^ (r + 1)) (x (d b) - (s : K) • b))
      have hexp : (r + 1) + (s + 1) = (r + s + 1) + 1 := by omega
      rw [hexp, end_pow_add_apply]
      congr 1
      simp only [pow_one, map_add, map_sub, map_smul, hD_pow, Nat.cast_add, add_smul]
      rw [end_pow_succ_apply, end_pow_succ_apply, end_pow_succ_apply, end_pow_succ_apply,
        hcomm_X (Fin.last n) s (d a), hcomm_X (Fin.last n) r (d b)]
      simp only [smul_add, x]
      abel)
    map_smul' := fun c u => Quotient.inductionOn u fun ⟨r, a⟩ => Quotient.sound (by
      change (x ^ (r + 1)) (x (d (c • a)) - (r : K) • (c • a)) =
        (x ^ (r + 1)) (c • (x (d a) - (r : K) • a))
      rw [map_smul, map_smul, smul_sub, smul_comm c (r : K)])
  }
  let mkD (i : Fin (n + 1)) : Loc →ₗ[K] Loc :=
    Fin.lastCases mkD_last mkD_lt i
  let WLoc : WeylMod (n + 1) K Loc := {
    X := mkX
    D := mkD
    comm_XX := fun i j => LinearMap.ext fun u => Quotient.inductionOn u fun ⟨r, a⟩ =>
      Quotient.sound (by
        change (x ^ r) (W.X i (W.X j a)) = (x ^ r) (W.X j (W.X i a))
        congr 1; exact LinearMap.congr_fun (W.comm_XX i j) a)
    comm_DD := fun i j => by
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rfl
        · refine LinearMap.ext fun u => Quotient.inductionOn u fun ⟨r, a⟩ => ?_
          simp only [LinearMap.comp_apply, mkD, Fin.lastCases_last, Fin.lastCases_castSucc]
          apply Quotient.sound
          change (x ^ (r + 1)) (x (d (W.D j'.castSucc a)) - (r : K) • W.D j'.castSucc a) =
            (x ^ (r + 1)) (W.D j'.castSucc (x (d a) - (r : K) • a))
          congr 1
          rw [map_sub, map_smul]
          have h1 : x (W.D j'.castSucc (d a)) = W.D j'.castSucc (x (d a)) := by
            simpa using hcomm_D_lt j' 1 (d a)
          have hdd := LinearMap.congr_fun (W.comm_DD (Fin.last n) j'.castSucc) a
          change d (W.D j'.castSucc a) = W.D j'.castSucc (d a) at hdd
          rw [hdd, h1]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine LinearMap.ext fun u => Quotient.inductionOn u fun ⟨r, a⟩ => ?_
          simp only [LinearMap.comp_apply, mkD, Fin.lastCases_last, Fin.lastCases_castSucc]
          apply Quotient.sound
          change (x ^ (r + 1)) (W.D i'.castSucc (x (d a) - (r : K) • a)) =
            (x ^ (r + 1)) (x (d (W.D i'.castSucc a)) - (r : K) • W.D i'.castSucc a)
          congr 1
          rw [map_sub, map_smul]
          have h1 : x (W.D i'.castSucc (d a)) = W.D i'.castSucc (x (d a)) := by
            simpa using hcomm_D_lt i' 1 (d a)
          have hdd := LinearMap.congr_fun (W.comm_DD (Fin.last n) i'.castSucc) a
          change d (W.D i'.castSucc a) = W.D i'.castSucc (d a) at hdd
          rw [hdd, h1]
        · refine LinearMap.ext fun u => Quotient.inductionOn u fun ⟨r, a⟩ => ?_
          simp only [LinearMap.comp_apply, mkD, Fin.lastCases_castSucc]
          apply Quotient.sound
          change (x ^ r) (W.D i'.castSucc (W.D j'.castSucc a)) =
            (x ^ r) (W.D j'.castSucc (W.D i'.castSucc a))
          congr 1; exact LinearMap.congr_fun (W.comm_DD i'.castSucc j'.castSucc) a
    comm_DX := fun i j => by
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine LinearMap.ext fun u => Quotient.inductionOn u fun ⟨r, a⟩ => ?_
          simp only [↓reduceIte, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
            mkD, Fin.lastCases_last]
          apply Quotient.sound
          change (x ^ r) ((x ^ (r + 1)) (x (d (x a)) - (r : K) • x a) +
            (x ^ (r + 1)) (-(x (x (d a) - (r : K) • a)))) = (x ^ ((r + 1) + (r + 1))) a
          have h1 : d (x a) = x (d a) + a := by
            have hu := LinearMap.congr_fun hdx a
            simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at hu
            exact eq_add_of_sub_eq' hu
          have hsimp : x (d (x a)) - (r : K) • x a + -(x (x (d a) - (r : K) • a)) = x a := by
            rw [h1, map_add, map_sub, map_smul]; abel
          rw [← map_add, hsimp, ← end_pow_succ_apply', ← end_pow_add_apply]
          rw [show r + (r + 1 + 1) = r + 1 + (r + 1) by omega]
        · refine LinearMap.ext fun u => Quotient.inductionOn u fun ⟨r, a⟩ => ?_
          have hne_sym : Fin.last n ≠ j'.castSucc := Ne.symm (Fin.castSucc_ne_last j')
          simp only [hne_sym, ↓reduceIte, LinearMap.sub_apply,
            LinearMap.comp_apply, LinearMap.zero_apply, mkD, Fin.lastCases_last]
          apply Quotient.sound
          change (x ^ 0) ((x ^ (r + 1)) (x (d (W.X j'.castSucc a)) - (r : K) • W.X j'.castSucc a) +
            (x ^ (r + 1)) (-(W.X j'.castSucc (x (d a) - (r : K) • a)))) =
            (x ^ ((r + 1) + (r + 1))) 0
          rw [map_zero, ← map_add]
          have h1 : d (W.X j'.castSucc a) = W.X j'.castSucc (d a) := by
            have h := LinearMap.congr_fun (W.comm_DX (Fin.last n) j'.castSucc) a
            simp only [hne_sym, ↓reduceIte, LinearMap.sub_apply,
              LinearMap.comp_apply, LinearMap.zero_apply] at h
            exact sub_eq_zero.mp h
          have h2 : x (W.X j'.castSucc (d a)) = W.X j'.castSucc (x (d a)) := by
            simpa using hcomm_X j'.castSucc 1 (d a)
          rw [h1, h2, map_sub, map_smul, add_neg_cancel, map_zero, map_zero]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine LinearMap.ext fun u => Quotient.inductionOn u fun ⟨r, a⟩ => ?_
          simp only [Fin.castSucc_ne_last, ↓reduceIte, LinearMap.sub_apply,
            LinearMap.comp_apply, LinearMap.zero_apply, mkD, Fin.lastCases_castSucc]
          apply Quotient.sound
          change (x ^ 0) ((x ^ r) (W.D i'.castSucc (x a)) + (x ^ r) (-(x (W.D i'.castSucc a)))) =
            (x ^ (r + r)) 0
          have h1 : x (W.D i'.castSucc a) = W.D i'.castSucc (x a) := by
            simpa using hcomm_D_lt i' 1 a
          rw [map_zero, ← map_add, h1, add_neg_cancel, map_zero, map_zero]
        · refine LinearMap.ext fun u => Quotient.inductionOn u fun ⟨r, a⟩ => ?_
          have h := LinearMap.congr_fun (W.comm_DX i'.castSucc j'.castSucc) a
          by_cases hij : i' = j'
          · subst hij
            simp only [↓reduceIte, LinearMap.sub_apply, LinearMap.comp_apply,
              LinearMap.id_apply, mkD, Fin.lastCases_castSucc] at h ⊢
            apply Quotient.sound
            change (x ^ r) ((x ^ r) (W.D i'.castSucc (W.X i'.castSucc a)) +
              (x ^ r) (-(W.X i'.castSucc (W.D i'.castSucc a)))) = (x ^ (r + r)) a
            rw [← map_add, ← sub_eq_add_neg, h, end_pow_add_apply]
          · simp only [hij, Fin.castSucc_inj, ↓reduceIte, LinearMap.sub_apply,
              LinearMap.comp_apply, LinearMap.zero_apply, mkD, Fin.lastCases_castSucc] at h ⊢
            apply Quotient.sound
            change (x ^ 0) ((x ^ r) (W.D i'.castSucc (W.X j'.castSucc a)) +
              (x ^ r) (-(W.X j'.castSucc (W.D i'.castSucc a)))) = (x ^ (r + r)) 0
            rw [map_zero, ← map_add, ← sub_eq_add_neg, h, map_zero, map_zero]
  }
  -- Show WLoc is holonomic using G_k = image of F(2*k) under v ↦ ⟦(k, v)⟧
  have hWLoc : IsHolonomic WLoc := by
    rcases hW with ⟨F, C, hmono, hexh, hFX, hFD, hfin, hrank⟩
    have hmono' : Monotone F := filtration_mono hmono
    let mk_k (k : ℕ) : N →ₗ[K] Loc := {
      toFun := fun v => ⟦(k, v)⟧
      map_add' := fun a b => Quotient.sound (by
        change (x ^ (k + k)) (a + b) = (x ^ k) ((x ^ k) a + (x ^ k) b)
        rw [end_pow_add_apply, map_add])
      map_smul' := fun c a => rfl
    }
    let G : ℕ → Submodule K Loc := fun k => (F (2 * k)).map (mk_k k)
    refine ⟨G, C * 2 ^ (n + 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨x v, hmono' (by omega) (hFX (Fin.last n) (2 * k) ⟨v, hv, rfl⟩), ?_⟩
      apply Quotient.sound
      change (x ^ k) (x v) = (x ^ (k + 1)) v
      rw [end_pow_succ_apply']
    · intro u
      refine Quotient.inductionOn u fun ⟨r, v⟩ => ?_
      rcases hexh v with ⟨m, hm⟩
      refine ⟨r + m, (x ^ m) v, ?_, ?_⟩
      · have h1 := map_pow_le x (hFX (Fin.last n)) m m ⟨v, hm, rfl⟩
        exact hmono' (by omega) h1
      · apply Quotient.sound
        change (x ^ r) ((x ^ m) v) = (x ^ (r + m)) v
        rw [end_pow_add_apply]
    · intro i k
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨x (W.X i v), ?_, ?_⟩
      · have h1 := hFX i (2 * k) ⟨v, hv, rfl⟩
        have h2 := hFX (Fin.last n) (2 * k + 1) ⟨W.X i v, h1, rfl⟩
        exact hmono' (by omega) h2
      · apply Quotient.sound
        change (x ^ k) (x (W.X i v)) = (x ^ (k + 1)) (W.X i v)
        rw [end_pow_succ_apply']
    · intro i k
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨x (d v) - (k : K) • v, ?_, ?_⟩
        · apply (F (2 * (k + 1))).sub_mem
          · have h1 := hFD (Fin.last n) (2 * k) ⟨v, hv, rfl⟩
            have h2 := hFX (Fin.last n) (2 * k + 1) ⟨d v, h1, rfl⟩
            exact hmono' (by omega) h2
          · exact (F (2 * (k + 1))).smul_mem (k : K) (hmono' (by omega) hv)
        · simp only [WLoc, mkD, Fin.lastCases_last]; rfl
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨x (W.D i'.castSucc v), ?_, ?_⟩
        · have h1 := hFD i'.castSucc (2 * k) ⟨v, hv, rfl⟩
          have h2 := hFX (Fin.last n) (2 * k + 1) ⟨W.D i'.castSucc v, h1, rfl⟩
          exact hmono' (by omega) h2
        · simp only [WLoc, mkD, Fin.lastCases_castSucc]
          apply Quotient.sound
          change (x ^ k) (x (W.D i'.castSucc v)) = (x ^ (k + 1)) (W.D i'.castSucc v)
          rw [end_pow_succ_apply']
    · intro k
      have : Module.Finite K (F (2 * k)) := hfin (2 * k)
      exact Module.Finite.map (F (2 * k)) (mk_k k)
    · intro k
      have : Module.Finite K (F (2 * k)) := hfin (2 * k)
      calc Module.finrank K (G k)
          ≤ Module.finrank K (F (2 * k)) := Submodule.finrank_map_le (mk_k k) (F (2 * k))
        _ ≤ C * (2 * k + 1) ^ (n + 1) := hrank (2 * k)
        _ ≤ C * (2 * (k + 1)) ^ (n + 1) := by gcongr; omega
        _ = C * 2 ^ (n + 1) * (k + 1) ^ (n + 1) := by rw [mul_pow, mul_assoc]
  -- Embed N into Loc via v ↦ ⟦(0, v)⟧ and take quotient Q = Loc ⧸ range ι
  let ι : N →ₗ[K] Loc := {
    toFun := fun v => ⟦(0, v)⟧
    map_add' := fun a b => Quotient.sound (by
      change (x ^ (0 + 0)) (a + b) = (x ^ 0) ((x ^ 0) a + (x ^ 0) b); simp)
    map_smul' := fun c a => rfl
  }
  have hιX : ∀ i, (LinearMap.range ι).map (WLoc.X i) ≤ LinearMap.range ι := by
    rintro i _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨W.X i v, rfl⟩
  have hιD : ∀ i, (LinearMap.range ι).map (WLoc.D i) ≤ LinearMap.range ι := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨d v, ?_⟩
      simp only [WLoc, mkD, Fin.lastCases_last]
      apply Quotient.sound
      change (x ^ (0 + 1)) (d v) = (x ^ 0) (x (d v) - ((0 : ℕ) : K) • v)
      simp
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨W.D i'.castSucc v, by simp only [WLoc, mkD, Fin.lastCases_castSucc]; rfl⟩
  let Q := Loc ⧸ LinearMap.range ι
  let WQ := WLoc.quotient (LinearMap.range ι) hιX hιD
  have hWQ : IsHolonomic WQ := hWLoc.quotient hιX hιD
  -- Q0 = ker (WQ.X last) is holonomic as a WeylMod n K Q0
  let Q0 := LinearMap.ker (WQ.X (Fin.last n))
  have hQ0X : ∀ i : Fin n, Q0.map (WQ.init.X i) ≤ Q0 := by
    rintro i _ ⟨q, hq, rfl⟩
    change WQ.X (Fin.last n) (WQ.X i.castSucc q) = 0
    rw [show WQ.X (Fin.last n) (WQ.X i.castSucc q) = WQ.X i.castSucc (WQ.X (Fin.last n) q) from
      LinearMap.congr_fun (WQ.comm_XX (Fin.last n) i.castSucc) q]
    rw [LinearMap.mem_ker.mp hq, map_zero]
  have hQ0D : ∀ i : Fin n, Q0.map (WQ.init.D i) ≤ Q0 := by
    rintro i _ ⟨q, hq, rfl⟩
    change WQ.X (Fin.last n) (WQ.D i.castSucc q) = 0
    have hc := WQ.comm_DX i.castSucc (Fin.last n)
    simp only [Fin.castSucc_ne_last, ↓reduceIte] at hc
    rw [show WQ.X (Fin.last n) (WQ.D i.castSucc q) = WQ.D i.castSucc (WQ.X (Fin.last n) q) from
      (LinearMap.congr_fun (sub_eq_zero.mp hc) q).symm]
    rw [LinearMap.mem_ker.mp hq, map_zero]
  let WQ0 : WeylMod n K Q0 := WQ.init.submodule Q0 hQ0X hQ0D
  have hWQ0 : IsHolonomic WQ0 := by
    rcases hWQ with ⟨FQ, CQ, hmonoQ, hexhQ, hFXQ, hFDQ, hfinQ, hrankQ⟩
    have hmonoQ' : Monotone FQ := filtration_mono hmonoQ
    let FQ0 : ℕ → Submodule K Q0 := fun k => (FQ k).comap Q0.subtype
    have hfinQ0 : ∀ k, Module.Finite K (FQ0 k) := fun k => by
      have : Module.Finite K (FQ k) := hfinQ k
      let emb : FQ0 k →ₗ[K] FQ k :=
        { toFun := fun u => ⟨u.1.1, u.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact Module.Finite.of_injective emb (fun u v h => by
        exact Subtype.ext (Subtype.ext (congr_arg (fun w : FQ k => w.1) h)))
    refine ⟨FQ0, CQ * 2 ^ (n + 1), ?_, ?_, ?_, ?_, hfinQ0, ?_⟩
    · intro k; exact Submodule.comap_mono (hmonoQ k)
    · rintro ⟨q, hq⟩
      rcases hexhQ q with ⟨k, hk⟩; exact ⟨k, hk⟩
    · intro i k
      rintro _ ⟨⟨q, hq⟩, hqk, rfl⟩
      exact hFXQ i.castSucc k ⟨q, hqk, rfl⟩
    · intro i k
      rintro _ ⟨⟨q, hq⟩, hqk, rfl⟩
      exact hFDQ i.castSucc k ⟨q, hqk, rfl⟩
    · intro m
      have : Module.Finite K (FQ (2 * m)) := hfinQ (2 * m)
      have : Module.Finite K (FQ0 m) := hfinQ0 m
      let xQ := WQ.X (Fin.last n)
      let dQ := WQ.D (Fin.last n)
      have hdxQ : dQ.comp xQ - xQ.comp dQ = LinearMap.id := by
        simpa using WQ.comm_DX (Fin.last n) (Fin.last n)
      let Ψ : (Fin (m + 1) → FQ0 m) →ₗ[K] FQ (2 * m) := {
        toFun := fun u => ⟨∑ j : Fin (m + 1), (dQ ^ (j : ℕ)) (u j).1.1, by
          apply Submodule.sum_mem
          intro j _
          have h1 : (dQ ^ (j : ℕ)) (u j).1.1 ∈ FQ (m + (j : ℕ)) :=
            map_pow_le dQ (hFDQ (Fin.last n)) j m ⟨(u j).1.1, (u j).2, rfl⟩
          exact hmonoQ' (by omega) h1⟩
        map_add' := fun u v => Subtype.ext (by simp [map_add, Finset.sum_add_distrib])
        map_smul' := fun c u => Subtype.ext (by simp [map_smul, Finset.smul_sum])
      }
      have hΨ_inj : Function.Injective Ψ := by
        classical
        rw [injective_iff_map_eq_zero]
        intro u hu
        by_contra hne
        have hne' : ∃ j : Fin (m + 1), u j ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun j => u j ≠ 0)
        have hS : S.Nonempty := by
          rcases hne' with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        let r := S.max' hS
        have hr_mem : u r ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        have hr_max : ∀ j : Fin (m + 1), (r : ℕ) < (j : ℕ) → u j = 0 := by
          intro j hj
          by_contra huj
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj⟩
          exact not_le_of_gt hj (Finset.le_max' S j hjS)
        have hsum0 : ∑ j : Fin (m + 1), (dQ ^ (j : ℕ)) (u j).1.1 = 0 := congr_arg Subtype.val hu
        have happ : (xQ ^ (r : ℕ)) (∑ j : Fin (m + 1), (dQ ^ (j : ℕ)) (u j).1.1) = 0 := by
          rw [hsum0, map_zero]
        rw [map_sum] at happ
        have hterm : ∀ j : Fin (m + 1), j ≠ r → (xQ ^ (r : ℕ)) ((dQ ^ (j : ℕ)) (u j).1.1) = 0 := by
          intro j hjr
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjr) with hlt | hgt
          · exact (X_pow_D_pow_of_X_eq_zero hdxQ (LinearMap.mem_ker.mp (u j).1.2)).2 r j hlt
          · rw [hr_max j hgt]; simp
        rw [Finset.sum_eq_single r (fun j _ hjr => hterm j hjr) (by simp)] at happ
        rw [(X_pow_D_pow_of_X_eq_zero hdxQ (LinearMap.mem_ker.mp (u r).1.2)).1 r] at happ
        have hc_ne : ((-1 : K) ^ (r : ℕ) * ((r : ℕ).factorial : K)) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        have hur0 : (u r).1.1 = 0 := (smul_eq_zero.mp happ).resolve_left hc_ne
        exact hr_mem (Subtype.ext (Subtype.ext hur0))
      have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hle
      have hle2 : (m + 1) * Module.finrank K (FQ0 m) ≤
          (m + 1) * (CQ * 2 ^ (n + 1) * (m + 1) ^ n) := by
        calc (m + 1) * Module.finrank K (FQ0 m)
            ≤ Module.finrank K (FQ (2 * m)) := hle
          _ ≤ CQ * (2 * m + 1) ^ (n + 1) := hrankQ (2 * m)
          _ ≤ CQ * (2 * (m + 1)) ^ (n + 1) := by gcongr; omega
          _ = (m + 1) * (CQ * 2 ^ (n + 1) * (m + 1) ^ n) := by
              rw [mul_pow, pow_succ']; ring
      exact Nat.le_of_mul_le_mul_left hle2 (Nat.succ_pos m)
  -- Equivalence (N ⧸ range x) ≃ₗ[K] Q0 intertwining WeylMod n
  let toQ0_raw : N →ₗ[K] Q0 := {
    toFun := fun v => ⟨Submodule.Quotient.mk ⟦(1, v)⟧, by
      change Submodule.Quotient.mk (p := LinearMap.range ι) ⟦(1, x v)⟧ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨v, Quotient.sound ?_⟩
      change (x ^ 1) v = (x ^ 0) (x v)
      simp⟩
    map_add' := fun a b => Subtype.ext (by
      change Submodule.Quotient.mk (p := LinearMap.range ι) ⟦(1, a + b)⟧ =
        Submodule.Quotient.mk (p := LinearMap.range ι) (⟦(1, a)⟧ + ⟦(1, b)⟧)
      congr 1
      apply Quotient.sound
      change (x ^ (1 + 1)) (a + b) = (x ^ 1) ((x ^ 1) a + (x ^ 1) b)
      rw [end_pow_add_apply, map_add])
    map_smul' := fun c a => Subtype.ext rfl
  }
  have hker_eq : LinearMap.ker toQ0_raw = LinearMap.range x := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      have h0 : Submodule.Quotient.mk (p := LinearMap.range ι) ⟦(1, v)⟧ = 0 :=
        congr_arg Subtype.val hv
      rw [Submodule.Quotient.mk_eq_zero] at h0
      rcases h0 with ⟨w, hw⟩
      have heq := Quotient.exact hw
      change (x ^ 1) w = (x ^ 0) v at heq
      simp only [pow_one, pow_zero, Module.End.one_apply] at heq
      exact ⟨w, heq⟩
    · rintro ⟨w, rfl⟩
      apply Subtype.ext
      change Submodule.Quotient.mk (p := LinearMap.range ι) ⟦(1, x w)⟧ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨w, Quotient.sound (by change (x ^ 1) w = (x ^ 0) (x w); simp)⟩
  have hsurj : Function.Surjective toQ0_raw := by
    rintro ⟨q, hq⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range ι) q
    obtain ⟨⟨r, v⟩, rfl⟩ := Quotient.exists_rep u
    have h0 : Submodule.Quotient.mk (p := LinearMap.range ι) ⟦(r, x v)⟧ = 0 := hq
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0 with ⟨w, hw⟩
    have heq := Quotient.exact hw
    change (x ^ r) w = (x ^ 0) (x v) at heq
    simp only [pow_zero, Module.End.one_apply] at heq
    refine ⟨w, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (p := LinearMap.range ι) ⟦(1, w)⟧ =
      Submodule.Quotient.mk (p := LinearMap.range ι) ⟦(r, v)⟧
    congr 1
    apply Quotient.sound
    change (x ^ r) w = (x ^ 1) v
    simpa using heq
  let e1 : (N ⧸ LinearMap.range x) ≃ₗ[K] Q0 :=
    (Submodule.quotEquivOfEq (LinearMap.range x) (LinearMap.ker toQ0_raw) hker_eq.symm).trans
      (toQ0_raw.quotKerEquivOfSurjective hsurj)
  have he1_mk : ∀ v : N, e1 (Submodule.Quotient.mk v) = toQ0_raw v := fun _ => rfl
  have he1_symm : ∀ v : N, e1.symm (toQ0_raw v) = Submodule.Quotient.mk v := fun v => by
    apply e1.injective; rw [e1.apply_symm_apply, he1_mk]
  exact isHolonomic_of_equiv WQ0
    (W.init.quotient (LinearMap.range x) (range_X_last_stable_X W) (range_X_last_stable_D W))
    e1.symm
    (fun i u => by
      obtain ⟨v, rfl⟩ := hsurj u
      have hXv : WQ0.X i (toQ0_raw v) = toQ0_raw (W.X i.castSucc v) := rfl
      rw [hXv, he1_symm, he1_symm]; rfl)
    (fun i u => by
      obtain ⟨v, rfl⟩ := hsurj u
      have hDv : WQ0.D i (toQ0_raw v) = toQ0_raw (W.D i.castSucc v) := by
        apply Subtype.ext
        change Submodule.Quotient.mk (p := LinearMap.range ι) (mkD i.castSucc ⟦(1, v)⟧) =
          Submodule.Quotient.mk (p := LinearMap.range ι) ⟦(1, W.D i.castSucc v)⟧
        simp only [mkD, Fin.lastCases_castSucc]; rfl
      rw [hDv, he1_symm, he1_symm]; rfl)
    hWQ0

/-- Full inductive step: M / range (W.X last) is holonomic for any holonomic W. -/
lemma isHolonomic_quotient_X_last {n : ℕ} {K M : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] (W : WeylMod (n + 1) K M) (hW : IsHolonomic W) :
    IsHolonomic (W.init.quotient (LinearMap.range (W.X (Fin.last n)))
      (range_X_last_stable_X W) (range_X_last_stable_D W)) := by
  let x := W.X (Fin.last n)
  let T := xTorsion W
  let Mbar := M ⧸ T
  let Wbar := W.quotient T (xTorsion_map_X W) (xTorsion_map_D W)
  have hWbar : IsHolonomic Wbar := hW.quotient (xTorsion_map_X W) (xTorsion_map_D W)
  have hxbar : Function.Injective (Wbar.X (Fin.last n)) := by
    rw [injective_iff_map_eq_zero]
    intro u
    refine Submodule.Quotient.induction_on T u fun v hv => ?_
    have hv' : x v ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hv
    rcases hv' with ⟨r, hr⟩
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨r + 1, by rw [end_pow_succ_apply']; exact hr⟩
  have hbar_hol := isHolonomic_quotient_X_last_of_injective Wbar hWbar hxbar
  let proj : M →ₗ[K] (Mbar ⧸ LinearMap.range (Wbar.X (Fin.last n))) :=
    (LinearMap.range (Wbar.X (Fin.last n))).mkQ.comp T.mkQ
  have hker : LinearMap.ker proj = LinearMap.range x := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, proj]
    constructor
    · rintro ⟨u, hu⟩
      refine Submodule.Quotient.induction_on T u (fun w hw => ?_) hu
      have hdiff : x w - v ∈ T := (Submodule.Quotient.eq T).mp hw
      rcases xTorsion_le_range_X W hdiff with ⟨y, hy⟩
      refine ⟨w - y, ?_⟩
      rw [map_sub, hy]; abel
    · rintro ⟨w, rfl⟩
      exact ⟨Submodule.Quotient.mk w, rfl⟩
  have hsurj : Function.Surjective proj :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  let e : (M ⧸ LinearMap.range x) ≃ₗ[K] (Mbar ⧸ LinearMap.range (Wbar.X (Fin.last n))) :=
    (Submodule.quotEquivOfEq (LinearMap.range x) (LinearMap.ker proj) hker.symm).trans
      (proj.quotKerEquivOfSurjective hsurj)
  have he_symm : ∀ v : M, e.symm (proj v) = Submodule.Quotient.mk v := fun v => by
    apply e.injective; rw [e.apply_symm_apply]; rfl
  exact isHolonomic_of_equiv _
    (W.init.quotient (LinearMap.range x) (range_X_last_stable_X W) (range_X_last_stable_D W))
    e.symm
    (fun i u => by
      obtain ⟨v, rfl⟩ := hsurj u
      rw [show (Wbar.init.quotient (LinearMap.range (Wbar.X (Fin.last n)))
        (range_X_last_stable_X Wbar) (range_X_last_stable_D Wbar)).X i (proj v) =
        proj (W.X i.castSucc v) from rfl, he_symm, he_symm]; rfl)
    (fun i u => by
      obtain ⟨v, rfl⟩ := hsurj u
      rw [show (Wbar.init.quotient (LinearMap.range (Wbar.X (Fin.last n)))
        (range_X_last_stable_X Wbar) (range_X_last_stable_D Wbar)).D i (proj v) =
        proj (W.D i.castSucc v) from rfl, he_symm, he_symm]; rfl)
    hbar_hol

end QuotientByXLast

/-- Bernstein's pushforward theorem to a point: for any holonomic WeylMod n K M
over a CharZero field K, the coinvariant quotient M / (∑_i range D_i) is finite-dimensional. -/
theorem holonomic_coinv_finite :
    ∀ {n : ℕ} {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
      (W : WeylMod n K M), IsHolonomic W →
      Module.Finite K (M ⧸ (⨆ i : Fin n, LinearMap.range (W.D i)))
  | 0, K, M, _, _, _, _, W, hW => by
    have : Module.Finite K M := holonomic_zero_finite W hW
    exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  | n + 1, K, M, _, _, _, _, W, hW => by
    let W' := W.fourierLast
    have hW' : IsHolonomic W' := hW.fourierLast
    have hq := isHolonomic_quotient_X_last W' hW'
    have hfin_ind := holonomic_coinv_finite _ hq
    let S_all : Submodule K M := ⨆ i : Fin (n + 1), LinearMap.range (W.D i)
    let S_last : Submodule K M := LinearMap.range (W'.X (Fin.last n))
    have hle_last : S_last ≤ S_all := by
      have : W'.X (Fin.last n) = W.D (Fin.last n) := by simp [W', WeylMod.fourierLast]
      rw [show S_last = LinearMap.range (W.D (Fin.last n)) from by simp [S_last, this]]
      exact le_iSup (fun i : Fin (n + 1) => LinearMap.range (W.D i)) (Fin.last n)
    let f1 : (M ⧸ S_last) →ₗ[K] (M ⧸ S_all) := Submodule.factor hle_last
    let Wq := W'.init.quotient S_last (range_X_last_stable_X W') (range_X_last_stable_D W')
    have hker1 : (⨆ i : Fin n, LinearMap.range (Wq.D i)) ≤ LinearMap.ker f1 := by
      rw [iSup_le_iff]
      intro i
      rintro _ ⟨u, rfl⟩
      refine Submodule.Quotient.induction_on S_last u fun v => ?_
      rw [LinearMap.mem_ker]
      have hDi : W'.D i.castSucc = W.D i.castSucc := by
        simp [W', WeylMod.fourierLast, Fin.castSucc_ne_last]
      change Submodule.Quotient.mk (p := S_all) (W'.D i.castSucc v) = 0
      rw [hDi, Submodule.Quotient.mk_eq_zero]
      exact le_iSup (fun j : Fin (n + 1) => LinearMap.range (W.D j)) i.castSucc ⟨v, rfl⟩
    let f2 := Submodule.liftQ (⨆ i : Fin n, LinearMap.range (Wq.D i)) f1 hker1
    have hf2_surj : Function.Surjective f2 := fun u =>
      Submodule.Quotient.induction_on S_all u fun v =>
        ⟨Submodule.Quotient.mk (Submodule.Quotient.mk v), rfl⟩
    exact Module.Finite.of_surjective f2 hf2_surj

end WeylAlgebra

section PolyDiffEq

lemma totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (i : σ) (f : MvPolynomial σ R) :
    (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro d hd
  have hne : (MvPolynomial.pderiv i f).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_pderiv] at hne
  have hne' : f.coeff (d + Finsupp.single i 1) ≠ 0 := by
    intro h0; rw [h0] at hne; simp at hne
  have hmem : d + Finsupp.single i 1 ∈ f.support := MvPolynomial.mem_support_iff.mpr hne'
  have hle : (d + Finsupp.single i 1).sum (fun _ e => e) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ => s.sum (fun _ e => e)) hmem
  have hsum : d.sum (fun _ e => e) ≤ (d + Finsupp.single i 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _
  exact hsum.trans hle

lemma restrictTotalDegree_finrank {n : ℕ} (K : Type*) [Field K] (B : ℕ) :
    Module.finrank K (MvPolynomial.restrictTotalDegree (Fin n) K B) ≤ (B + 1) ^ n := by
  refine (Submodule.finrank_mono
    (MvPolynomial.restrictTotalDegree_le_restrictDegree (Fin n) K B)).trans ?_
  rw [MvPolynomial.restrictDegree,
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  simpa using Nat.card_le_card_of_injective
    (fun f : {f : Fin n →₀ ℕ | ∀ i, f i ≤ B} => fun i => (⟨f.1 i, Nat.lt_succ_of_le (f.2 i)⟩ : Fin (B + 1)))
    (fun f g h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))

private noncomputable def qPoly (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  1 + ∑ i : Fin n, MvPolynomial.X i ^ 2

private noncomputable def qK (n : ℕ) : MvPolynomial (Fin n) (RatFunc ℝ) :=
  MvPolynomial.map (algebraMap ℝ (RatFunc ℝ)) (qPoly n)

private lemma qK_ne_zero (n : ℕ) : qK n ≠ 0 := by
  intro h0
  have hev := congr_arg (MvPolynomial.eval (0 : Fin n → RatFunc ℝ)) h0
  simp [qK, qPoly] at hev

private lemma qK_mul_inj (n : ℕ) :
    Function.Injective (LinearMap.mul (RatFunc ℝ) (MvPolynomial (Fin n) (RatFunc ℝ)) (qK n)) :=
  mul_right_injective₀ (qK_ne_zero n)

private lemma mul_qK_pow (n k : ℕ) (f : MvPolynomial (Fin n) (RatFunc ℝ)) :
    ((LinearMap.mul (RatFunc ℝ) (MvPolynomial (Fin n) (RatFunc ℝ)) (qK n)) ^ k) f =
      qK n ^ k * f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [end_pow_succ_apply, ih, pow_succ']
    change qK n * (qK n ^ k * f) = qK n * qK n ^ k * f
    ring

private noncomputable def polyLocSetoid (n : ℕ) : Setoid (ℕ × MvPolynomial (Fin n) (RatFunc ℝ)) :=
  locSetoid (LinearMap.mul (RatFunc ℝ) (MvPolynomial (Fin n) (RatFunc ℝ)) (qK n)) (qK_mul_inj n)

private def PolyLoc (n : ℕ) : Type := Quotient (polyLocSetoid n)

private noncomputable def polyLocMk {n : ℕ} (r : ℕ)
    (f : MvPolynomial (Fin n) (RatFunc ℝ)) : PolyLoc n :=
  @Quotient.mk _ (polyLocSetoid n) (r, f)

private lemma polyLocSetoid_rel {n : ℕ} {r s : ℕ} {a b : MvPolynomial (Fin n) (RatFunc ℝ)}
    (h : (polyLocSetoid n).r (r, a) (s, b)) :
    qK n ^ s * a = qK n ^ r * b := by
  change ((LinearMap.mul (RatFunc ℝ) (MvPolynomial (Fin n) (RatFunc ℝ)) (qK n)) ^ s) a =
    ((LinearMap.mul (RatFunc ℝ) (MvPolynomial (Fin n) (RatFunc ℝ)) (qK n)) ^ r) b at h
  simpa only [mul_qK_pow] using h

private lemma polyLocMk_sound {n : ℕ} {r s : ℕ} {a b : MvPolynomial (Fin n) (RatFunc ℝ)}
    (h : qK n ^ s * a = qK n ^ r * b) : polyLocMk r a = polyLocMk s b := by
  apply @Quotient.sound _ (polyLocSetoid n)
  change ((LinearMap.mul (RatFunc ℝ) (MvPolynomial (Fin n) (RatFunc ℝ)) (qK n)) ^ s) a =
    ((LinearMap.mul (RatFunc ℝ) (MvPolynomial (Fin n) (RatFunc ℝ)) (qK n)) ^ r) b
  simpa only [mul_qK_pow] using h

private lemma polyLocMk_exact {n : ℕ} {r s : ℕ} {a b : MvPolynomial (Fin n) (RatFunc ℝ)}
    (h : polyLocMk r a = polyLocMk s b) : qK n ^ s * a = qK n ^ r * b :=
  polyLocSetoid_rel (@Quotient.exact _ (polyLocSetoid n) _ _ h)

private lemma polyLoc_surj {n : ℕ} (u : PolyLoc n) :
    ∃ (r : ℕ) (a : MvPolynomial (Fin n) (RatFunc ℝ)), polyLocMk r a = u := by
  obtain ⟨⟨r, a⟩, h⟩ := @Quotient.exists_rep _ (polyLocSetoid n) u
  exact ⟨r, a, h⟩

private noncomputable def polyLocAdd {n : ℕ} : PolyLoc n → PolyLoc n → PolyLoc n :=
  @Quotient.lift₂ _ _ _ (polyLocSetoid n) (polyLocSetoid n)
    (fun a b => polyLocMk (a.1 + b.1) (qK n ^ b.1 * a.2 + qK n ^ a.1 * b.2)) (by
      rintro ⟨r1, a1⟩ ⟨r2, a2⟩ ⟨s1, b1⟩ ⟨s2, b2⟩ h1 h2
      have h1' := polyLocSetoid_rel h1
      have h2' := polyLocSetoid_rel h2
      apply polyLocMk_sound
      calc qK n ^ (s1 + s2) * (qK n ^ r2 * a1 + qK n ^ r1 * a2)
          = qK n ^ s2 * qK n ^ r2 * (qK n ^ s1 * a1) +
              qK n ^ s1 * qK n ^ r1 * (qK n ^ s2 * a2) := by
            rw [pow_add]; ring
        _ = qK n ^ s2 * qK n ^ r2 * (qK n ^ r1 * b1) +
              qK n ^ s1 * qK n ^ r1 * (qK n ^ r2 * b2) := by
            rw [h1', h2']
        _ = qK n ^ (r1 + r2) * (qK n ^ s2 * b1 + qK n ^ s1 * b2) := by
            rw [pow_add]; ring)

private noncomputable def polyLocZero (n : ℕ) : PolyLoc n := polyLocMk 0 0

private noncomputable def polyLocNeg {n : ℕ} : PolyLoc n → PolyLoc n :=
  @Quotient.lift _ _ (polyLocSetoid n) (fun a => polyLocMk a.1 (-a.2)) (by
    rintro ⟨r, a⟩ ⟨s, b⟩ h
    have h' := polyLocSetoid_rel h
    apply polyLocMk_sound
    rw [mul_neg, mul_neg, h'])

private noncomputable instance instAddCommGroupPolyLoc (n : ℕ) : AddCommGroup (PolyLoc n) := {
  add := polyLocAdd
  zero := polyLocZero n
  neg := polyLocNeg
  nsmul := @nsmulRec (PolyLoc n) ⟨polyLocZero n⟩ ⟨polyLocAdd⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec (PolyLoc n) ⟨polyLocZero n⟩ ⟨polyLocAdd⟩ ⟨polyLocNeg⟩
    (@nsmulRec (PolyLoc n) ⟨polyLocZero n⟩ ⟨polyLocAdd⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  add_assoc := fun u v w => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    obtain ⟨s, b, rfl⟩ := polyLoc_surj v
    obtain ⟨t, c, rfl⟩ := polyLoc_surj w
    change polyLocMk ((r + s) + t) (qK n ^ t * (qK n ^ s * a + qK n ^ r * b) + qK n ^ (r + s) * c) =
      polyLocMk (r + (s + t)) (qK n ^ (s + t) * a + qK n ^ r * (qK n ^ t * b + qK n ^ s * c))
    exact polyLocMk_sound (by simp only [pow_add]; ring)
  zero_add := fun u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk (0 + r) (qK n ^ r * 0 + qK n ^ 0 * a) = polyLocMk r a
    exact polyLocMk_sound (by simp)
  add_zero := fun u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk (r + 0) (qK n ^ 0 * a + qK n ^ r * 0) = polyLocMk r a
    exact polyLocMk_sound (by simp)
  neg_add_cancel := fun u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk (r + r) (qK n ^ r * (-a) + qK n ^ r * a) = polyLocMk 0 0
    exact polyLocMk_sound (by simp)
  add_comm := fun u v => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    obtain ⟨s, b, rfl⟩ := polyLoc_surj v
    change polyLocMk (r + s) (qK n ^ s * a + qK n ^ r * b) =
      polyLocMk (s + r) (qK n ^ r * b + qK n ^ s * a)
    exact polyLocMk_sound (by simp only [pow_add]; ring)
}

private noncomputable instance instModulePolyLoc (n : ℕ) : Module (RatFunc ℝ) (PolyLoc n) := {
  smul := fun c => @Quotient.lift _ _ (polyLocSetoid n) (fun a => polyLocMk a.1 (c • a.2)) (by
    rintro ⟨r, a⟩ ⟨s, b⟩ h
    have h' := polyLocSetoid_rel h
    apply polyLocMk_sound
    rw [mul_smul_comm, mul_smul_comm, h'])
  one_smul := fun u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk r ((1 : RatFunc ℝ) • a) = polyLocMk r a
    exact polyLocMk_sound (by simp)
  mul_smul := fun c1 c2 u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk r ((c1 * c2) • a) = polyLocMk r (c1 • c2 • a)
    exact polyLocMk_sound (by rw [mul_smul])
  smul_zero := fun c => by
    change polyLocMk 0 (c • (0 : MvPolynomial (Fin n) (RatFunc ℝ))) = polyLocMk 0 0
    exact polyLocMk_sound (by simp)
  smul_add := fun c u v => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    obtain ⟨s, b, rfl⟩ := polyLoc_surj v
    change polyLocMk (r + s) (c • (qK n ^ s * a + qK n ^ r * b)) =
      polyLocMk (r + s) (qK n ^ s * (c • a) + qK n ^ r * (c • b))
    exact polyLocMk_sound (by simp [smul_add])
  add_smul := fun c1 c2 u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk r ((c1 + c2) • a) =
      polyLocMk (r + r) (qK n ^ r * (c1 • a) + qK n ^ r * (c2 • a))
    exact polyLocMk_sound (by simp only [pow_add, add_smul, MvPolynomial.smul_eq_C_mul]; ring)
  zero_smul := fun u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk r ((0 : RatFunc ℝ) • a) = polyLocMk 0 0
    exact polyLocMk_sound (by simp)
}

private noncomputable def polyLocDNum {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (r : ℕ) (f : MvPolynomial (Fin n) (RatFunc ℝ)) :
    MvPolynomial (Fin n) (RatFunc ℝ) :=
  let pK := MvPolynomial.map (algebraMap ℝ (RatFunc ℝ)) p
  qK n * MvPolynomial.pderiv i f +
  MvPolynomial.C (RatFunc.X - (r : RatFunc ℝ)) * f * MvPolynomial.pderiv i (qK n) +
  qK n * f * MvPolynomial.pderiv i pK

private lemma polyLoc_pderiv_qK_pow {n : ℕ} (i : Fin n) (k : ℕ)
    (f : MvPolynomial (Fin n) (RatFunc ℝ)) :
    qK n * MvPolynomial.pderiv i (qK n ^ k * f) =
      qK n ^ (k + 1) * MvPolynomial.pderiv i f +
      MvPolynomial.C (k : RatFunc ℝ) * qK n ^ k * f * MvPolynomial.pderiv i (qK n) := by
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.cast_succ, Nat.add_sub_cancel, map_add, map_natCast, map_one, pow_succ]
    ring

private noncomputable def polyLocX {n : ℕ} (i : Fin n) :
    PolyLoc n →ₗ[RatFunc ℝ] PolyLoc n := {
  toFun := @Quotient.lift _ _ (polyLocSetoid n) (fun a => polyLocMk a.1 (MvPolynomial.X i * a.2)) (by
    rintro ⟨r, a⟩ ⟨s, b⟩ h
    have h' := polyLocSetoid_rel h
    apply polyLocMk_sound
    rw [mul_left_comm, mul_left_comm (qK n ^ r), h'])
  map_add' := fun u v => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    obtain ⟨s, b, rfl⟩ := polyLoc_surj v
    change polyLocMk (r + s) (MvPolynomial.X i * (qK n ^ s * a + qK n ^ r * b)) =
      polyLocMk (r + s) (qK n ^ s * (MvPolynomial.X i * a) + qK n ^ r * (MvPolynomial.X i * b))
    exact polyLocMk_sound (by ring)
  map_smul' := fun c u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk r (MvPolynomial.X i * (c • a)) = polyLocMk r (c • (MvPolynomial.X i * a))
    exact polyLocMk_sound (by rw [mul_smul_comm])
}

private lemma polyLocDNum_smul {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) (r : ℕ)
    (c : RatFunc ℝ) (a : MvPolynomial (Fin n) (RatFunc ℝ)) :
    polyLocDNum p i r (c • a) = c • polyLocDNum p i r a := by
  have hp : MvPolynomial.pderiv i (c • a) = c • MvPolynomial.pderiv i a := by
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      zero_mul, zero_add, ← MvPolynomial.smul_eq_C_mul]
  simp only [polyLocDNum, hp, smul_add, mul_smul_comm, smul_mul_assoc]

private lemma polyLocD_well_defined {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n)
    {r s : ℕ} {a b : MvPolynomial (Fin n) (RatFunc ℝ)}
    (h : qK n ^ s * a = qK n ^ r * b) :
    polyLocMk (r + 1) (polyLocDNum p i r a) = polyLocMk (s + 1) (polyLocDNum p i s b) := by
  apply polyLocMk_sound
  let pK := MvPolynomial.map (algebraMap ℝ (RatFunc ℝ)) p
  have hL : qK n ^ (s + 1) * polyLocDNum p i r a =
      qK n * (qK n * MvPolynomial.pderiv i (qK n ^ s * a)) +
      MvPolynomial.C (RatFunc.X - ((r + s : ℕ) : RatFunc ℝ)) * qK n * (qK n ^ s * a) *
        MvPolynomial.pderiv i (qK n) +
      qK n * qK n * (qK n ^ s * a) * MvPolynomial.pderiv i pK := by
    rw [polyLoc_pderiv_qK_pow i s a]
    simp only [polyLocDNum, pK, Nat.cast_add, map_sub, map_add, pow_succ]
    ring
  have hR : qK n ^ (r + 1) * polyLocDNum p i s b =
      qK n * (qK n * MvPolynomial.pderiv i (qK n ^ r * b)) +
      MvPolynomial.C (RatFunc.X - ((s + r : ℕ) : RatFunc ℝ)) * qK n * (qK n ^ r * b) *
        MvPolynomial.pderiv i (qK n) +
      qK n * qK n * (qK n ^ r * b) * MvPolynomial.pderiv i pK := by
    rw [polyLoc_pderiv_qK_pow i r b]
    simp only [polyLocDNum, pK, Nat.cast_add, map_sub, map_add, pow_succ]
    ring
  rw [hL, hR, h, add_comm r s]

private lemma polyLocD_add_mk {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n)
    (r s : ℕ) (a b : MvPolynomial (Fin n) (RatFunc ℝ)) :
    polyLocMk (r + s + 1) (polyLocDNum p i (r + s) (qK n ^ s * a + qK n ^ r * b)) =
    polyLocMk ((r + 1) + (s + 1))
      (qK n ^ (s + 1) * polyLocDNum p i r a + qK n ^ (r + 1) * polyLocDNum p i s b) := by
  apply polyLocMk_sound
  have hexp : (r + 1) + (s + 1) = (r + s + 1) + 1 := by omega
  rw [hexp, pow_succ, mul_assoc]
  congr 1
  simp only [polyLocDNum, map_add, mul_add, add_mul, polyLoc_pderiv_qK_pow,
    Nat.cast_add, map_sub, pow_succ]
  ring

private noncomputable def polyLocD {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    PolyLoc n →ₗ[RatFunc ℝ] PolyLoc n := {
  toFun := @Quotient.lift _ _ (polyLocSetoid n)
    (fun a => polyLocMk (a.1 + 1) (polyLocDNum p i a.1 a.2)) (by
    rintro ⟨r, a⟩ ⟨s, b⟩ h
    exact polyLocD_well_defined p i (polyLocSetoid_rel h))
  map_add' := fun u v => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    obtain ⟨s, b, rfl⟩ := polyLoc_surj v
    exact polyLocD_add_mk p i r s a b
  map_smul' := fun c u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    exact congr_arg (polyLocMk (r + 1)) (polyLocDNum_smul p i r c a)
}

private lemma pderiv_comm {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (i j : σ) (f : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
    MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext d
    simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    rw [add_right_comm d (Finsupp.single i 1) (Finsupp.single j 1)]
    ring

private lemma polyLocDNum_comm {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i j : Fin n)
    (r : ℕ) (a : MvPolynomial (Fin n) (RatFunc ℝ)) :
    polyLocDNum p i (r + 1) (polyLocDNum p j r a) =
    polyLocDNum p j (r + 1) (polyLocDNum p i r a) := by
  let pK := MvPolynomial.map (algebraMap ℝ (RatFunc ℝ)) p
  simp only [polyLocDNum, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    sub_self, zero_mul, zero_add, Nat.cast_succ, map_sub, map_one]
  rw [pderiv_comm i j a, pderiv_comm i j (qK n), pderiv_comm i j pK]
  ring

private lemma polyLocDNum_comm_X_self {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n)
    (r : ℕ) (a : MvPolynomial (Fin n) (RatFunc ℝ)) :
    polyLocDNum p i r (MvPolynomial.X i * a) + -(MvPolynomial.X i * polyLocDNum p i r a) =
    qK n * a := by
  simp only [polyLocDNum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
  ring

private lemma polyLocDNum_comm_X_ne {n : ℕ} (p : MvPolynomial (Fin n) ℝ) {i j : Fin n}
    (hij : i ≠ j) (r : ℕ) (a : MvPolynomial (Fin n) (RatFunc ℝ)) :
    polyLocDNum p i r (MvPolynomial.X j * a) + -(MvPolynomial.X j * polyLocDNum p i r a) = 0 := by
  have hpx : MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin n) (RatFunc ℝ)) = 0 := by
    rw [MvPolynomial.pderiv_X]; simp [Ne.symm hij]
  simp only [polyLocDNum, MvPolynomial.pderiv_mul, hpx, zero_mul, zero_add]
  ring

private noncomputable def polyLocWeylMod {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    WeylMod n (RatFunc ℝ) (PolyLoc n) := {
  X := polyLocX
  D := polyLocD p
  comm_XX := fun i j => LinearMap.ext fun u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk r (MvPolynomial.X i * (MvPolynomial.X j * a)) =
      polyLocMk r (MvPolynomial.X j * (MvPolynomial.X i * a))
    exact polyLocMk_sound (by ring)
  comm_DD := fun i j => LinearMap.ext fun u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    change polyLocMk (r + 1 + 1) (polyLocDNum p i (r + 1) (polyLocDNum p j r a)) =
      polyLocMk (r + 1 + 1) (polyLocDNum p j (r + 1) (polyLocDNum p i r a))
    exact congr_arg (polyLocMk (r + 1 + 1)) (polyLocDNum_comm p i j r a)
  comm_DX := fun i j => LinearMap.ext fun u => by
    obtain ⟨r, a, rfl⟩ := polyLoc_surj u
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
      change polyLocMk ((r + 1) + (r + 1))
        (qK n ^ (r + 1) * polyLocDNum p i r (MvPolynomial.X i * a) +
         qK n ^ (r + 1) * (-(MvPolynomial.X i * polyLocDNum p i r a))) = polyLocMk r a
      apply polyLocMk_sound
      rw [← mul_add, polyLocDNum_comm_X_self, pow_add, pow_succ]
      ring
    · simp only [hij, ↓reduceIte, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply]
      change polyLocMk ((r + 1) + (r + 1))
        (qK n ^ (r + 1) * polyLocDNum p i r (MvPolynomial.X j * a) +
         qK n ^ (r + 1) * (-(MvPolynomial.X j * polyLocDNum p i r a))) = polyLocMk 0 0
      apply polyLocMk_sound
      rw [← mul_add, polyLocDNum_comm_X_ne p hij, mul_zero, mul_zero, mul_zero]
}

private lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial σ R) :
    (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

private lemma polyLocWeylMod_holonomic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsHolonomic (polyLocWeylMod p) := by
  let K := RatFunc ℝ
  let R := MvPolynomial (Fin n) K
  let pK : R := MvPolynomial.map (algebraMap ℝ K) p
  let d : ℕ := p.totalDegree + 3
  have hd_def : d = p.totalDegree + 3 := rfl
  have hq_deg : (qK n).totalDegree ≤ 2 := by
    have h1 : (qK n).totalDegree ≤ (qPoly n).totalDegree := totalDegree_map_le _ _
    refine h1.trans ?_
    change (1 + ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree ≤ 2
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    rw [sq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hp_deg : pK.totalDegree ≤ p.totalDegree := totalDegree_map_le _ _
  let mk_k (k : ℕ) : R →ₗ[K] PolyLoc n := {
    toFun := fun f => polyLocMk k f
    map_add' := fun a b => by
      change polyLocMk k (a + b) = polyLocMk (k + k) (qK n ^ k * a + qK n ^ k * b)
      exact polyLocMk_sound (by simp only [pow_add]; ring)
    map_smul' := fun c a => by
      change polyLocMk k (c • a) = polyLocMk k (c • a)
      rfl
  }
  let F : ℕ → Submodule K (PolyLoc n) :=
    fun k => (MvPolynomial.restrictTotalDegree (Fin n) K (d * k)).map (mk_k k)
  refine ⟨F, d ^ n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hf
    have hdk : d * (k + 1) = d * k + d := by ring
    refine ⟨qK n * f, ?_, ?_⟩
    · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
      have h1 := MvPolynomial.totalDegree_mul (qK n) f
      omega
    · change polyLocMk (k + 1) (qK n * f) = polyLocMk k f
      exact polyLocMk_sound (by simp only [pow_succ']; ring)
  · intro u
    obtain ⟨r, f, rfl⟩ := polyLoc_surj u
    let m := f.totalDegree
    refine ⟨r + m, qK n ^ m * f, ?_, ?_⟩
    · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
      have h1 := MvPolynomial.totalDegree_mul (qK n ^ m) f
      have h2 : (qK n ^ m).totalDegree ≤ m * (qK n).totalDegree :=
        MvPolynomial.totalDegree_pow (qK n) m
      have h3 : m * (qK n).totalDegree ≤ 2 * m := by nlinarith
      have h4 : 3 * m ≤ d * (r + m) := by nlinarith
      omega
    · change polyLocMk (r + m) (qK n ^ m * f) = polyLocMk r f
      exact polyLocMk_sound (by simp only [pow_add]; ring)
  · intro i k
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hf
    have hdk : d * (k + 1) = d * k + d := by ring
    refine ⟨qK n * (MvPolynomial.X i * f), ?_, ?_⟩
    · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
      have h1 := MvPolynomial.totalDegree_mul (qK n) (MvPolynomial.X i * f)
      have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.X i : R) f
      have h3 : (MvPolynomial.X i : R).totalDegree ≤ 1 := by simp [MvPolynomial.totalDegree_X]
      omega
    · change polyLocMk (k + 1) (qK n * (MvPolynomial.X i * f)) = polyLocMk k (MvPolynomial.X i * f)
      exact polyLocMk_sound (by simp only [pow_succ']; ring)
  · intro i k
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hf
    have hdk : d * (k + 1) = d * k + d := by ring
    refine ⟨polyLocDNum p i k f, ?_, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
    have ht1 : (qK n * MvPolynomial.pderiv i f).totalDegree ≤ d * (k + 1) := by
      have := MvPolynomial.totalDegree_mul (qK n) (MvPolynomial.pderiv i f)
      have := totalDegree_pderiv_le i f
      omega
    have ht2 : (MvPolynomial.C (RatFunc.X - (k : K)) * f * MvPolynomial.pderiv i (qK n)).totalDegree ≤
        d * (k + 1) := by
      have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (RatFunc.X - (k : K)) * f)
        (MvPolynomial.pderiv i (qK n))
      have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (RatFunc.X - (k : K)) : R) f
      have h3 : (MvPolynomial.C (RatFunc.X - (k : K)) : R).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have h4 := totalDegree_pderiv_le i (qK n)
      omega
    have ht3 : (qK n * f * MvPolynomial.pderiv i pK).totalDegree ≤ d * (k + 1) := by
      have h1 := MvPolynomial.totalDegree_mul (qK n * f) (MvPolynomial.pderiv i pK)
      have h2 := MvPolynomial.totalDegree_mul (qK n) f
      have h3 := totalDegree_pderiv_le i pK
      omega
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ht1 ht2)) ht3)
  · intro k
    exact Module.Finite.map _ (mk_k k)
  · intro k
    calc Module.finrank K (F k)
        ≤ Module.finrank K (MvPolynomial.restrictTotalDegree (Fin n) K (d * k)) :=
          Submodule.finrank_map_le (mk_k k) _
      _ ≤ (d * k + 1) ^ n := restrictTotalDegree_finrank K _
      _ ≤ (d * (k + 1)) ^ n := by gcongr; rw [Nat.mul_succ]; omega
      _ = d ^ n * (k + 1) ^ n := mul_pow d (k + 1) n

/-- Existence of a polynomial-coefficient difference equation for q^z * exp(p) in MvPolynomial. -/
theorem exists_poly_diff_eq {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    let q : MvPolynomial (Fin n) ℝ := 1 + ∑ i : Fin n, MvPolynomial.X i ^ 2
    ∃ (m N : ℕ) (c : Fin (m + 1) → Polynomial ℝ) (H : Fin n → MvPolynomial (Fin n) (Polynomial ℝ)),
      c (Fin.last m) ≠ 0 ∧
      (MvPolynomial.map Polynomial.C q) ^ (N + 1) *
          (∑ j : Fin (m + 1), MvPolynomial.C (c j) * (MvPolynomial.map Polynomial.C q) ^ (j : ℕ)) =
        ∑ i : Fin n,
          ((MvPolynomial.map Polynomial.C q) * MvPolynomial.pderiv i (H i) +
           MvPolynomial.C (Polynomial.X - Polynomial.C (N : ℝ)) * (H i) *
             MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C q) +
           (MvPolynomial.map Polynomial.C q) * (H i) *
             MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C p)) := by
  intro q
  classical
  let K := RatFunc ℝ
  let R := MvPolynomial (Fin n) K
  let M := PolyLoc n
  let WM := polyLocWeylMod p
  -- Apply Bernstein's theorem: M / (⨆ i, range D_i) is finite-dimensional over K = RatFunc ℝ!
  have hfin_coinv := holonomic_coinv_finite WM (polyLocWeylMod_holonomic p)
  let S_D : Submodule K M := ⨆ i : Fin n, LinearMap.range (WM.D i)
  let V := M ⧸ S_D
  let seq : ℕ → V := fun j => Submodule.Quotient.mk (polyLocMk 0 (qK n ^ j))
  have hnot_indep : ¬ LinearIndependent K seq := by
    intro hind
    have hcard := LinearIndependent.fintype_card_le_finrank
      (b := fun j : Fin (Module.finrank K V + 1) => seq j)
      (hind.comp Fin.val Fin.val_injective)
    simp at hcard
  rw [linearIndependent_iff'] at hnot_indep
  push Not at hnot_indep
  rcases hnot_indep with ⟨s, a_fun, hsum0, j0, hj0s, haj0⟩
  -- Find maximum m in s with a_fun m ≠ 0
  let s_nz : Finset ℕ := s.filter (fun j => a_fun j ≠ 0)
  have hs_nz : s_nz.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨hj0s, haj0⟩⟩
  let m : ℕ := s_nz.max' hs_nz
  have hm_mem : m ∈ s_nz := Finset.max'_mem s_nz hs_nz
  have hm_ne : a_fun m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  let a : Fin (m + 1) → K := fun j => if (j : ℕ) ∈ s_nz then a_fun j else 0
  have ham_ne : a (Fin.last m) ≠ 0 := by
    simp only [a, Fin.val_last, hm_mem, ↓reduceIte]
    exact hm_ne
  have hsum_fin : ∑ j : Fin (m + 1), a j • seq j = 0 := by
    have hs_eq : ∑ j ∈ s, a_fun j • seq j = ∑ j ∈ s_nz, a_fun j • seq j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hjs hnot
      have : a_fun j = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hjs, hne⟩)
      rw [this, zero_smul]
    rw [hs_eq] at hsum0
    have hsub : s_nz ⊆ Finset.range (m + 1) := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s_nz j hj))
    rw [← hsum0]
    rw [Fin.sum_univ_eq_sum_range (fun j => (if j ∈ s_nz then a_fun j else 0) • seq j) (m + 1)]
    simp_rw [ite_smul, zero_smul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (fun j => j ∈ s_nz) = s_nz := by
      ext j; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hj => hsub hj
    rw [hfilt]
  -- Extract g : Fin n → M with ∑ j, a j • polyLocMk 0 (qK n ^ j) = ∑ i, Dop i (g i)
  have hmem_SD : ∑ j : Fin (m + 1), a j • polyLocMk 0 (qK n ^ (j : ℕ)) ∈ S_D := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change S_D.mkQ (∑ j : Fin (m + 1), a j • polyLocMk 0 (qK n ^ (j : ℕ))) = 0
    simp only [map_sum, map_smul]
    exact hsum_fin
  let Φ : (Fin n → M) →ₗ[K] M := {
    toFun := fun g => ∑ i : Fin n, WM.D i (g i)
    map_add' := fun g₁ g₂ => by simp [map_add, Finset.sum_add_distrib]
    map_smul' := fun c g => by simp [map_smul, Finset.smul_sum]
  }
  have hSD_le : S_D ≤ LinearMap.range Φ := by
    refine iSup_le fun i => ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨Function.update (0 : Fin n → M) i v, ?_⟩
    change ∑ k : Fin n, WM.D k (Function.update (0 : Fin n → M) i v k) = WM.D i v
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [Function.update_of_ne hki]) (by simp)]
    simp
  rcases hSD_le hmem_SD with ⟨g, hg_sum⟩
  -- Represent each g i as polyLocMk r_i f_i and put over common denominator N
  have hrep : ∀ i : Fin n, ∃ pr : ℕ × R, polyLocMk pr.1 pr.2 = g i := fun i =>
    @Quotient.exists_rep _ (polyLocSetoid n) (g i)
  choose rf hrf using hrep
  let N : ℕ := Finset.univ.sup (fun i : Fin n => (rf i).1)
  let hK : Fin n → R := fun i => qK n ^ (N - (rf i).1) * (rf i).2
  have hg_eq : ∀ i : Fin n, g i = polyLocMk N (hK i) := fun i => by
    rw [← hrf i]
    apply polyLocMk_sound
    have hle : (rf i).1 ≤ N := Finset.le_sup (f := fun j : Fin n => (rf j).1) (Finset.mem_univ i)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
  -- Rewrite the identity in M as an identity in R = MvPolynomial (Fin n) K
  have hLHS_M : ∑ j : Fin (m + 1), a j • polyLocMk 0 (qK n ^ (j : ℕ)) =
      polyLocMk 0 (∑ j : Fin (m + 1), MvPolynomial.C (a j) * qK n ^ (j : ℕ)) := by
    have hsum_mk : ∀ (s : Finset (Fin (m + 1))) (F : Fin (m + 1) → R),
        ∑ j ∈ s, polyLocMk 0 (F j) = polyLocMk 0 (∑ j ∈ s, F j) := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons j s hj ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih]
        change polyLocMk (0 + 0) (qK n ^ 0 * F j + qK n ^ 0 * ∑ x ∈ s, F x) =
          polyLocMk 0 (F j + ∑ x ∈ s, F x)
        exact polyLocMk_sound (by simp)
    calc ∑ j : Fin (m + 1), a j • polyLocMk 0 (qK n ^ (j : ℕ))
        = ∑ j : Fin (m + 1), polyLocMk 0 (MvPolynomial.C (a j) * qK n ^ (j : ℕ)) := by
          congr 1; ext j
          change polyLocMk 0 (a j • qK n ^ (j : ℕ)) = _
          rw [MvPolynomial.smul_eq_C_mul]
      _ = polyLocMk 0 (∑ j : Fin (m + 1), MvPolynomial.C (a j) * qK n ^ (j : ℕ)) := hsum_mk _ _
  have hRHS_M : ∑ i : Fin n, WM.D i (g i) = polyLocMk (N + 1) (∑ i : Fin n, polyLocDNum p i N (hK i)) := by
    have hsum_mkN : ∀ (s : Finset (Fin n)) (F : Fin n → R),
        ∑ i ∈ s, polyLocMk (N + 1) (F i) = polyLocMk (N + 1) (∑ i ∈ s, F i) := by
      intro s F
      induction s using Finset.cons_induction with
      | empty =>
        change polyLocMk 0 0 = polyLocMk (N + 1) 0
        exact polyLocMk_sound (by simp)
      | cons i s hi ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih]
        change polyLocMk ((N + 1) + (N + 1))
          (qK n ^ (N + 1) * F i + qK n ^ (N + 1) * ∑ x ∈ s, F x) =
          polyLocMk (N + 1) (F i + ∑ x ∈ s, F x)
        exact polyLocMk_sound (by simp only [pow_add]; ring)
    calc ∑ i : Fin n, WM.D i (g i)
        = ∑ i : Fin n, polyLocMk (N + 1) (polyLocDNum p i N (hK i)) := by
          congr 1; ext i; rw [hg_eq i]; rfl
      _ = polyLocMk (N + 1) (∑ i : Fin n, polyLocDNum p i N (hK i)) := hsum_mkN _ _
  have heq_M : polyLocMk 0 (∑ j : Fin (m + 1), MvPolynomial.C (a j) * qK n ^ (j : ℕ)) =
      polyLocMk (N + 1) (∑ i : Fin n, polyLocDNum p i N (hK i)) := by
    rw [← hLHS_M, ← hRHS_M]
    exact hg_sum.symm
  have heq_R : qK n ^ (N + 1) * (∑ j : Fin (m + 1), MvPolynomial.C (a j) * qK n ^ (j : ℕ)) =
      ∑ i : Fin n, polyLocDNum p i N (hK i) := by
    simpa only [pow_zero, one_mul] using polyLocMk_exact heq_M
  -- Clear denominators in K = RatFunc ℝ = FractionRing (Polynomial ℝ)
  let S_coeff : Finset K :=
    (Finset.univ.image a) ∪
    (Finset.univ.biUnion fun i : Fin n => (hK i).support.image (fun d => (hK i).coeff d))
  obtain ⟨⟨b, hb_mem⟩, hb_int⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial ℝ)) S_coeff id
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have ha_int : ∀ j : Fin (m + 1), ∃ cj : Polynomial ℝ,
      algebraMap (Polynomial ℝ) K cj = algebraMap (Polynomial ℝ) K b * a j := by
    intro j
    have hj : a j ∈ S_coeff := Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ j))
    rcases hb_int (a j) hj with ⟨cj, hcj⟩
    exact ⟨cj, by simpa [Algebra.smul_def] using hcj⟩
  choose c hc using ha_int
  have hcoeff_int : ∀ (i : Fin n) (d : Fin n →₀ ℕ), ∃ g : Polynomial ℝ,
      algebraMap (Polynomial ℝ) K g = algebraMap (Polynomial ℝ) K b * (hK i).coeff d := by
    intro i d
    by_cases hd : d ∈ (hK i).support
    · have hmem : (hK i).coeff d ∈ S_coeff := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hd⟩)
      rcases hb_int ((hK i).coeff d) hmem with ⟨g, hg'⟩
      exact ⟨g, by simpa [Algebra.smul_def] using hg'⟩
    · refine ⟨0, ?_⟩
      rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero, map_zero]
  choose Hcoeff hHcoeff using hcoeff_int
  let H : Fin n → MvPolynomial (Fin n) (Polynomial ℝ) := fun i =>
    ∑ d ∈ (hK i).support, MvPolynomial.monomial d (Hcoeff i d)
  have hH_map : ∀ i : Fin n, MvPolynomial.map (algebraMap (Polynomial ℝ) K) (H i) =
      MvPolynomial.C (algebraMap (Polynomial ℝ) K b) * hK i := by
    intro i
    ext d
    rw [MvPolynomial.coeff_C_mul]
    simp only [H, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ (hK i).support
    · rw [Finset.sum_eq_single d (fun e _ hed => by simp [hed]) (fun h => absurd hd h)]
      simp [hHcoeff i d]
    · rw [Finset.sum_eq_zero (fun e he => by
        have hed : e ≠ d := fun h => hd (h ▸ he)
        simp [hed])]
      rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero]
  have hcm_ne : c (Fin.last m) ≠ 0 := by
    intro h0
    have h1 := hc (Fin.last m)
    rw [h0, map_zero] at h1
    have hbK : algebraMap (Polynomial ℝ) K b ≠ 0 := by
      intro hb0
      exact hb_ne (IsFractionRing.injective (Polynomial ℝ) K (hb0.trans (map_zero _).symm))
    exact mul_ne_zero hbK ham_ne h1.symm
  -- Lift the identity from MvPolynomial (Fin n) K to MvPolynomial (Fin n) (Polynomial ℝ)
  refine ⟨m, N, c, H, hcm_ne, ?_⟩
  apply MvPolynomial.map_injective (algebraMap (Polynomial ℝ) K)
    (IsFractionRing.injective (Polynomial ℝ) K)
  have hmap_q : MvPolynomial.map (algebraMap (Polynomial ℝ) K) (MvPolynomial.map Polynomial.C q) = qK n := by
    rw [MvPolynomial.map_map]; rfl
  have hmap_p : MvPolynomial.map (algebraMap (Polynomial ℝ) K) (MvPolynomial.map Polynomial.C p) =
      MvPolynomial.map (algebraMap ℝ K) p := by
    rw [MvPolynomial.map_map]; rfl
  have hmap_X : algebraMap (Polynomial ℝ) K Polynomial.X = (RatFunc.X : K) := rfl
  have hmap_pderiv : ∀ (i : Fin n) (f : MvPolynomial (Fin n) (Polynomial ℝ)),
      MvPolynomial.map (algebraMap (Polynomial ℝ) K) (MvPolynomial.pderiv i f) =
        MvPolynomial.pderiv i (MvPolynomial.map (algebraMap (Polynomial ℝ) K) f) :=
    fun i f => (MvPolynomial.pderiv_map (φ := algebraMap (Polynomial ℝ) K) (f := f)).symm
  simp only [map_mul, map_pow, map_sum, map_add, MvPolynomial.map_C, hmap_pderiv, hmap_q, hmap_p,
    map_sub, map_natCast, hmap_X, hH_map, hc]
  have hLHS_eq : qK n ^ (N + 1) * ∑ j : Fin (m + 1),
      MvPolynomial.C (algebraMap (Polynomial ℝ) K b) * MvPolynomial.C (a j) * qK n ^ (j : ℕ) =
      MvPolynomial.C (algebraMap (Polynomial ℝ) K b) *
        (qK n ^ (N + 1) * ∑ j : Fin (m + 1), MvPolynomial.C (a j) * qK n ^ (j : ℕ)) := by
    calc qK n ^ (N + 1) * ∑ j : Fin (m + 1),
          MvPolynomial.C (algebraMap (Polynomial ℝ) K b) * MvPolynomial.C (a j) * qK n ^ (j : ℕ)
        = qK n ^ (N + 1) * ∑ j : Fin (m + 1),
          MvPolynomial.C (algebraMap (Polynomial ℝ) K b) * (MvPolynomial.C (a j) * qK n ^ (j : ℕ)) := by
          congr 1; apply Finset.sum_congr rfl; intro j _; ring
      _ = qK n ^ (N + 1) * (MvPolynomial.C (algebraMap (Polynomial ℝ) K b) *
          ∑ j : Fin (m + 1), MvPolynomial.C (a j) * qK n ^ (j : ℕ)) := by rw [← Finset.mul_sum]
      _ = MvPolynomial.C (algebraMap (Polynomial ℝ) K b) *
          (qK n ^ (N + 1) * ∑ j : Fin (m + 1), MvPolynomial.C (a j) * qK n ^ (j : ℕ)) := by ring
  rw [hLHS_eq, heq_R, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hpd_cb : MvPolynomial.pderiv i (MvPolynomial.C (algebraMap (Polynomial ℝ) (RatFunc ℝ) b) * hK i) =
      MvPolynomial.C (algebraMap (Polynomial ℝ) (RatFunc ℝ) b) * MvPolynomial.pderiv i (hK i) := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
  dsimp only [K, polyLocDNum]
  rw [hpd_cb, map_sub, map_natCast]
  ring

end PolyDiffEq

end MO244098

open scoped BigOperators
open MeasureTheory

namespace MO244098

section Analytic

/-- The positive polynomial weight Q(x) = 1 + ∑ (x_i)^2 on Fin n → ℝ. -/
def Q {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  1 + ∑ i : Fin n, (x i) ^ 2

lemma Q_ge_one {n : ℕ} (x : Fin n → ℝ) : 1 ≤ Q x := by
  unfold Q
  have h : 0 ≤ ∑ i : Fin n, (x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  linarith

lemma Q_pos {n : ℕ} (x : Fin n → ℝ) : 0 < Q x :=
  lt_of_lt_of_le zero_lt_one (Q_ge_one x)

lemma continuous_Q {n : ℕ} : Continuous (Q (n := n)) := by
  unfold Q
  exact continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)

lemma Q_eq_one_add_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Q (WithLp.ofLp x) = 1 + ‖x‖ ^ 2 := by
  unfold Q
  rw [EuclideanSpace.norm_sq_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs]

lemma Q_eq_eval {n : ℕ} (x : Fin n → ℝ) :
    Q x = MvPolynomial.eval x (1 + ∑ i : Fin n, MvPolynomial.X i ^ 2) := by
  simp [Q, map_add, map_one, map_sum, map_pow]

/-- Evaluation RingHom of MvPolynomial (Fin n) (Polynomial ℝ) at z : ℂ and x : Fin n → ℂ. -/
noncomputable def evalXZ {n : ℕ} (z : ℂ) (x : Fin n → ℂ) :
    MvPolynomial (Fin n) (Polynomial ℝ) →+* ℂ :=
  MvPolynomial.eval₂Hom ((Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (algebraMap ℝ ℂ))) x

lemma evalXZ_map_C {n : ℕ} (z : ℂ) (x : Fin n → ℝ) (r : MvPolynomial (Fin n) ℝ) :
    evalXZ z (fun i => (x i : ℂ)) (MvPolynomial.map Polynomial.C r) = (MvPolynomial.eval x r : ℂ) := by
  unfold evalXZ
  change MvPolynomial.eval₂ _ _ _ = _
  rw [MvPolynomial.eval₂_map]
  have hring : ((Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (algebraMap ℝ ℂ))).comp
      Polynomial.C = algebraMap ℝ ℂ := by
    ext t; simp
  rw [hring]
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]

lemma evalXZ_C {n : ℕ} (z : ℂ) (x : Fin n → ℂ) (g : Polynomial ℝ) :
    evalXZ z x (MvPolynomial.C g) = Polynomial.aeval z g := by
  unfold evalXZ
  change MvPolynomial.eval₂ _ x (MvPolynomial.C g) = _
  rw [MvPolynomial.eval₂_C, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rfl

lemma hasDerivAt_evalXZ_update {n : ℕ} (z : ℂ) (x : Fin n → ℝ) (i : Fin n)
    (f : MvPolynomial (Fin n) (Polynomial ℝ)) :
    HasDerivAt (fun t : ℝ => evalXZ z (fun j => (Function.update x i t j : ℂ)) f)
      (evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i f)) (x i) := by
  have hupd_self : (fun j => (Function.update x i (x i) j : ℂ)) = (fun j => (x j : ℂ)) := by
    ext j; simp
  induction f using MvPolynomial.induction_on with
  | C g =>
    rw [MvPolynomial.pderiv_C, map_zero]
    have hconst : (fun t : ℝ => evalXZ z (fun j => (Function.update x i t j : ℂ)) (MvPolynomial.C g)) =
        fun _ => Polynomial.aeval z g := by
      ext t; exact evalXZ_C z _ g
    rw [hconst]
    exact hasDerivAt_const (x i) (Polynomial.aeval z g)
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | mul_X f₁ k h₁ =>
    have hX : HasDerivAt (fun t : ℝ => evalXZ z (fun j => (Function.update x i t j : ℂ)) (MvPolynomial.X k))
        (evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.X k))) (x i) := by
      have hXfn : (fun t : ℝ => evalXZ z (fun j => (Function.update x i t j : ℂ)) (MvPolynomial.X k)) =
          fun t : ℝ => (Function.update x i t k : ℂ) := by
        ext t; unfold evalXZ; simp
      rw [hXfn]
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, MvPolynomial.pderiv_X_self, map_one]
        simpa using (hasDerivAt_id (x k)).ofReal_comp
      · simp only [Function.update_of_ne hki, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hki,
          map_zero]
        exact hasDerivAt_const (x i) (x k : ℂ)
    have hmul := h₁.mul hX
    simp only [map_mul, hupd_self] at hmul ⊢
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    have heq : evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i f₁) *
        evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.X k) +
        evalXZ z (fun j => (x j : ℂ)) f₁ *
        evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.X k)) =
        evalXZ z (fun j => (x j : ℂ)) f₁ *
        evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.X k)) +
        evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.X k) *
        evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i f₁) := by ring
    exact heq ▸ hmul

lemma continuous_evalXZ {n : ℕ} (z : ℂ) (f : MvPolynomial (Fin n) (Polynomial ℝ)) :
    Continuous (fun x : Fin n → ℝ => evalXZ z (fun j => (x j : ℂ)) f) := by
  induction f using MvPolynomial.induction_on with
  | C g =>
    have : (fun x : Fin n → ℝ => evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.C g)) =
        fun _ => Polynomial.aeval z g := by ext x; exact evalXZ_C z _ g
    rw [this]; exact continuous_const
  | add f₁ f₂ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | mul_X f₁ k h₁ =>
    simp only [map_mul]
    refine h₁.mul ?_
    have hXfn : (fun x : Fin n → ℝ => evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.X k)) =
        fun x : Fin n → ℝ => (x k : ℂ) := by
      ext x; unfold evalXZ; simp
    rw [hXfn]
    exact Complex.continuous_ofReal.comp (continuous_apply k)

/-- Polynomial growth bound: ‖evalXZ z x f‖ ≤ C * Q(x)^f.totalDegree. -/
lemma norm_evalXZ_le {n : ℕ} (z : ℂ) (f : MvPolynomial (Fin n) (Polynomial ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ,
      ‖evalXZ z (fun j => (x j : ℂ)) f‖ ≤ C * Q x ^ f.totalDegree := by
  let C : ℝ := ∑ d ∈ f.support, ‖Polynomial.aeval z (f.coeff d)‖
  refine ⟨C, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun x => ?_⟩
  have hQ1 : 1 ≤ Q x := Q_ge_one x
  have hxi : ∀ i : Fin n, |x i| ≤ Q x := by
    intro i
    have hsq : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have h1 : |x i| ≤ 1 + (x i) ^ 2 := by
      have : 0 ≤ (|x i| - 1) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (x i)]
    unfold Q
    linarith
  have hf : f = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) := f.as_sum
  conv_lhs => rw [hf]
  rw [map_sum]
  calc ‖∑ d ∈ f.support, evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.monomial d (f.coeff d))‖
      ≤ ∑ d ∈ f.support, ‖evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.monomial d (f.coeff d))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ f.support, ‖Polynomial.aeval z (f.coeff d)‖ * Q x ^ f.totalDegree := by
        apply Finset.sum_le_sum
        intro d hd
        have hmon : evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.monomial d (f.coeff d)) =
            Polynomial.aeval z (f.coeff d) * d.prod (fun j e => (x j : ℂ) ^ e) := by
          unfold evalXZ
          change MvPolynomial.eval₂ _ _ _ = _
          rw [MvPolynomial.eval₂_monomial, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          rfl
        rw [hmon, norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [Finsupp.prod, norm_prod]
        have hprod : ∏ j ∈ d.support, ‖(x j : ℂ) ^ d j‖ ≤ ∏ j ∈ d.support, Q x ^ d j := by
          apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          intro j _
          rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hxi j) _
        calc ∏ j ∈ d.support, ‖(x j : ℂ) ^ d j‖
            ≤ ∏ j ∈ d.support, Q x ^ d j := hprod
          _ = Q x ^ (∑ j ∈ d.support, d j) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ Q x ^ f.totalDegree := by
              apply pow_le_pow_right₀ hQ1
              exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hd
    _ = C * Q x ^ f.totalDegree := by rw [Finset.sum_mul]

lemma integrable_evalXZ {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {z₀ : ℝ}
    (hQ : Integrable (fun x : Fin n → ℝ => Q x ^ z₀ * Real.exp (MvPolynomial.eval x p)))
    {z w : ℂ} (f : MvPolynomial (Fin n) (Polynomial ℝ)) (hw : (f.totalDegree : ℝ) + w.re ≤ z₀) :
    Integrable (fun x : Fin n → ℝ => evalXZ z (fun j => (x j : ℂ)) f * (Q x : ℂ) ^ w *
      Complex.exp (MvPolynomial.eval x p : ℂ)) := by
  rcases norm_evalXZ_le z f with ⟨C, hC, hle⟩
  refine (hQ.const_mul C).mono' (((continuous_evalXZ z f).mul
    (Continuous.cpow (Complex.continuous_ofReal.comp continuous_Q) continuous_const
      (fun x => Or.inl (by simp [Q_pos x])))).mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval p)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (Q_pos x), Complex.norm_exp_ofReal]
  calc _ ≤ (C * Q x ^ f.totalDegree) * Q x ^ w.re * Real.exp (MvPolynomial.eval x p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle x)
          (Real.rpow_nonneg (Q_pos x).le _)) (Real.exp_nonneg _)
    _ = C * (Q x ^ ((f.totalDegree : ℝ) + w.re) * Real.exp (MvPolynomial.eval x p)) := by
        rw [← Real.rpow_natCast (Q x), mul_assoc C, ← Real.rpow_add (Q_pos x), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (Q_ge_one x) hw) (Real.exp_nonneg _)) hC

/-- Elementary log bound: for t ≥ 1, k : ℕ, η > 0, (log t)^k ≤ ((k+1)/η)^k * t^η. -/
lemma log_pow_le_rpow {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) (k : ℕ) :
    (Real.log t) ^ k ≤ (((k + 1 : ℝ) / η) ^ k) * t ^ η := by
  have := hη.ne'
  calc (Real.log t) ^ k ≤ (t ^ (η / (k + 1)) / (η / (k + 1))) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg ht) (Real.log_le_rpow_div (by linarith) (by positivity)) k
    _ = ((k + 1 : ℝ) / η) ^ k * t ^ (η / (k + 1) * k) := by
        rw [Real.rpow_mul (by linarith), Real.rpow_natCast, ← mul_pow]; field_simp
    _ ≤ _ := by
        gcongr
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

/-- Equivalence of integrability of |x|^s exp(p(x)) on EuclideanSpace and Q(x)^(s/2) exp(p(x)) on Fin n → ℝ. -/
lemma integrable_Q_of_integrable_f {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : ∀ x : Fin n → ℝ, MvPolynomial.eval x p ≤ 0)
    {s : ℝ} (hs : 0 ≤ s)
    (hint : Integrable (OMA.S_mo_244098.f p s)) :
    Integrable (fun x : Fin n → ℝ => Q x ^ (s / 2) * Real.exp (MvPolynomial.eval x p)) := by
  have hf_pi : Integrable (fun x : Fin n → ℝ => OMA.S_mo_244098.f p s (WithLp.toLp 2 x)) := by
    have hmp := PiLp.volume_preserving_toLp (Fin n)
    exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding).mpr hint
  have hcont : Continuous (fun x : Fin n → ℝ => Q x ^ (s / 2) * Real.exp (MvPolynomial.eval x p)) :=
    (continuous_Q.rpow_const (fun x => Or.inl (ne_of_gt (Q_pos x)))).mul
      (Real.continuous_exp.comp (MvPolynomial.continuous_eval p))
  let B : Set (Fin n → ℝ) := Metric.closedBall 0 1
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := ProperSpace.isCompact_closedBall (0 : Fin n → ℝ) 1 |>.measure_lt_top
  have hind_int : Integrable (Set.indicator B (fun _ : Fin n → ℝ => (1 : ℝ))) :=
    (integrableOn_const (hs := hB_fin.ne)).integrable_indicator hB_meas
  have hdom : Integrable (fun x : Fin n → ℝ =>
      (2 : ℝ) ^ (s / 2) * (Set.indicator B (fun _ => (1 : ℝ)) x +
        OMA.S_mo_244098.f p s (WithLp.toLp 2 x))) :=
    (hind_int.add hf_pi).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ Q x ^ (s / 2) * Real.exp (MvPolynomial.eval x p) :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt (Q_pos x)) _) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have hQeq : Q x = 1 + ‖WithLp.toLp 2 x‖ ^ 2 := by
    simpa using Q_eq_one_add_norm_sq (WithLp.toLp 2 x)
  have h2nn : 0 ≤ (2 : ℝ) ^ (s / 2) := Real.rpow_nonneg (by norm_num) _
  by_cases hnorm : ‖WithLp.toLp 2 x‖ ≤ 1
  · have hxB : x ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      calc ‖x i‖ = ‖(WithLp.toLp 2 x).ofLp i‖ := rfl
        _ ≤ ‖WithLp.toLp 2 x‖ := PiLp.norm_apply_le (WithLp.toLp 2 x) i
        _ ≤ 1 := hnorm
    have hQle : Q x ≤ 2 := by
      rw [hQeq]
      have : ‖WithLp.toLp 2 x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (WithLp.toLp 2 x)]
      linarith
    have hexp : Real.exp (MvPolynomial.eval x p) ≤ 1 := Real.exp_le_one_iff.mpr (hp x)
    have hf_nn : 0 ≤ OMA.S_mo_244098.f p s (WithLp.toLp 2 x) := by
      unfold OMA.S_mo_244098.f
      exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)
    have h1 : Q x ^ (s / 2) * Real.exp (MvPolynomial.eval x p) ≤ 2 ^ (s / 2) * 1 :=
      mul_le_mul (Real.rpow_le_rpow (le_of_lt (Q_pos x)) hQle (by linarith)) hexp
        (Real.exp_nonneg _) h2nn
    have h2 : Set.indicator B (fun _ => (1 : ℝ)) x = 1 := Set.indicator_of_mem hxB _
    rw [h2]
    nlinarith
  · push Not at hnorm
    have hQle : Q x ≤ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [hQeq]
      have : 1 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by nlinarith
      linarith
    have hrpow : Q x ^ (s / 2) ≤ 2 ^ (s / 2) * ‖WithLp.toLp 2 x‖ ^ s := by
      calc Q x ^ (s / 2)
          ≤ (2 * ‖WithLp.toLp 2 x‖ ^ 2) ^ (s / 2) :=
            Real.rpow_le_rpow (le_of_lt (Q_pos x)) hQle (by linarith)
        _ = 2 ^ (s / 2) * (‖WithLp.toLp 2 x‖ ^ 2) ^ (s / 2) :=
            Real.mul_rpow (by norm_num) (sq_nonneg _)
        _ = 2 ^ (s / 2) * ‖WithLp.toLp 2 x‖ ^ s := by
            congr 1
            rw [← Real.rpow_natCast ‖WithLp.toLp 2 x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
            congr 1; push_cast; ring
    have hind_nn : 0 ≤ Set.indicator B (fun _ => (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have h1 : Q x ^ (s / 2) * Real.exp (MvPolynomial.eval x p) ≤
        2 ^ (s / 2) * OMA.S_mo_244098.f p s (WithLp.toLp 2 x) := by
      unfold OMA.S_mo_244098.f
      calc Q x ^ (s / 2) * Real.exp (MvPolynomial.eval x p)
          ≤ (2 ^ (s / 2) * ‖WithLp.toLp 2 x‖ ^ s) * Real.exp (MvPolynomial.eval x p) :=
            mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
        _ = 2 ^ (s / 2) * (‖WithLp.toLp 2 x‖ ^ s * Real.exp (MvPolynomial.eval x p)) := by ring
    nlinarith

lemma integrable_f_of_integrable_Q {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {s : ℝ} (hs : 0 ≤ s)
    (hint : Integrable (fun x : Fin n → ℝ => Q x ^ (s / 2) * Real.exp (MvPolynomial.eval x p))) :
    Integrable (OMA.S_mo_244098.f p s) := by
  have hQ_euc : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      Q (WithLp.ofLp x) ^ (s / 2) * Real.exp (MvPolynomial.eval (WithLp.ofLp x) p)) := by
    have hmp := PiLp.volume_preserving_ofLp (Fin n)
    exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding).mpr hint
  have hcont : Continuous (OMA.S_mo_244098.f p s) := by
    unfold OMA.S_mo_244098.f
    refine (continuous_norm.rpow_const (fun x => Or.inr hs)).mul ?_
    exact Real.continuous_exp.comp ((MvPolynomial.continuous_eval p).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)))
  refine hQ_euc.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ OMA.S_mo_244098.f p s x := by
    unfold OMA.S_mo_244098.f
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  unfold OMA.S_mo_244098.f
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  have hle : ‖x‖ ^ 2 ≤ Q (WithLp.ofLp x) := by rw [Q_eq_one_add_norm_sq]; linarith
  calc ‖x‖ ^ s = (‖x‖ ^ 2) ^ (s / 2) := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
    _ ≤ Q (WithLp.ofLp x) ^ (s / 2) := Real.rpow_le_rpow (sq_nonneg _) hle (by linarith)

/-- The k-th derivative integral I_k(z) = ∫ (log Q(x))^k * Q(x)^z * exp(p(x)) dx. -/
noncomputable def Ik {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, ((Real.log (Q x) : ℂ) ^ k) * ((Q x : ℂ) ^ z) *
    Complex.exp (MvPolynomial.eval x p : ℂ)

lemma continuous_Ik_integrand {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (k : ℕ) (z : ℂ) :
    Continuous (fun x : Fin n → ℝ =>
      ((Real.log (Q x) : ℂ) ^ k) * ((Q x : ℂ) ^ z) * Complex.exp (MvPolynomial.eval x p : ℂ)) := by
  have hlog : Continuous (fun x : Fin n → ℝ => Real.log (Q x)) :=
    continuous_Q.log (fun x => ne_of_gt (Q_pos x))
  refine (((Complex.continuous_ofReal.comp hlog).pow k).mul ?_).mul
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval p)))
  exact Continuous.cpow (Complex.continuous_ofReal.comp continuous_Q) continuous_const
    (fun x => Or.inl (by simp [Q_pos x]))

lemma integrable_Ik_integrand {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {z₀ : ℝ}
    (hQ : Integrable (fun x : Fin n → ℝ => Q x ^ z₀ * Real.exp (MvPolynomial.eval x p)))
    (k : ℕ) {z : ℂ} (hz : z.re < z₀) :
    Integrable (fun x : Fin n → ℝ =>
      ((Real.log (Q x) : ℂ) ^ k) * ((Q x : ℂ) ^ z) * Complex.exp (MvPolynomial.eval x p : ℂ)) := by
  set η : ℝ := z₀ - z.re
  have hη : 0 < η := sub_pos.mpr hz
  set C : ℝ := ((k + 1 : ℝ) / η) ^ k
  refine (hQ.const_mul C).mono' (continuous_Ik_integrand p k z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (Q_ge_one x)),
    Complex.norm_cpow_eq_rpow_re_of_pos (Q_pos x), Complex.norm_exp_ofReal]
  have hlog := log_pow_le_rpow (Q_ge_one x) hη k
  calc (Real.log (Q x)) ^ k * Q x ^ z.re * Real.exp (MvPolynomial.eval x p)
      ≤ (C * Q x ^ η) * Q x ^ z.re * Real.exp (MvPolynomial.eval x p) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg (le_of_lt (Q_pos x)) _)
    _ = C * (Q x ^ z₀ * Real.exp (MvPolynomial.eval x p)) := by
        rw [mul_assoc C, ← Real.rpow_add (Q_pos x)]
        have : η + z.re = z₀ := by simp [η]
        rw [this, mul_assoc]

lemma hasDerivAt_Ik {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {z₀ : ℝ}
    (hQ : Integrable (fun x : Fin n → ℝ => Q x ^ z₀ * Real.exp (MvPolynomial.eval x p)))
    (k : ℕ) {z : ℂ} (hz : z.re < z₀) :
    HasDerivAt (Ik p k) (Ik p (k + 1) z) z := by
  set η : ℝ := (z₀ - z.re) / 3 with hη_def
  have hη : 0 < η := by linarith
  set C : ℝ := ((k + 2 : ℝ) / η) ^ (k + 1) with hC_def
  have hball : Metric.ball z η ∈ nhds z := Metric.ball_mem_nhds z hη
  have hF_meas : ∀ᶠ w in nhds z, AEStronglyMeasurable (fun x : Fin n → ℝ =>
      ((Real.log (Q x) : ℂ) ^ k) * ((Q x : ℂ) ^ w) * Complex.exp (MvPolynomial.eval x p : ℂ)) volume :=
    Filter.Eventually.of_forall fun w => (continuous_Ik_integrand p k w).aestronglyMeasurable
  have hF_int := integrable_Ik_integrand hQ k hz
  have hF'_meas := (integrable_Ik_integrand hQ (k + 1) hz).aestronglyMeasurable
  have hbound : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ w ∈ Metric.ball z η,
      ‖((Real.log (Q x) : ℂ) ^ (k + 1)) * ((Q x : ℂ) ^ w) *
        Complex.exp (MvPolynomial.eval x p : ℂ)‖ ≤
      C * (Q x ^ z₀ * Real.exp (MvPolynomial.eval x p)) := by
    apply Filter.Eventually.of_forall
    intro x w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have hw_re : w.re ≤ z.re + η := by
      have h1 : w.re - z.re ≤ |w.re - z.re| := le_abs_self _
      have h2 : |w.re - z.re| ≤ ‖w - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      linarith
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (Q_ge_one x)),
      Complex.norm_cpow_eq_rpow_re_of_pos (Q_pos x), Complex.norm_exp_ofReal]
    have hlog := log_pow_le_rpow (Q_ge_one x) hη (k + 1)
    have hlog' : (Real.log (Q x)) ^ (k + 1) ≤ C * Q x ^ η := by
      have hnum : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [hnum] at hlog
      exact hlog
    have hpow : Q x ^ η * Q x ^ w.re ≤ Q x ^ z₀ := by
      rw [← Real.rpow_add (Q_pos x)]
      exact Real.rpow_le_rpow_of_exponent_le (Q_ge_one x) (by linarith)
    calc (Real.log (Q x)) ^ (k + 1) * Q x ^ w.re * Real.exp (MvPolynomial.eval x p)
        ≤ (C * Q x ^ η) * Q x ^ w.re * Real.exp (MvPolynomial.eval x p) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right hlog' (Real.rpow_nonneg (le_of_lt (Q_pos x)) _)
      _ = C * ((Q x ^ η * Q x ^ w.re) * Real.exp (MvPolynomial.eval x p)) := by ring
      _ ≤ C * (Q x ^ z₀ * Real.exp (MvPolynomial.eval x p)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
  have hderiv : ∀ᵐ x : Fin n → ℝ ∂volume, ∀ w ∈ Metric.ball z η,
      HasDerivAt (fun u : ℂ => ((Real.log (Q x) : ℂ) ^ k) * ((Q x : ℂ) ^ u) *
        Complex.exp (MvPolynomial.eval x p : ℂ))
        (((Real.log (Q x) : ℂ) ^ (k + 1)) * ((Q x : ℂ) ^ w) *
        Complex.exp (MvPolynomial.eval x p : ℂ)) w := by
    apply Filter.Eventually.of_forall
    intro x w _
    have hcpow : HasDerivAt (fun u : ℂ => (Q x : ℂ) ^ u) ((Q x : ℂ) ^ w * Complex.log (Q x : ℂ)) w := by
      have hne : (Q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Q_pos x))
      simpa using (hasDerivAt_id w).const_cpow (Or.inl hne)
    have hlog_eq : Complex.log (Q x : ℂ) = (Real.log (Q x) : ℂ) :=
      (Complex.ofReal_log (le_of_lt (Q_pos x))).symm
    rw [hlog_eq] at hcpow
    have h1 := (hcpow.const_mul ((Real.log (Q x) : ℂ) ^ k)).mul_const
      (Complex.exp (MvPolynomial.eval x p : ℂ))
    have heq : (Real.log (Q x) : ℂ) ^ k * ((Q x : ℂ) ^ w * (Real.log (Q x) : ℂ)) *
        Complex.exp (MvPolynomial.eval x p : ℂ) =
        (Real.log (Q x) : ℂ) ^ (k + 1) * (Q x : ℂ) ^ w *
        Complex.exp (MvPolynomial.eval x p : ℂ) := by
      rw [pow_succ]; ring
    exact heq ▸ h1
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    hbound (hQ.const_mul C) hderiv).2

lemma iteratedDeriv_Ik {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {z₀ : ℝ}
    (hQ : Integrable (fun x : Fin n → ℝ => Q x ^ z₀ * Real.exp (MvPolynomial.eval x p))) :
    ∀ (k : ℕ) {z : ℂ}, z.re < z₀ → iteratedDeriv k (Ik p 0) z = Ik p k z := by
  intro k
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {w : ℂ | w.re < z₀} := isOpen_lt Complex.continuous_re continuous_const
    have hEq : iteratedDeriv k (Ik p 0) =ᶠ[nhds z] Ik p k := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact ih hw
    rw [hEq.deriv_eq]
    exact (hasDerivAt_Ik hQ k hz).deriv

/-- n-dimensional Fubini integration by parts along coordinate i. -/
lemma integral_pderiv_eq_zero {n : ℕ} (i : Fin (n + 1))
    {G G' : (Fin (n + 1) → ℝ) → ℂ}
    (hderiv : ∀ x : Fin (n + 1) → ℝ, HasDerivAt (fun t : ℝ => G (Function.update x i t)) (G' x) (x i))
    (hG : Integrable G) (hG' : Integrable G') :
    ∫ x : Fin (n + 1) → ℝ, G' x = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have hG_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => G (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG
  have hG'_prod : Integrable (fun p : ℝ × (Fin n → ℝ) => G' (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG'
  rw [← hmp_symm.integral_comp e.symm.measurableEmbedding G', Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ hG'_prod]
  have haeG : ∀ᵐ y : Fin n → ℝ ∂volume, Integrable (fun t : ℝ => G (e.symm (t, y))) :=
    hG_prod.swap.prod_right_ae
  have haeG' : ∀ᵐ y : Fin n → ℝ ∂volume, Integrable (fun t : ℝ => G' (e.symm (t, y))) :=
    hG'_prod.swap.prod_right_ae
  have hzero_ae : ∀ᵐ y : Fin n → ℝ ∂volume, ∫ t : ℝ, G' (e.symm (t, y)) = 0 := by
    filter_upwards [haeG, haeG'] with y hyG hyG'
    refine integral_eq_zero_of_hasDerivAt_of_integrable ?_ hyG' hyG
    intro t
    have hx := hderiv (e.symm (t, y))
    have hxi : e.symm (t, y) i = t := by simp [e]
    have hupd : (fun u : ℝ => G (Function.update (e.symm (t, y)) i u)) =
        (fun u : ℝ => G (e.symm (u, y))) := by
      ext u
      congr 1
      ext j
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.insertNth_apply_succAbove]
    rw [hxi, hupd] at hx
    exact hx
  rw [MeasureTheory.integral_congr_ae hzero_ae, MeasureTheory.integral_zero]

/-- Derivative of H(x, z) * Q(x)^(z - N) * exp(p(x)) with respect to x_i. -/
lemma hasDerivAt_weighted_H {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (N : ℕ) (z : ℂ) (i : Fin n) (H : MvPolynomial (Fin n) (Polynomial ℝ))
    (x : Fin n → ℝ) :
    let q : MvPolynomial (Fin n) ℝ := 1 + ∑ j : Fin n, MvPolynomial.X j ^ 2
    let rhs_poly : MvPolynomial (Fin n) (Polynomial ℝ) :=
      (MvPolynomial.map Polynomial.C q) * MvPolynomial.pderiv i H +
      MvPolynomial.C (Polynomial.X - Polynomial.C (N : ℝ)) * H *
        MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C q) +
      (MvPolynomial.map Polynomial.C q) * H *
        MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C p)
    HasDerivAt
      (fun t : ℝ =>
        evalXZ z (fun j => (Function.update x i t j : ℂ)) H *
        ((Q (Function.update x i t) : ℂ) ^ (z - (N : ℂ))) *
        Complex.exp (MvPolynomial.eval (Function.update x i t) p : ℂ))
      (evalXZ z (fun j => (x j : ℂ)) rhs_poly *
        ((Q x : ℂ) ^ (z - (N : ℂ) - 1)) *
        Complex.exp (MvPolynomial.eval x p : ℂ))
      (x i) := by
  intro q rhs_poly
  have hH := hasDerivAt_evalXZ_update z x i H
  have hq_d : HasDerivAt (fun t : ℝ => (Q (Function.update x i t) : ℂ))
      (evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C q))) (x i) := by
    have h1 := hasDerivAt_evalXZ_update z x i (MvPolynomial.map Polynomial.C q)
    have hfn : (fun t : ℝ => evalXZ z (fun j => (Function.update x i t j : ℂ))
        (MvPolynomial.map Polynomial.C q)) = fun t : ℝ => (Q (Function.update x i t) : ℂ) := by
      ext t; rw [evalXZ_map_C, Q_eq_eval]
    exact hfn ▸ h1
  have hp_d : HasDerivAt (fun t : ℝ => (MvPolynomial.eval (Function.update x i t) p : ℂ))
      (evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C p))) (x i) := by
    have h1 := hasDerivAt_evalXZ_update z x i (MvPolynomial.map Polynomial.C p)
    have hfn : (fun t : ℝ => evalXZ z (fun j => (Function.update x i t j : ℂ))
        (MvPolynomial.map Polynomial.C p)) =
        fun t : ℝ => (MvPolynomial.eval (Function.update x i t) p : ℂ) := by
      ext t; rw [evalXZ_map_C]
    exact hfn ▸ h1
  have hQ_self : Function.update x i (x i) = x := Function.update_eq_self i x
  have hQ_slit : (Q (Function.update x i (x i)) : ℂ) ∈ Complex.slitPlane := by
    rw [hQ_self]; exact Or.inl (by simp [Q_pos x])
  have hQ_cpow : HasDerivAt (fun t : ℝ => (Q (Function.update x i t) : ℂ) ^ (z - (N : ℂ)))
      (evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C q)) *
        ((z - (N : ℂ)) * (Q x : ℂ) ^ (z - (N : ℂ) - 1))) (x i) := by
    have hc : HasDerivAt (fun w : ℂ => w ^ (z - (N : ℂ)))
        ((z - (N : ℂ)) * (Q (Function.update x i (x i)) : ℂ) ^ (z - (N : ℂ) - 1) * 1)
        (Q (Function.update x i (x i)) : ℂ) :=
      (hasDerivAt_id _).cpow_const hQ_slit
    have hcomp := HasDerivAt.scomp (x i) hc hq_d
    simpa [Function.comp_def, hQ_self, smul_eq_mul] using hcomp
  have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (MvPolynomial.eval (Function.update x i t) p : ℂ))
      (evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C p)) *
        Complex.exp (MvPolynomial.eval x p : ℂ)) (x i) := by
    have hcomp := HasDerivAt.scomp (x i) (Complex.hasDerivAt_exp _) hp_d
    simpa [Function.comp_def, hQ_self, smul_eq_mul] using hcomp
  have hprod := (hH.mul hQ_cpow).mul hexp_d
  change HasDerivAt
    (fun t : ℝ => evalXZ z (fun j => (Function.update x i t j : ℂ)) H *
      ((Q (Function.update x i t) : ℂ) ^ (z - (N : ℂ))) *
      Complex.exp (MvPolynomial.eval (Function.update x i t) p : ℂ)) _ (x i) at hprod
  simp only [Pi.mul_apply, hQ_self] at hprod
  have hQ_pow_split : (Q x : ℂ) ^ (z - (N : ℂ)) = (Q x : ℂ) * (Q x : ℂ) ^ (z - (N : ℂ) - 1) := by
    have hne : (Q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Q_pos x))
    have hexp : z - (N : ℂ) = 1 + (z - (N : ℂ) - 1) := by ring
    conv_lhs => rw [hexp, Complex.cpow_add _ _ hne, Complex.cpow_one]
  have hq_ev : evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.map Polynomial.C q) = (Q x : ℂ) := by
    rw [evalXZ_map_C, Q_eq_eval]
  have hXN_ev : evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.C (Polynomial.X - Polynomial.C (N : ℝ))) =
      z - (N : ℂ) := by
    rw [evalXZ_C]; simp
  have heq :
      ((evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i H) * (Q x : ℂ) ^ (z - (N : ℂ)) +
          evalXZ z (fun j => (x j : ℂ)) H *
            (evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C q)) *
              ((z - (N : ℂ)) * (Q x : ℂ) ^ (z - (N : ℂ) - 1)))) *
        Complex.exp (MvPolynomial.eval x p : ℂ) +
        evalXZ z (fun j => (x j : ℂ)) H * (Q x : ℂ) ^ (z - (N : ℂ)) *
          (evalXZ z (fun j => (x j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C p)) *
            Complex.exp (MvPolynomial.eval x p : ℂ))) =
      evalXZ z (fun j => (x j : ℂ)) rhs_poly *
        (Q x : ℂ) ^ (z - (N : ℂ) - 1) * Complex.exp (MvPolynomial.eval x p : ℂ) := by
    simp only [rhs_poly, map_add, map_mul, hq_ev, hXN_ev]
    rw [hQ_pow_split]
    ring
  exact heq ▸ hprod

/-- Core analytic theorem: given the polynomial difference equation from Part 1,
integrability at s₀ ≥ 0 implies integrability at s₀ + ε for some ε > 0. -/
theorem openness_of_poly_diff_eq {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ x : Fin n → ℝ, MvPolynomial.eval x p ≤ 0)
    (s₀ : ℝ) (hs₀ : 0 ≤ s₀)
    (hint : Integrable (OMA.S_mo_244098.f p s₀))
    (hdiff : let q : MvPolynomial (Fin n) ℝ := 1 + ∑ i : Fin n, MvPolynomial.X i ^ 2
      ∃ (m N : ℕ) (c : Fin (m + 1) → Polynomial ℝ) (H : Fin n → MvPolynomial (Fin n) (Polynomial ℝ)),
        c (Fin.last m) ≠ 0 ∧
        (MvPolynomial.map Polynomial.C q) ^ (N + 1) *
            (∑ j : Fin (m + 1), MvPolynomial.C (c j) * (MvPolynomial.map Polynomial.C q) ^ (j : ℕ)) =
          ∑ i : Fin n,
            ((MvPolynomial.map Polynomial.C q) * MvPolynomial.pderiv i (H i) +
             MvPolynomial.C (Polynomial.X - Polynomial.C (N : ℝ)) * (H i) *
               MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C q) +
             (MvPolynomial.map Polynomial.C q) * (H i) *
               MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C p))) :
    ∃ ε : ℝ, 0 < ε ∧ Integrable (OMA.S_mo_244098.f p (s₀ + ε)) := by
  cases n with
  | zero =>
    exact ⟨1, zero_lt_one, Integrable.of_finite⟩
  | succ n' =>
    set z₀ : ℝ := s₀ / 2
    have hQ : Integrable (fun x : Fin (n' + 1) → ℝ => Q x ^ z₀ * Real.exp (MvPolynomial.eval x p)) :=
      integrable_Q_of_integrable_f hp hs₀ hint
    rcases hdiff with ⟨m, N, c, H, hcm_ne, hpoly_eq⟩
    let q : MvPolynomial (Fin (n' + 1)) ℝ := 1 + ∑ i : Fin (n' + 1), MvPolynomial.X i ^ 2
    let rhs_i : Fin (n' + 1) → MvPolynomial (Fin (n' + 1)) (Polynomial ℝ) := fun i =>
      (MvPolynomial.map Polynomial.C q) * MvPolynomial.pderiv i (H i) +
      MvPolynomial.C (Polynomial.X - Polynomial.C (N : ℝ)) * (H i) *
        MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C q) +
      (MvPolynomial.map Polynomial.C q) * (H i) *
        MvPolynomial.pderiv i (MvPolynomial.map Polynomial.C p)
    let D : ℕ := Finset.univ.sup (fun i : Fin (n' + 1) => max (H i).totalDegree (rhs_i i).totalDegree)
    set M₀ : ℝ := ((max m (N + D + 2) : ℕ) : ℝ) with hM0_def
    have hm_le_M0 : (m : ℝ) ≤ M₀ := by rw [hM0_def]; exact_mod_cast le_max_left m (N + D + 2)
    have hND_le_M0 : ((N + D + 2 : ℕ) : ℝ) ≤ M₀ := by rw [hM0_def]; exact_mod_cast le_max_right m (N + D + 2)
    -- Step 1: Difference equation holds for all z with z.re < z₀ - M₀
    have hrec_far : ∀ z : ℂ, z.re < z₀ - M₀ →
        ∑ j : Fin (m + 1), Polynomial.aeval z (c j) * Ik p 0 (z + (j : ℕ)) = 0 := by
      intro z hz
      have hterm_int : ∀ j : Fin (m + 1), Integrable (fun x : Fin (n' + 1) → ℝ =>
          Polynomial.aeval z (c j) * (((Q x : ℂ) ^ (z + (j : ℕ))) *
            Complex.exp (MvPolynomial.eval x p : ℂ))) := by
        intro j
        have hj : (z + (j : ℕ)).re < z₀ := by
          simp only [Complex.add_re, Complex.natCast_re]
          have hjm : ((j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
          linarith
        have h1 := integrable_Ik_integrand hQ 0 hj
        simp only [pow_zero, one_mul] at h1
        exact h1.const_mul _
      have hLHS_eq : ∑ j : Fin (m + 1), Polynomial.aeval z (c j) * Ik p 0 (z + (j : ℕ)) =
          ∫ x : Fin (n' + 1) → ℝ,
            (∑ j : Fin (m + 1), Polynomial.aeval z (c j) *
              ((Q x : ℂ) ^ (z + (j : ℕ)) * Complex.exp (MvPolynomial.eval x p : ℂ))) := by
        rw [MeasureTheory.integral_finsetSum _ (fun j _ => hterm_int j)]
        apply Finset.sum_congr rfl
        intro j _
        unfold Ik
        simp only [pow_zero, one_mul, MeasureTheory.integral_const_mul]
      rw [hLHS_eq]
      let G : Fin (n' + 1) → (Fin (n' + 1) → ℝ) → ℂ := fun i x =>
        evalXZ z (fun j => (x j : ℂ)) (H i) *
        ((Q x : ℂ) ^ (z - (N : ℂ))) * Complex.exp (MvPolynomial.eval x p : ℂ)
      let G' : Fin (n' + 1) → (Fin (n' + 1) → ℝ) → ℂ := fun i x =>
        evalXZ z (fun j => (x j : ℂ)) (rhs_i i) *
        ((Q x : ℂ) ^ (z - (N : ℂ) - 1)) * Complex.exp (MvPolynomial.eval x p : ℂ)
      have hpt : ∀ x : Fin (n' + 1) → ℝ,
          (∑ j : Fin (m + 1), Polynomial.aeval z (c j) *
            ((Q x : ℂ) ^ (z + (j : ℕ)) * Complex.exp (MvPolynomial.eval x p : ℂ))) =
          ∑ i : Fin (n' + 1), G' i x := by
        intro x
        have hev := congr_arg (evalXZ z (fun k => (x k : ℂ))) hpoly_eq
        have hq_ev : evalXZ z (fun k => (x k : ℂ)) (MvPolynomial.map Polynomial.C q) = (Q x : ℂ) := by
          rw [evalXZ_map_C, Q_eq_eval]
        simp only [map_mul, map_pow, map_sum, evalXZ_C] at hev
        change (evalXZ z (fun k => (x k : ℂ)) (MvPolynomial.map Polynomial.C q)) ^ (N + 1) *
            (∑ j : Fin (m + 1), Polynomial.aeval z (c j) *
              (evalXZ z (fun k => (x k : ℂ)) (MvPolynomial.map Polynomial.C q)) ^ (j : ℕ)) =
          ∑ i : Fin (n' + 1), evalXZ z (fun k => (x k : ℂ)) (rhs_i i) at hev
        rw [hq_ev] at hev
        have hmul := congr_arg (fun t : ℂ =>
          t * ((Q x : ℂ) ^ (z - (N : ℂ) - 1)) * Complex.exp (MvPolynomial.eval x p : ℂ)) hev
        have hQne : (Q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Q_pos x))
        have hpow_cancel : ∀ j : Fin (m + 1),
            ((Q x : ℂ) ^ (N + 1) * (Q x : ℂ) ^ (j : ℕ)) * (Q x : ℂ) ^ (z - (N : ℂ) - 1) =
              (Q x : ℂ) ^ (z + (j : ℕ)) := by
          intro j
          rw [← pow_add, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hQne]
          congr 1; push_cast; ring
        have hL : ((Q x : ℂ) ^ (N + 1) * ∑ j : Fin (m + 1), Polynomial.aeval z (c j) * (Q x : ℂ) ^ (j : ℕ)) *
            (Q x : ℂ) ^ (z - (N : ℂ) - 1) * Complex.exp (MvPolynomial.eval x p : ℂ) =
            ∑ j : Fin (m + 1), Polynomial.aeval z (c j) *
              ((Q x : ℂ) ^ (z + (j : ℕ)) * Complex.exp (MvPolynomial.eval x p : ℂ)) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          rw [← hpow_cancel j]; ring
        have hR : (∑ i : Fin (n' + 1), evalXZ z (fun k => (x k : ℂ)) (rhs_i i)) *
            (Q x : ℂ) ^ (z - (N : ℂ) - 1) * Complex.exp (MvPolynomial.eval x p : ℂ) =
            ∑ i : Fin (n' + 1), G' i x := by
          rw [Finset.sum_mul, Finset.sum_mul]
        rw [← hL, ← hR]; exact hmul
      simp_rw [hpt]
      have hG_int : ∀ i, Integrable (G i) ∧ Integrable (G' i) := fun i => by
        have h1 : ((H i).totalDegree : ℝ) ≤ D ∧ ((rhs_i i).totalDegree : ℝ) ≤ D := by
          exact_mod_cast max_le_iff.mp
            (Finset.le_sup (f := fun k => max (H k).totalDegree (rhs_i k).totalDegree) (Finset.mem_univ i))
        have h2 : (N : ℝ) + D + 2 ≤ M₀ := by exact_mod_cast hND_le_M0
        constructor <;> apply integrable_evalXZ hQ <;>
          simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re] <;> linarith [h1.1, h1.2]
      rw [MeasureTheory.integral_finsetSum _ (fun i _ => (hG_int i).2)]
      apply Finset.sum_eq_zero
      intro i _
      exact integral_pderiv_eq_zero i (fun x => hasDerivAt_weighted_H p N z i (H i) x)
        (hG_int i).1 (hG_int i).2
    -- Step 2: Identity theorem extends the difference equation to all {z | z.re < z₀ - m}
    have hrec_all : ∀ z : ℂ, z.re < z₀ - (m : ℝ) →
        ∑ j : Fin (m + 1), Polynomial.aeval z (c j) * Ik p 0 (z + (j : ℕ)) = 0 := by
      let W : Set ℂ := {z : ℂ | z.re < z₀ - (m : ℝ)}
      have hW_open : IsOpen W := isOpen_lt Complex.continuous_re continuous_const
      have hW_conn : IsPreconnected W := (convex_halfSpace_re_lt _).isPreconnected
      let Φ : ℂ → ℂ := fun z => ∑ j : Fin (m + 1), Polynomial.aeval z (c j) * Ik p 0 (z + (j : ℕ))
      have hΦ_diff : DifferentiableOn ℂ Φ W := by
        intro z hz
        apply DifferentiableAt.differentiableWithinAt
        apply DifferentiableAt.fun_sum
        intro j _
        have hc_diff : DifferentiableAt ℂ (fun w : ℂ => Polynomial.aeval w (c j)) z := by
          have : (fun w : ℂ => Polynomial.aeval w (c j)) =
              fun w : ℂ => ((c j).map (algebraMap ℝ ℂ)).eval w := by
            ext w; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          rw [this]; exact Polynomial.differentiableAt _
        have hj_re : (z + (j : ℕ)).re < z₀ := by
          simp only [Complex.add_re, Complex.natCast_re]
          have hjm : ((j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
          have hz' : z.re < z₀ - (m : ℝ) := hz
          linarith
        have hI_diff : DifferentiableAt ℂ (fun w : ℂ => Ik p 0 (w + (j : ℕ))) z :=
          DifferentiableAt.comp (g := Ik p 0) (f := fun w : ℂ => w + (j : ℕ)) z
            (hasDerivAt_Ik hQ 0 hj_re).differentiableAt
            ((differentiableAt_id).add (differentiableAt_const _))
        exact hc_diff.mul hI_diff
      have hΦ_an : AnalyticOnNhd ℂ Φ W := hΦ_diff.analyticOnNhd hW_open
      set w₀ : ℂ := ((z₀ - M₀ - 1 : ℝ) : ℂ)
      have hw₀_W : w₀ ∈ W := by
        simp only [W, Set.mem_ofPred_eq, w₀, Complex.ofReal_re]
        linarith
      have hEv : Φ =ᶠ[nhds w₀] (fun _ => (0 : ℂ)) := by
        have hopen_far : IsOpen {z : ℂ | z.re < z₀ - M₀} :=
          isOpen_lt Complex.continuous_re continuous_const
        filter_upwards [hopen_far.mem_nhds (by simp [w₀])] with z hz
        exact hrec_far z hz
      exact fun z hz => hΦ_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hW_conn hw₀_W hEv hz
    -- Step 4: Shift by m to get P(z) * Ik p 0 z = R(z) on {z | z.re < z₀}, with R holomorphic on U = {z | z.re < z₀ + 1}
    let U : Set ℂ := {z : ℂ | z.re < z₀ + 1}
    have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
    let P : Polynomial ℂ := ((c (Fin.last m)).map (algebraMap ℝ ℂ)).comp (Polynomial.X - Polynomial.C (m : ℂ))
    have hP_ne : P ≠ 0 := by
      have hmap_ne : (c (Fin.last m)).map (algebraMap ℝ ℂ) ≠ 0 :=
        Polynomial.map_ne_zero hcm_ne
      intro h0
      have h1 := congr_arg (fun g => g.comp (Polynomial.X + Polynomial.C (m : ℂ))) h0
      simp only [P, Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, add_sub_cancel_right, Polynomial.comp_X, Polynomial.zero_comp] at h1
      exact hmap_ne h1
    let R : ℂ → ℂ := fun z =>
      - ∑ j : Fin m, Polynomial.aeval (z - (m : ℂ)) (c j.castSucc) *
          Ik p 0 (z - (m : ℂ) + (j : ℕ))
    have hR_diff : DifferentiableOn ℂ R U := by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.neg
      apply DifferentiableAt.fun_sum
      intro j _
      have hc_diff : DifferentiableAt ℂ (fun w : ℂ => Polynomial.aeval (w - (m : ℂ)) (c j.castSucc)) z := by
        have : (fun w : ℂ => Polynomial.aeval (w - (m : ℂ)) (c j.castSucc)) =
            fun w : ℂ => ((c j.castSucc).map (algebraMap ℝ ℂ)).eval (w - (m : ℂ)) := by
          ext w; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        rw [this]
        exact (Polynomial.differentiableAt _).comp z ((differentiableAt_id).sub (differentiableAt_const _))
      have hj_re : (z - (m : ℂ) + (j : ℕ)).re < z₀ := by
        simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re]
        have hjlt' : ((j : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
        have hz' : z.re < z₀ + 1 := hz
        linarith
      have hI_diff : DifferentiableAt ℂ (fun w : ℂ => Ik p 0 (w - (m : ℂ) + (j : ℕ))) z :=
        DifferentiableAt.comp (g := Ik p 0) (f := fun w : ℂ => w - (m : ℂ) + (j : ℕ)) z
          (hasDerivAt_Ik hQ 0 hj_re).differentiableAt
          (((differentiableAt_id).sub (differentiableAt_const _)).add (differentiableAt_const _))
      exact hc_diff.mul hI_diff
    have hPR_eq : ∀ z : ℂ, z.re < z₀ → P.eval z * Ik p 0 z = R z := by
      intro z hz
      have h1 := hrec_all (z - (m : ℂ)) (by simp [hz])
      rw [Fin.sum_univ_castSucc] at h1
      have hlast : Polynomial.aeval (z - (m : ℂ)) (c (Fin.last m)) * Ik p 0 (z - (m : ℂ) + (m : ℕ)) =
          P.eval z * Ik p 0 z := by
        have hsub : z - (m : ℂ) + (m : ℕ) = z := by ring
        rw [hsub]
        congr 1
        simp only [P, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [Fin.val_last, hlast] at h1
      exact eq_neg_of_add_eq_zero_right h1
    -- Step 5: Removable singularity at z₀ using Polynomial factoring + iterated dslope
    let d₀ : ℕ := P.rootMultiplicity (z₀ : ℂ)
    obtain ⟨Qpoly, hP_fac, hQ_ndvd⟩ :=
      Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne (z₀ : ℂ)
    have hQpoly_ne : Qpoly.eval (z₀ : ℂ) ≠ 0 := by
      intro h0
      exact hQ_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
    have hI_bdd : ∀ t : ℝ, t < z₀ → ‖Ik p 0 (t : ℂ)‖ ≤
        ∫ x : Fin (n' + 1) → ℝ, Q x ^ z₀ * Real.exp (MvPolynomial.eval x p) := by
      intro t ht
      unfold Ik
      calc ‖∫ x : Fin (n' + 1) → ℝ, ((Real.log (Q x) : ℂ) ^ 0) * ((Q x : ℂ) ^ (t : ℂ)) *
              Complex.exp (MvPolynomial.eval x p : ℂ)‖
          ≤ ∫ x : Fin (n' + 1) → ℝ, ‖((Real.log (Q x) : ℂ) ^ 0) * ((Q x : ℂ) ^ (t : ℂ)) *
              Complex.exp (MvPolynomial.eval x p : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : Fin (n' + 1) → ℝ, Q x ^ z₀ * Real.exp (MvPolynomial.eval x p) := by
            apply MeasureTheory.integral_mono (integrable_Ik_integrand hQ 0 (by simpa using ht)).norm hQ
            intro x
            dsimp only
            rw [pow_zero, one_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (Q_pos x),
              Complex.ofReal_re, Complex.norm_exp_ofReal]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (Q_ge_one x) (le_of_lt ht)) (Real.exp_nonneg _)
    have hfac_R : ∀ k : ℕ, k ≤ d₀ → ∃ Rk : ℂ → ℂ,
        DifferentiableOn ℂ Rk U ∧ ∀ z ∈ U, R z = (z - (z₀ : ℂ)) ^ k * Rk z := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨R, hR_diff, fun z _ => by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨Rk, hRk_diff, hRk_eq⟩ := ih (Nat.le_of_succ_le hk)
        have hRk_zero : Rk (z₀ : ℂ) = 0 := by
          have hcont_Rk : ContinuousAt Rk (z₀ : ℂ) :=
            (hRk_diff.differentiableAt (hU_open.mem_nhds (by simp [U]))).continuousAt
          have htend1 : Filter.Tendsto (fun t : ℝ => Rk (t : ℂ)) (nhdsWithin z₀ (Set.Iio z₀))
              (nhds (Rk (z₀ : ℂ))) :=
            hcont_Rk.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          have htend0 : Filter.Tendsto (fun t : ℝ => ‖Rk (t : ℂ)‖) (nhdsWithin z₀ (Set.Iio z₀)) (nhds 0) := by
            apply squeeze_zero_norm' (a := fun t : ℝ =>
              |(t : ℝ) - z₀| ^ (d₀ - k) * ‖Qpoly.eval (t : ℂ)‖ *
                ∫ x : Fin (n' + 1) → ℝ, Q x ^ z₀ * Real.exp (MvPolynomial.eval x p))
            · filter_upwards [self_mem_nhdsWithin] with t ht
              have ht' : t < z₀ := ht
              have htU : (t : ℂ) ∈ U := by simp only [U, Set.mem_ofPred_eq, Complex.ofReal_re]; linarith
              have hPR := hPR_eq (t : ℂ) (by simpa using ht')
              rw [hRk_eq (t : ℂ) htU, hP_fac] at hPR
              simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C] at hPR
              have hne : ((t : ℂ) - (z₀ : ℂ)) ^ k ≠ 0 :=
                pow_ne_zero k (sub_ne_zero.mpr (Complex.ofReal_injective.ne (ne_of_lt ht')))
              have hsplit : ((t : ℂ) - (z₀ : ℂ)) ^ d₀ =
                  ((t : ℂ) - (z₀ : ℂ)) ^ k * ((t : ℂ) - (z₀ : ℂ)) ^ (d₀ - k) := by
                rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_succ_le hk)]
              rw [hsplit, mul_assoc, mul_assoc] at hPR
              have hRkt : Rk (t : ℂ) = ((t : ℂ) - (z₀ : ℂ)) ^ (d₀ - k) * (Qpoly.eval (t : ℂ) * Ik p 0 (t : ℂ)) :=
                (mul_left_cancel₀ hne hPR).symm
              rw [hRkt, Real.norm_eq_abs, abs_norm, norm_mul, norm_mul, norm_pow,
                ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
              apply mul_le_mul_of_nonneg_left (hI_bdd t ht') (by positivity)
            · have hpos_exp : 0 < d₀ - k := by omega
              have hlim : Filter.Tendsto (fun t : ℝ =>
                  |t - z₀| ^ (d₀ - k) * ‖Qpoly.eval (t : ℂ)‖ *
                    ∫ x : Fin (n' + 1) → ℝ, Q x ^ z₀ * Real.exp (MvPolynomial.eval x p))
                  (nhdsWithin z₀ (Set.Iio z₀))
                  (nhds (|z₀ - z₀| ^ (d₀ - k) * ‖Qpoly.eval (z₀ : ℂ)‖ *
                    ∫ x : Fin (n' + 1) → ℝ, Q x ^ z₀ * Real.exp (MvPolynomial.eval x p))) := by
                have hc : Continuous (fun t : ℝ =>
                    |t - z₀| ^ (d₀ - k) * ‖Qpoly.eval (t : ℂ)‖ *
                      ∫ x : Fin (n' + 1) → ℝ, Q x ^ z₀ * Real.exp (MvPolynomial.eval x p)) :=
                  (((continuous_id.sub continuous_const).abs.pow _).mul
                    ((Qpoly.continuous.comp Complex.continuous_ofReal).norm)).mul continuous_const
                exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              simpa [zero_pow (Nat.ne_of_gt hpos_exp)] using hlim
          have hnorm0 : ‖Rk (z₀ : ℂ)‖ = 0 := tendsto_nhds_unique htend1.norm htend0
          exact norm_eq_zero.mp hnorm0
        refine ⟨dslope Rk (z₀ : ℂ), ?_, ?_⟩
        · exact (Complex.differentiableOn_dslope (hU_open.mem_nhds (by simp [U]))).mpr hRk_diff
        · intro z hz
          rw [hRk_eq z hz, pow_succ, mul_assoc]
          congr 1
          have hds := sub_smul_dslope Rk (z₀ : ℂ) z
          rw [hRk_zero, sub_zero, smul_eq_mul] at hds
          exact hds.symm
    obtain ⟨Rd, hRd_diff, hRd_eq⟩ := hfac_R d₀ le_rfl
    -- Step 6: Build H = Rd / Qpoly on a ball around z₀, and apply Cauchy Taylor series + Tonelli
    have hQpoly_cont : ContinuousAt (fun z : ℂ => Qpoly.eval z) (z₀ : ℂ) :=
      Qpoly.continuous.continuousAt
    have hQ_nhds : ∀ᶠ z in nhds (z₀ : ℂ), Qpoly.eval z ≠ 0 :=
      hQpoly_cont.eventually_ne hQpoly_ne
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hQ_nhds
    set δ : ℝ := min (ρ / 3) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hball_U : Metric.ball (z₀ : ℂ) (2 * δ) ⊆ U := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre : z.re - z₀ ≤ ‖z - (z₀ : ℂ)‖ := by
        simpa [Complex.sub_re] using (le_abs_self _).trans (Complex.abs_re_le_norm (z - (z₀ : ℂ)))
      have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
      simp only [U, Set.mem_ofPred_eq]
      linarith
    have hball_Q : ∀ z ∈ Metric.ball (z₀ : ℂ) (2 * δ), Qpoly.eval z ≠ 0 := by
      intro z hz
      apply hρ_ball z
      rw [Metric.mem_ball] at hz ⊢
      have hδ2 : δ ≤ ρ / 3 := min_le_left _ _
      linarith
    let Hhol : ℂ → ℂ := fun z => Rd z / Qpoly.eval z
    have hH_diff : DifferentiableOn ℂ Hhol (Metric.ball (z₀ : ℂ) (2 * δ)) := by
      intro z hz
      exact (hRd_diff z (hball_U hz)).mono hball_U |>.div
        (Qpoly.differentiableAt.differentiableWithinAt) (hball_Q z hz)
    have hH_eq_I : ∀ z ∈ Metric.ball (z₀ : ℂ) (2 * δ), z.re < z₀ → Hhol z = Ik p 0 z := by
      intro z hz hre
      have hPR := hPR_eq z hre
      rw [hRd_eq z (hball_U hz), hP_fac] at hPR
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hPR
      have hne_z : z ≠ (z₀ : ℂ) := by
        intro heq; rw [heq, Complex.ofReal_re] at hre; exact lt_irrefl _ hre
      have hpow_ne : (z - (z₀ : ℂ)) ^ d₀ ≠ 0 := pow_ne_zero d₀ (sub_ne_zero.mpr hne_z)
      rw [mul_assoc] at hPR
      have hQI := mul_left_cancel₀ hpow_ne hPR
      rw [div_eq_iff (hball_Q z hz), mul_comm]
      exact hQI.symm
    set a : ℝ := z₀ - δ / 2
    have hball_a : Metric.ball (a : ℂ) (3 / 2 * δ) ⊆ Metric.ball (z₀ : ℂ) (2 * δ) := by
      intro z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz ⊢
      have hdist : ‖(a : ℂ) - (z₀ : ℂ)‖ = δ / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : a - z₀ = -(δ / 2) := by simp [a]
        rw [this, abs_neg, abs_of_pos (by positivity)]
      calc ‖z - (z₀ : ℂ)‖ = ‖(z - (a : ℂ)) + ((a : ℂ) - (z₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (a : ℂ)‖ + ‖(a : ℂ) - (z₀ : ℂ)‖ := norm_add_le _ _
        _ < 3 / 2 * δ + δ / 2 := by linarith
        _ = 2 * δ := by ring
    have hH_diff_a : DifferentiableOn ℂ Hhol (Metric.ball (a : ℂ) (3 / 2 * δ)) :=
      hH_diff.mono hball_a
    have hmem_ar : ((a + δ : ℝ) : ℂ) ∈ Metric.ball (a : ℂ) (3 / 2 * δ) := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      simp [abs_of_pos hδ_pos]; linarith
    have htaylor := Complex.hasSum_taylorSeries_on_ball hH_diff_a hmem_ar
    have hH_eq_nhds : Hhol =ᶠ[nhds (a : ℂ)] Ik p 0 := by
      have hopen_int : IsOpen (Metric.ball (z₀ : ℂ) (2 * δ) ∩ {z : ℂ | z.re < z₀}) :=
        Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_re continuous_const)
      have ha_mem : (a : ℂ) ∈ Metric.ball (z₀ : ℂ) (2 * δ) ∩ {z : ℂ | z.re < z₀} := by
        refine ⟨?_, by simp [a, hδ_pos]⟩
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        have : a - z₀ = -(δ / 2) := by simp [a]
        rw [this, abs_neg, abs_of_pos (by positivity)]; linarith
      filter_upwards [hopen_int.mem_nhds ha_mem] with z hz
      exact hH_eq_I z hz.1 hz.2
    have ha_lt : (a : ℂ).re < z₀ := by simp [a, hδ_pos]
    have hnn : ∀ k x, 0 ≤ (Real.log (Q x)) ^ k * Q x ^ a * Real.exp (MvPolynomial.eval x p) :=
      fun k x => by
        have := Real.log_nonneg (Q_ge_one x)
        have := Real.rpow_nonneg (le_of_lt (Q_pos x)) a
        positivity
    have hint_k : ∀ k : ℕ, Integrable (fun x : Fin (n' + 1) → ℝ =>
        (Real.log (Q x)) ^ k * Q x ^ a * Real.exp (MvPolynomial.eval x p)) := fun k => by
      refine (integrable_Ik_integrand hQ k ha_lt).re.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_cpow (le_of_lt (Q_pos x)),
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    have hderiv_H : ∀ k : ℕ, iteratedDeriv k Hhol (a : ℂ) =
        ((∫ x : Fin (n' + 1) → ℝ, (Real.log (Q x)) ^ k * Q x ^ a *
          Real.exp (MvPolynomial.eval x p) : ℝ) : ℂ) := by
      intro k
      rw [hH_eq_nhds.iteratedDeriv_eq k, iteratedDeriv_Ik hQ k ha_lt, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_cpow (le_of_lt (Q_pos x)),
        Complex.ofReal_exp]
    have htaylor_re : HasSum (fun k : ℕ =>
        (k.factorial : ℝ)⁻¹ * δ ^ k *
          ∫ x : Fin (n' + 1) → ℝ, (Real.log (Q x)) ^ k * Q x ^ a *
            Real.exp (MvPolynomial.eval x p)) (Hhol ((a + δ : ℝ) : ℂ)).re := by
      have hre := Complex.reCLM.hasSum htaylor
      convert hre using 1
      · ext k
        rw [hderiv_H k]
        have hsub : ((a + δ : ℝ) : ℂ) - (a : ℂ) = (δ : ℂ) := by push_cast; ring
        rw [hsub]
        simp only [Complex.reCLM_apply, smul_eq_mul, ← Complex.ofReal_pow,
          ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      · rfl
    have hterm_meas : ∀ k : ℕ, AEMeasurable (fun x : Fin (n' + 1) → ℝ =>
        ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * δ ^ k *
          ((Real.log (Q x)) ^ k * Q x ^ a * Real.exp (MvPolynomial.eval x p)))) volume :=
      fun k => ((hint_k k).const_mul _).aemeasurable.ennreal_ofReal
    have htsum_pt : ∀ x : Fin (n' + 1) → ℝ,
        ENNReal.ofReal (Q x ^ (a + δ) * Real.exp (MvPolynomial.eval x p)) =
        ∑' k : ℕ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * δ ^ k *
          ((Real.log (Q x)) ^ k * Q x ^ a * Real.exp (MvPolynomial.eval x p))) := by
      intro x
      have hexp_sum : HasSum (fun k : ℕ => (δ * Real.log (Q x)) ^ k / (k.factorial : ℝ))
          (Real.exp (δ * Real.log (Q x))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (δ * Real.log (Q x))
      have hmul_sum : HasSum (fun k : ℕ =>
          ((δ * Real.log (Q x)) ^ k / (k.factorial : ℝ)) *
            (Q x ^ a * Real.exp (MvPolynomial.eval x p)))
          (Real.exp (δ * Real.log (Q x)) * (Q x ^ a * Real.exp (MvPolynomial.eval x p))) :=
        hexp_sum.mul_right _
      have hQ_eq : Real.exp (δ * Real.log (Q x)) * (Q x ^ a * Real.exp (MvPolynomial.eval x p)) =
          Q x ^ (a + δ) * Real.exp (MvPolynomial.eval x p) := by
        rw [mul_comm δ (Real.log (Q x)), ← Real.rpow_def_of_pos (Q_pos x) δ,
          ← mul_assoc, ← Real.rpow_add (Q_pos x), add_comm δ a]
      rw [hQ_eq] at hmul_sum
      have hsum_eq : (fun k : ℕ =>
          ((δ * Real.log (Q x)) ^ k / (k.factorial : ℝ)) *
            (Q x ^ a * Real.exp (MvPolynomial.eval x p))) =
          (fun k : ℕ => (k.factorial : ℝ)⁻¹ * δ ^ k *
            ((Real.log (Q x)) ^ k * Q x ^ a * Real.exp (MvPolynomial.eval x p))) := by
        ext k; rw [mul_pow, div_eq_inv_mul]; ring
      rw [hsum_eq] at hmul_sum
      rw [← hmul_sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by
        have := hnn k x; positivity) hmul_sum.summable]
    have hlint_lt_top : ∫⁻ x : Fin (n' + 1) → ℝ,
        ENNReal.ofReal (Q x ^ (a + δ) * Real.exp (MvPolynomial.eval x p)) < ⊤ := by
      simp_rw [htsum_pt]
      rw [MeasureTheory.lintegral_tsum hterm_meas]
      have hterm_eq : ∀ k : ℕ,
          ∫⁻ x : Fin (n' + 1) → ℝ, ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * δ ^ k *
            ((Real.log (Q x)) ^ k * Q x ^ a * Real.exp (MvPolynomial.eval x p))) =
          ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * δ ^ k *
            ∫ x : Fin (n' + 1) → ℝ, (Real.log (Q x)) ^ k * Q x ^ a *
              Real.exp (MvPolynomial.eval x p)) := by
        intro k
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal ((hint_k k).const_mul _)
          (Filter.Eventually.of_forall fun x => by have := hnn k x; positivity),
          MeasureTheory.integral_const_mul]
      simp_rw [hterm_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by
        exact mul_nonneg (by positivity) (integral_nonneg_of_ae (Filter.Eventually.of_forall (hnn k)))) htaylor_re.summable]
      exact ENNReal.ofReal_lt_top
    have hint_Q_new : Integrable (fun x : Fin (n' + 1) → ℝ =>
        Q x ^ ((s₀ + δ) / 2) * Real.exp (MvPolynomial.eval x p)) := by
      have hexp_eq : (s₀ + δ) / 2 = a + δ := by simp [a, z₀]; ring
      rw [hexp_eq]
      have hcont : Continuous (fun x : Fin (n' + 1) → ℝ =>
          Q x ^ (a + δ) * Real.exp (MvPolynomial.eval x p)) :=
        (continuous_Q.rpow_const (fun x => Or.inl (ne_of_gt (Q_pos x)))).mul
          (Real.continuous_exp.comp (MvPolynomial.continuous_eval p))
      refine ⟨hcont.aestronglyMeasurable, ?_⟩
      rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt (Q_pos x)) _) (Real.exp_nonneg _))]
      exact hlint_lt_top
    exact ⟨δ, hδ_pos, integrable_f_of_integrable_Q (by linarith) hint_Q_new⟩

end Analytic

end MO244098

theorem OMA.solution : type_of% @OMA.S_mo_244098.main := by
  intro n p _ _ hp s hs hint
  exact MO244098.openness_of_poly_diff_eq p hp s hs hint (MO244098.exists_poly_diff_eq p)
