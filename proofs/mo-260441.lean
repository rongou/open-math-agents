import OMAStatements.S_mo_260441
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_260441

namespace OMA.P_mo_260441

section SpechtHelpers

lemma spechtAct_one {K : Type*} [CommRing K] {d : ℕ} (lam : Partition d)
    (x : SpechtModule K lam) : spechtAct K lam 1 x = x := by
  apply Subtype.ext
  funext ρ
  simp [spechtAct, leftRegAct]

lemma spechtAct_mul {K : Type*} [CommRing K] {d : ℕ} (lam : Partition d)
    (τ₁ τ₂ : Equiv.Perm (Fin d)) (x : SpechtModule K lam) :
    spechtAct K lam (τ₁ * τ₂) x = spechtAct K lam τ₁ (spechtAct K lam τ₂ x) := by
  apply Subtype.ext
  funext ρ
  simp [spechtAct, leftRegAct, mul_assoc]

lemma spechtAct_add {K : Type*} [CommRing K] {d : ℕ} (lam : Partition d)
    (τ : Equiv.Perm (Fin d)) (x y : SpechtModule K lam) :
    spechtAct K lam τ (x + y) = spechtAct K lam τ x + spechtAct K lam τ y :=
  Subtype.ext rfl

lemma spechtAct_smul {K : Type*} [CommRing K] {d : ℕ} (lam : Partition d)
    (τ : Equiv.Perm (Fin d)) (c : K) (x : SpechtModule K lam) :
    spechtAct K lam τ (c • x) = c • spechtAct K lam τ x :=
  Subtype.ext rfl

end SpechtHelpers

section Part1

lemma perm_apply_cast {α : Type*} {P : α → ℕ}
    (π : ∀ k, Equiv.Perm {i : α // P i = k}) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (x : {i : α // P i = k₁}) (y : {i : α // P i = k₂}) (hxy : x.1 = y.1) :
    (π k₁ x).1 = (π k₂ y).1 := by
  subst hk
  have : x = y := Subtype.ext hxy
  rw [this]

def fiberPerm {n : ℕ} (μ : Fin n → ℕ) (σ : WeightStab μ) (k : ℕ) :
    Equiv.Perm {i : Fin n // μ i = k} where
  toFun x := ⟨σ.1 x.1, by rw [σ.2 x.1, x.2]⟩
  invFun x := ⟨(σ.1 : Equiv.Perm (Fin n))⁻¹ x.1, by
    have h := σ.2 ((σ.1 : Equiv.Perm (Fin n))⁻¹ x.1)
    have h' : σ.1 ((σ.1 : Equiv.Perm (Fin n))⁻¹ x.1) = x.1 := by simp
    rw [← h, h', x.2]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)

def fromFiberPerm {n : ℕ} (μ : Fin n → ℕ)
    (π : ∀ k : ℕ, Equiv.Perm {i : Fin n // μ i = k}) : WeightStab μ :=
  ⟨{ toFun := fun i => (π (μ i) ⟨i, rfl⟩).1
     invFun := fun i => ((π (μ i))⁻¹ ⟨i, rfl⟩).1
     left_inv := fun i => by
       have hj : μ (π (μ i) ⟨i, rfl⟩).1 = μ i := (π (μ i) ⟨i, rfl⟩).2
       have hcast := perm_apply_cast (fun k => (π k)⁻¹) hj
         ⟨(π (μ i) ⟨i, rfl⟩).1, rfl⟩ (π (μ i) ⟨i, rfl⟩) rfl
       simpa using hcast
     right_inv := fun i => by
       have hj : μ ((π (μ i))⁻¹ ⟨i, rfl⟩).1 = μ i := ((π (μ i))⁻¹ ⟨i, rfl⟩).2
       have hcast := perm_apply_cast π hj
         ⟨((π (μ i))⁻¹ ⟨i, rfl⟩).1, rfl⟩ ((π (μ i))⁻¹ ⟨i, rfl⟩) rfl
       simpa using hcast },
   fun i => (π (μ i) ⟨i, rfl⟩).2⟩

lemma part1 {n : ℕ} (μ : Fin n → ℕ) :
    Nonempty (WeightStab μ ≃* ∀ k : ℕ, Equiv.Perm {i : Fin n // μ i = k}) := by
  refine ⟨{
    toFun := fiberPerm μ
    invFun := fromFiberPerm μ
    left_inv := fun σ => by ext i; rfl
    right_inv := fun π => by
      funext k
      apply Equiv.ext
      rintro ⟨i, hi⟩
      apply Subtype.ext
      change (π (μ i) ⟨i, rfl⟩).1 = (π k ⟨i, hi⟩).1
      exact perm_apply_cast π hi ⟨i, rfl⟩ ⟨i, hi⟩ rfl
    map_mul' := fun σ₁ σ₂ => by
      funext k
      ext ⟨i, hi⟩
      rfl
  }⟩

end Part1

section Part2

lemma part2 {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d) (μ : Fin n → ℕ)
    (σ : ZeroPartStab μ) (φ : WeightSpace K lam μ) :
    weightSpaceAct K σ.1 φ = φ := by
  apply Subtype.ext
  ext x w
  change (φ.1 x) ⟨fun t => (σ.1.1 : Equiv.Perm (Fin n))⁻¹ (w.1 t), _⟩ = (φ.1 x) w
  have hw : (⟨fun t => (σ.1.1 : Equiv.Perm (Fin n))⁻¹ (w.1 t), by
      funext i
      trans wordContent w.1 (σ.1.1 i)
      · unfold wordContent
        congr 1
        ext t
        simp [Equiv.symm_apply_eq]
      · rw [congrFun w.2 (σ.1.1 i), σ.1.2 i]⟩ : WeightWord (d := d) μ) = w := by
    apply Subtype.ext
    funext t
    have hpos : 0 < μ (w.1 t) := by
      rw [← congrFun w.2 (w.1 t)]
      exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, rfl⟩⟩
    have hfix : σ.1.1 (w.1 t) = w.1 t := σ.2 (w.1 t) (Nat.ne_of_gt hpos)
    exact (Equiv.Perm.inv_eq_iff_eq).2 hfix.symm
  exact congrArg (φ.1 x) hw

end Part2

section Part3

def padWord {d n : ℕ} (μ : Fin n → ℕ) (m : ℕ) (w : WeightWord (d := d) μ) :
    WeightWord (d := d) (padZero μ m) :=
  ⟨fun t => ⟨(w.1 t).val, Nat.lt_of_lt_of_le (w.1 t).isLt (Nat.le_add_right n m)⟩, by
    funext i
    unfold padZero wordContent
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]
      rw [← congrFun w.2 ⟨i.val, hi⟩]
      unfold wordContent
      congr 1
      ext t
      simp [Fin.ext_iff]
    · simp only [hi, ↓reduceDIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ h
      have hlt : (w.1 t).val < n := (w.1 t).isLt
      have : (w.1 t).val = i.val := congrArg Fin.val h
      omega⟩

lemma unpadWord_lt {d n : ℕ} (μ : Fin n → ℕ) (m : ℕ)
    (w : WeightWord (d := d) (padZero μ m)) (t : Fin d) : (w.1 t).val < n := by
  by_contra h
  have hpos : 0 < padZero μ m (w.1 t) := by
    rw [← congrFun w.2 (w.1 t)]
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, rfl⟩⟩
  simp [padZero, h] at hpos

def unpadWord {d n : ℕ} (μ : Fin n → ℕ) (m : ℕ)
    (w : WeightWord (d := d) (padZero μ m)) : WeightWord (d := d) μ :=
  ⟨fun t => ⟨(w.1 t).val, unpadWord_lt μ m w t⟩, by
    funext i
    have h0 := congrFun w.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩
    simp only [padZero, i.isLt, ↓reduceDIte] at h0
    rw [← h0]
    unfold wordContent
    congr 1
    ext t
    simp [Fin.ext_iff]⟩

def padTensorEquiv (K : Type*) [CommRing K] {d n : ℕ} (μ : Fin n → ℕ) (m : ℕ) :
    TensorWeightSpace K (d := d) μ ≃ₗ[K] TensorWeightSpace K (d := d) (padZero μ m) where
  toFun f w := f (unpadWord μ m w)
  invFun g w := g (padWord μ m w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    funext w
    refine congrArg f (Subtype.ext (funext fun t => rfl))
  right_inv g := by
    funext w
    refine congrArg g (Subtype.ext (funext fun t => rfl))

lemma padTensorEquiv_sd (K : Type*) [CommRing K] {d n : ℕ} (μ : Fin n → ℕ) (m : ℕ)
    (τ : Equiv.Perm (Fin d)) (f : TensorWeightSpace K (d := d) μ) :
    padTensorEquiv K μ m (tensorSdAct K μ τ f) =
      tensorSdAct K (padZero μ m) τ (padTensorEquiv K μ m f) := by
  funext w
  refine congrArg f (Subtype.ext (funext fun t => rfl))

lemma padTensorEquiv_w (K : Type*) [CommRing K] {d n : ℕ} (μ : Fin n → ℕ) (m : ℕ)
    (σ : PosPartStab μ) (f : TensorWeightSpace K (d := d) μ) :
    padTensorEquiv K μ m (tensorWAct K μ σ.1 f) =
      tensorWAct K (padZero μ m) (padPosStab μ m σ).1 (padTensorEquiv K μ m f) := by
  funext w
  refine congrArg f (Subtype.ext (funext fun t => ?_))
  apply Fin.ext
  have hlt : (w.1 t).val < n := unpadWord_lt μ m w t
  change ((σ.1.1 : Equiv.Perm (Fin n))⁻¹ ⟨(w.1 t).val, hlt⟩).val =
    (((padPosStab μ m σ).1.1 : Equiv.Perm (Fin (n + m)))⁻¹ (w.1 t)).val
  have hact : (padPosStab μ m σ).1.1 ⟨((σ.1.1 : Equiv.Perm (Fin n))⁻¹ ⟨(w.1 t).val, hlt⟩).val,
      Nat.lt_of_lt_of_le ((σ.1.1 : Equiv.Perm (Fin n))⁻¹ ⟨(w.1 t).val, hlt⟩).isLt
        (Nat.le_add_right n m)⟩ = w.1 t := by
    apply Fin.ext
    simp [padPosStab, ((σ.1.1 : Equiv.Perm (Fin n))⁻¹ ⟨(w.1 t).val, hlt⟩).isLt]
  have hinv := (Equiv.Perm.inv_eq_iff_eq).2 hact.symm
  exact congrArg Fin.val hinv.symm

lemma part3 {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d) (μ : Fin n → ℕ) (m : ℕ) :
    Nonempty (EquivLinearEquiv (K := K)
      (weightSpacePosAct K (lam := lam) (μ := μ))
      (fun σ : PosPartStab μ => weightSpacePosAct K (lam := lam) (padPosStab μ m σ))) := by
  let e : TensorWeightSpace K (d := d) μ ≃ₗ[K] TensorWeightSpace K (d := d) (padZero μ m) :=
    padTensorEquiv K μ m
  let toFun : WeightSpace K lam μ → WeightSpace K lam (padZero μ m) := fun φ =>
    ⟨e.toLinearMap.comp φ.1, fun τ x => by
      change e (φ.1 (spechtAct K lam τ x)) =
        tensorSdAct K (padZero μ m) τ (e (φ.1 x))
      rw [φ.2 τ x, padTensorEquiv_sd]⟩
  let invFun : WeightSpace K lam (padZero μ m) → WeightSpace K lam μ := fun ψ =>
    ⟨e.symm.toLinearMap.comp ψ.1, fun τ x => by
      change e.symm (ψ.1 (spechtAct K lam τ x)) = tensorSdAct K μ τ (e.symm (ψ.1 x))
      apply e.injective
      rw [e.apply_symm_apply, ψ.2 τ x, padTensorEquiv_sd, e.apply_symm_apply]⟩
  refine ⟨{
    toLinearEquiv :=
      { toFun := toFun
        invFun := invFun
        map_add' := fun φ₁ φ₂ => by apply Subtype.ext; ext x w; rfl
        map_smul' := fun c φ => by apply Subtype.ext; ext x w; rfl
        left_inv := fun φ => by
          apply Subtype.ext; ext x w
          change e.symm (e (φ.1 x)) w = φ.1 x w
          rw [e.symm_apply_apply]
        right_inv := fun ψ => by
          apply Subtype.ext; ext x w
          change e (e.symm (ψ.1 x)) w = ψ.1 x w
          rw [e.apply_symm_apply] }
    map_act := fun σ φ => by
      apply Subtype.ext
      ext x w
      change e (tensorWAct K μ σ.1 (φ.1 x)) w =
        tensorWAct K (padZero μ m) (padPosStab μ m σ).1 (e (φ.1 x)) w
      rw [padTensorEquiv_w]
  }⟩

end Part3

section Part4

lemma prefixSum_zero {n : ℕ} (μ : Fin n → ℕ) : prefixSum μ 0 = 0 := by
  unfold prefixSum
  simp

lemma prefixSum_succ {n : ℕ} (μ : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    prefixSum μ (i + 1) = prefixSum μ i + μ ⟨i, hi⟩ := by
  unfold prefixSum
  have hset : (Finset.univ.filter fun j : Fin n => j.val < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter fun j : Fin n => j.val < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨i, hi⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < i) := by
    simp
  rw [hset, Finset.sum_insert hnot, add_comm]

lemma prefixSum_mono {n : ℕ} (μ : Fin n → ℕ) {i j : ℕ} (hij : i ≤ j) :
    prefixSum μ i ≤ prefixSum μ j := by
  unfold prefixSum
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  omega

lemma prefixSum_n {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    prefixSum μ n = d := by
  unfold prefixSum
  have hset : (Finset.univ.filter fun j : Fin n => j.val < n) = Finset.univ := by
    ext j; simp
  rw [hset, hμ]

lemma prefixSum_eq_sum_lt {n : ℕ} (μ : Fin n → ℕ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => j.val < i.val).card = i.val := by
  have hbij : (Finset.univ.filter fun j : Fin n => j.val < i.val).card =
      (Finset.range i.val).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨⟨k, lt_trans hk i.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
  rw [hbij, Finset.card_range]

lemma canonWordFun_filter_eq {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (t : Fin d) (i : Fin n)
    (hle : prefixSum μ i.val ≤ t.val) (hlt : t.val < prefixSum μ (i.val + 1)) :
    (Finset.univ.filter fun j : Fin n => prefixSum μ (j.val + 1) ≤ t.val) =
      Finset.univ.filter (fun j : Fin n => j.val < i.val) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    by_contra hge
    have hij : i.val + 1 ≤ j.val + 1 := by omega
    have hm := prefixSum_mono μ hij
    omega
  · intro hj
    have hji : j.val + 1 ≤ i.val := hj
    have hm := prefixSum_mono μ hji
    omega

lemma canonWordFun_eq_of_bounds {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (t : Fin d) (i : Fin n)
    (hle : prefixSum μ i.val ≤ t.val) (hlt : t.val < prefixSum μ (i.val + 1)) :
    canonWordFun μ hμ t = i := by
  apply Fin.ext
  change (Finset.univ.filter fun j : Fin n => prefixSum μ (j.val + 1) ≤ t.val).card = i.val
  rw [canonWordFun_filter_eq μ hμ t i hle hlt, prefixSum_eq_sum_lt μ i]

lemma canonWordFun_bounds {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (t : Fin d) :
    prefixSum μ (canonWordFun μ hμ t).val ≤ t.val ∧
      t.val < prefixSum μ ((canonWordFun μ hμ t).val + 1) := by
  have hn0 : 0 < n := by
    by_contra hn
    have hn' : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn'
    simp at hμ
    have := t.isLt
    omega
  let S := Finset.univ.filter fun i : Fin n => t.val < prefixSum μ (i.val + 1)
  have hS : S.Nonempty := by
    refine ⟨⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.sub_add_cancel hn0, prefixSum_n μ hμ]
    exact t.isLt
  let i₀ := S.min' hS
  have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
  have hlt : t.val < prefixSum μ (i₀.val + 1) := (Finset.mem_filter.1 hi₀_mem).2
  have hle : prefixSum μ i₀.val ≤ t.val := by
    by_cases h0 : i₀.val = 0
    · rw [h0, prefixSum_zero]; exact Nat.zero_le _
    · have hm : i₀.val - 1 < i₀.val := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
      let prev : Fin n := ⟨i₀.val - 1, lt_trans hm i₀.isLt⟩
      have hnot : prev ∉ S := fun hmem =>
        Nat.not_lt_of_ge (Finset.min'_le S prev hmem) hm
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hsucc : prev.val + 1 = i₀.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      rwa [hsucc] at hnot
  have heq : canonWordFun μ hμ t = i₀ := canonWordFun_eq_of_bounds μ hμ t i₀ hle hlt
  rw [heq]
  exact ⟨hle, hlt⟩

lemma canonWordFun_eq_iff {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (t : Fin d) (i : Fin n) :
    canonWordFun μ hμ t = i ↔ prefixSum μ i.val ≤ t.val ∧ t.val < prefixSum μ (i.val + 1) := by
  constructor
  · intro h
    subst h
    exact canonWordFun_bounds μ hμ t
  · intro ⟨hle, hlt⟩
    exact canonWordFun_eq_of_bounds μ hμ t i hle hlt

lemma sigma_fin_eq {α : Type*} {f : α → ℕ} {a b : α} {x : Fin (f a)} {y : Fin (f b)}
    (hab : a = b) (hval : x.val = y.val) : (⟨a, x⟩ : Σ i, Fin (f i)) = ⟨b, y⟩ := by
  subst hab
  congr 1
  exact Fin.ext hval

lemma blockEquiv_toFun_lt {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (i : Fin n) (r : Fin (μ i)) : prefixSum μ i.val + r.val < d := by
  have h1 := prefixSum_mono μ (i.isLt : i.val + 1 ≤ n)
  rw [prefixSum_succ μ i.val i.isLt, Fin.eta, prefixSum_n μ hμ] at h1
  have h2 := r.isLt
  omega

def blockEquiv {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    (Σ i : Fin n, Fin (μ i)) ≃ Fin d where
  toFun x := ⟨prefixSum μ x.1.val + x.2.val, blockEquiv_toFun_lt μ hμ x.1 x.2⟩
  invFun t := ⟨canonWordFun μ hμ t, ⟨t.val - prefixSum μ (canonWordFun μ hμ t).val, by
    have hb := canonWordFun_bounds μ hμ t
    rw [prefixSum_succ μ _ (canonWordFun μ hμ t).isLt, Fin.eta] at hb
    omega⟩⟩
  left_inv x := by
    rcases x with ⟨i, r⟩
    have hle : prefixSum μ i.val ≤ prefixSum μ i.val + r.val := Nat.le_add_right _ _
    have hlt : prefixSum μ i.val + r.val < prefixSum μ (i.val + 1) := by
      rw [prefixSum_succ μ i.val i.isLt, Fin.eta]
      exact Nat.add_lt_add_left r.isLt _
    have hc : canonWordFun μ hμ ⟨prefixSum μ i.val + r.val, blockEquiv_toFun_lt μ hμ i r⟩ = i :=
      canonWordFun_eq_of_bounds μ hμ _ i hle hlt
    refine sigma_fin_eq hc ?_
    change (prefixSum μ i.val + r.val) -
      prefixSum μ (canonWordFun μ hμ ⟨prefixSum μ i.val + r.val,
        blockEquiv_toFun_lt μ hμ i r⟩).val = r.val
    rw [hc, Nat.add_sub_cancel_left]
  right_inv t := by
    apply Fin.ext
    have hb := canonWordFun_bounds μ hμ t
    exact Nat.add_sub_of_le hb.1

lemma blockEquiv_canon {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (i : Fin n) (r : Fin (μ i)) :
    canonWordFun μ hμ (blockEquiv μ hμ ⟨i, r⟩) = i := by
  have h := congrArg Sigma.fst (blockEquiv μ hμ |>.left_inv ⟨i, r⟩)
  exact h

def blockMap {n : ℕ} (μ : Fin n → ℕ) (σ : PosPartStab μ) :
    (Σ i : Fin n, Fin (μ i)) → (Σ i : Fin n, Fin (μ i)) :=
  fun x => ⟨σ.1.1 x.1, ⟨x.2.val, by rw [σ.1.2 x.1]; exact x.2.isLt⟩⟩

lemma blockMap_one {n : ℕ} (μ : Fin n → ℕ) (x : Σ i : Fin n, Fin (μ i)) :
    blockMap μ 1 x = x := rfl

lemma blockMap_mul {n : ℕ} (μ : Fin n → ℕ) (σ₁ σ₂ : PosPartStab μ)
    (x : Σ i : Fin n, Fin (μ i)) :
    blockMap μ (σ₁ * σ₂) x = blockMap μ σ₁ (blockMap μ σ₂ x) := rfl

def wreathSectionFun {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (σ : PosPartStab μ) : Equiv.Perm (Fin d) where
  toFun t := blockEquiv μ hμ (blockMap μ σ ((blockEquiv μ hμ).symm t))
  invFun t := blockEquiv μ hμ (blockMap μ σ⁻¹ ((blockEquiv μ hμ).symm t))
  left_inv t := by
    simp only [Equiv.symm_apply_apply]
    rw [← blockMap_mul, inv_mul_cancel, blockMap_one, Equiv.apply_symm_apply]
  right_inv t := by
    simp only [Equiv.symm_apply_apply]
    rw [← blockMap_mul, mul_inv_cancel, blockMap_one, Equiv.apply_symm_apply]

lemma wreathSectionFun_spec {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (σ : PosPartStab μ) (t : Fin d) :
    canonWordFun μ hμ (wreathSectionFun μ hμ σ t) = σ.1.1 (canonWordFun μ hμ t) := by
  unfold wreathSectionFun
  rw [Equiv.coe_fn_mk, blockEquiv_canon]
  rfl

def wreathSection {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    PosPartStab μ →* WreathNormalizer μ hμ where
  toFun σ := ⟨wreathSectionFun μ hμ σ, ⟨σ, wreathSectionFun_spec μ hμ σ⟩⟩
  map_one' := by
    apply Subtype.ext
    ext t
    simp [wreathSectionFun, blockMap_one]
  map_mul' σ₁ σ₂ := by
    apply Subtype.ext
    ext t
    simp [wreathSectionFun, blockMap_mul]

lemma wreath_posStab_unique {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {τ : Equiv.Perm (Fin d)} {σ₁ σ₂ : PosPartStab μ}
    (h1 : ∀ t, canonWordFun μ hμ (τ t) = σ₁.1.1 (canonWordFun μ hμ t))
    (h2 : ∀ t, canonWordFun μ hμ (τ t) = σ₂.1.1 (canonWordFun μ hμ t)) :
    σ₁ = σ₂ := by
  ext i
  by_cases hi : μ i = 0
  · rw [σ₁.2 i hi, σ₂.2 i hi]
  · have hpos : 0 < μ i := Nat.pos_of_ne_zero hi
    let t := blockEquiv μ hμ ⟨i, ⟨0, hpos⟩⟩
    have ht : canonWordFun μ hμ t = i := blockEquiv_canon μ hμ i ⟨0, hpos⟩
    have heq := (h1 t).symm.trans (h2 t)
    rw [ht] at heq
    exact congrArg Fin.val heq

noncomputable def wreathProj {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    WreathNormalizer μ hμ →* PosPartStab μ where
  toFun τ := Classical.choose τ.2
  map_one' := by
    apply wreath_posStab_unique μ hμ (Classical.choose_spec (1 : WreathNormalizer μ hμ).2)
    intro t
    rfl
  map_mul' τ₁ τ₂ := by
    apply wreath_posStab_unique μ hμ (Classical.choose_spec (τ₁ * τ₂).2)
    intro t
    change canonWordFun μ hμ (τ₁.1 (τ₂.1 t)) = _
    rw [Classical.choose_spec τ₁.2, Classical.choose_spec τ₂.2]
    rfl

lemma wreathProj_spec {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (τ : WreathNormalizer μ hμ) (t : Fin d) :
    canonWordFun μ hμ (τ.1 t) = (wreathProj μ hμ τ).1.1 (canonWordFun μ hμ t) :=
  Classical.choose_spec τ.2 t

lemma wreathProj_section {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (σ : PosPartStab μ) :
    wreathProj μ hμ (wreathSection μ hμ σ) = σ :=
  wreath_posStab_unique μ hμ (wreathProj_spec μ hμ (wreathSection μ hμ σ))
    (wreathSectionFun_spec μ hμ σ)

lemma wreathProj_surjective {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    Function.Surjective (wreathProj μ hμ) :=
  fun σ => ⟨wreathSection μ hμ σ, wreathProj_section μ hμ σ⟩

lemma wreathProj_eq_one_iff {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (τ : WreathNormalizer μ hμ) :
    wreathProj μ hμ τ = 1 ↔ τ.1 ∈ YoungSubgroup μ hμ := by
  constructor
  · intro h t
    have hs := wreathProj_spec μ hμ τ t
    rw [h] at hs
    exact hs
  · intro h
    exact wreath_posStab_unique μ hμ (wreathProj_spec μ hμ τ) h

end Part4

section Part5

lemma canonWordFun_content {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    wordContent (canonWordFun μ hμ) = μ := by
  funext i
  unfold wordContent
  have hbij : (Finset.univ.filter fun t : Fin d => canonWordFun μ hμ t = i).card =
      (Finset.univ : Finset (Fin (μ i))).card := by
    refine Finset.card_bij
      (fun t ht => ⟨t.val - prefixSum μ i.val, by
        have ht' : canonWordFun μ hμ t = i := (Finset.mem_filter.1 ht).2
        have hb := (canonWordFun_eq_iff μ hμ t i).1 ht'
        rw [prefixSum_succ μ i.val i.isLt, Fin.eta] at hb
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      ?_
      ?_
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := ((canonWordFun_eq_iff μ hμ t₁ i).1 (Finset.mem_filter.1 ht₁).2).1
      have h2 := ((canonWordFun_eq_iff μ hμ t₂ i).1 (Finset.mem_filter.1 ht₂).2).1
      have hv : t₁.val - prefixSum μ i.val = t₂.val - prefixSum μ i.val := congrArg Fin.val heq
      apply Fin.ext
      omega
    · intro r _
      refine ⟨blockEquiv μ hμ ⟨i, r⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact blockEquiv_canon μ hμ i r
      · apply Fin.ext
        change (prefixSum μ i.val + r.val) - prefixSum μ i.val = r.val
        omega
  rw [hbij, Finset.card_fin]

def canonWord {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    WeightWord (d := d) μ :=
  ⟨canonWordFun μ hμ, canonWordFun_content μ hμ⟩

noncomputable def wordSigmaEquiv {d n : ℕ} (μ : Fin n → ℕ) (w : WeightWord (d := d) μ) :
    (Σ i : Fin n, {t : Fin d // w.1 t = i}) ≃ Fin d where
  toFun x := x.2.1
  invFun t := ⟨w.1 t, ⟨t, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨i, ⟨t, ht⟩⟩
    subst ht
    rfl
  right_inv _ := rfl

noncomputable def wordFiberEquiv {d n : ℕ} (μ : Fin n → ℕ) (w : WeightWord (d := d) μ)
    (i : Fin n) : {t : Fin d // w.1 t = i} ≃ Fin (μ i) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype, ← congrFun w.2 i]
    rfl)

lemma exists_perm_canonWord {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (w : WeightWord (d := d) μ) :
    ∃ τ : Equiv.Perm (Fin d), ∀ t : Fin d, canonWordFun μ hμ (τ t) = w.1 t := by
  let e : Equiv.Perm (Fin d) :=
    (wordSigmaEquiv μ w).symm.trans
      ((Equiv.sigmaCongrRight (wordFiberEquiv μ w)).trans (blockEquiv μ hμ))
  refine ⟨e, fun t => ?_⟩
  change canonWordFun μ hμ (blockEquiv μ hμ ⟨w.1 t, wordFiberEquiv μ w (w.1 t) ⟨t, rfl⟩⟩) = w.1 t
  exact blockEquiv_canon μ hμ (w.1 t) _

noncomputable def gayDualAct {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (s : PosPartStab μ →* WreathNormalizer μ hμ)
    (σ : PosPartStab μ) (α : YoungInvariantDual K lam μ hμ) :
    YoungInvariantDual K lam μ hμ :=
  ⟨{ toFun := fun x => α.1 (spechtAct K lam (s σ).1⁻¹ x)
     map_add' := fun x y => by
       have h : spechtAct K lam (s σ).1⁻¹ (x + y) =
           spechtAct K lam (s σ).1⁻¹ x + spechtAct K lam (s σ).1⁻¹ y :=
         Subtype.ext rfl
       rw [h, map_add]
     map_smul' := fun c x => by
       have h : spechtAct K lam (s σ).1⁻¹ (c • x) = c • spechtAct K lam (s σ).1⁻¹ x :=
         Subtype.ext rfl
       simp [h] },
   fun τ x => by
     have hconj : (s σ).1⁻¹ * τ.1 * (s σ).1 ∈ YoungSubgroup μ hμ := by
       intro t
       have hsinv := (s σ)⁻¹.2
       rcases hsinv with ⟨σ', hσ'⟩
       have hτ := τ.2
       have h1 := hσ' (τ.1 ((s σ).1 t))
       have h2 := hτ ((s σ).1 t)
       have h3 := hσ' ((s σ).1 t)
       change canonWordFun μ hμ ((s σ).1⁻¹ (τ.1 ((s σ).1 t))) = canonWordFun μ hμ t
       change canonWordFun μ hμ ((s σ).1⁻¹ (τ.1 ((s σ).1 t))) =
         σ'.1.1 (canonWordFun μ hμ (τ.1 ((s σ).1 t))) at h1
       change canonWordFun μ hμ ((s σ).1⁻¹ ((s σ).1 t)) =
         σ'.1.1 (canonWordFun μ hμ ((s σ).1 t)) at h3
       simp at h3
       rw [h1, h2, ← h3]
     have hstep : spechtAct K lam (s σ).1⁻¹ (spechtAct K lam τ.1 x) =
         spechtAct K lam ((s σ).1⁻¹ * τ.1 * (s σ).1) (spechtAct K lam (s σ).1⁻¹ x) := by
       apply Subtype.ext; funext ρ
       simp [spechtAct, leftRegAct, mul_assoc]
     change α.1 (spechtAct K lam (s σ).1⁻¹ (spechtAct K lam τ.1 x)) =
       α.1 (spechtAct K lam (s σ).1⁻¹ x)
     rw [hstep]
     exact α.2 ⟨_, hconj⟩ (spechtAct K lam (s σ).1⁻¹ x)⟩

lemma gayFrom_eq {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (α : YoungInvariantDual K lam μ hμ) (x : SpechtModule K lam)
    (w : WeightWord (d := d) μ) (τ : Equiv.Perm (Fin d))
    (hτ : ∀ t, canonWordFun μ hμ (τ t) = w.1 t) :
    α.1 (spechtAct K lam (Classical.choose (exists_perm_canonWord μ hμ w)) x) =
      α.1 (spechtAct K lam τ x) := by
  let τ₀ := Classical.choose (exists_perm_canonWord μ hμ w)
  have hτ₀ : ∀ t, canonWordFun μ hμ (τ₀ t) = w.1 t :=
    Classical.choose_spec (exists_perm_canonWord μ hμ w)
  have hy : τ₀ * τ⁻¹ ∈ YoungSubgroup μ hμ := by
    intro t
    change canonWordFun μ hμ (τ₀ (τ⁻¹ t)) = canonWordFun μ hμ t
    rw [hτ₀ (τ⁻¹ t), ← hτ (τ⁻¹ t)]
    simp
  have hmul : τ₀ = (τ₀ * τ⁻¹) * τ := by simp
  change α.1 (spechtAct K lam τ₀ x) = α.1 (spechtAct K lam τ x)
  conv_lhs => rw [hmul, spechtAct_mul]
  exact α.2 ⟨τ₀ * τ⁻¹, hy⟩ (spechtAct K lam τ x)

noncomputable def gayEquiv {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    EquivLinearEquiv (K := K)
      (weightSpacePosAct K (lam := lam) (μ := μ))
      (gayDualAct (K := K) lam μ hμ (wreathSection μ hμ)) where
  toLinearEquiv :=
    { toFun := fun φ =>
        ⟨{ toFun := fun x => (φ.1 x) (canonWord μ hμ)
           map_add' := fun x y => by simp [map_add]
           map_smul' := fun c x => by simp [map_smul] },
         fun τ x => by
           change (φ.1 (spechtAct K lam τ.1 x)) (canonWord μ hμ) = (φ.1 x) (canonWord μ hμ)
           rw [φ.2 τ.1 x]
           change (φ.1 x) ⟨canonWordFun μ hμ ∘ τ.1, _⟩ = (φ.1 x) (canonWord μ hμ)
           refine congrArg (φ.1 x) (Subtype.ext (funext fun t => τ.2 t))⟩
      invFun := fun α =>
        ⟨{ toFun := fun x w =>
             α.1 (spechtAct K lam (Classical.choose (exists_perm_canonWord μ hμ w)) x)
           map_add' := fun x y => by
             funext w
             change α.1 (spechtAct K lam _ (x + y)) = _
             rw [spechtAct_add, map_add]
             rfl
           map_smul' := fun c x => by
             funext w
             change α.1 (spechtAct K lam _ (c • x)) = _
             rw [spechtAct_smul, map_smul]
             rfl },
         fun ρ x => by
           funext w
           let τ := Classical.choose (exists_perm_canonWord μ hμ w)
           have hτ := Classical.choose_spec (exists_perm_canonWord μ hμ w)
           change α.1 (spechtAct K lam τ (spechtAct K lam ρ x)) =
             α.1 (spechtAct K lam (Classical.choose _) x)
           rw [← spechtAct_mul]
           refine (gayFrom_eq lam μ hμ α x _ (τ * ρ) fun t => ?_).symm
           change canonWordFun μ hμ (τ (ρ t)) = w.1 (ρ t)
           exact hτ (ρ t)⟩
      map_add' := fun _ _ => by apply Subtype.ext; apply LinearMap.ext; intro x; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; apply LinearMap.ext; intro x; rfl
      left_inv := fun φ => by
        apply Subtype.ext
        ext x w
        let τ := Classical.choose (exists_perm_canonWord μ hμ w)
        have hτ := Classical.choose_spec (exists_perm_canonWord μ hμ w)
        change (φ.1 (spechtAct K lam τ x)) (canonWord μ hμ) = (φ.1 x) w
        rw [φ.2 τ x]
        change (φ.1 x) ⟨canonWordFun μ hμ ∘ τ, _⟩ = (φ.1 x) w
        refine congrArg (φ.1 x) (Subtype.ext (funext fun t => hτ t))
      right_inv := fun α => by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change α.1 (spechtAct K lam (Classical.choose _) x) = α.1 x
        rw [gayFrom_eq lam μ hμ α x (canonWord μ hμ) 1 (fun _ => rfl), spechtAct_one] }
  map_act := fun σ φ => by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (tensorWAct K μ σ.1 (φ.1 x)) (canonWord μ hμ) =
      (φ.1 (spechtAct K lam (wreathSection μ hμ σ).1⁻¹ x)) (canonWord μ hμ)
    rw [φ.2 (wreathSection μ hμ σ).1⁻¹ x]
    dsimp [tensorWAct, tensorSdAct]
    refine congrArg (φ.1 x) (Subtype.ext (funext fun t => ?_))
    have hs := wreathSectionFun_spec μ hμ σ ((wreathSection μ hμ σ).1⁻¹ t)
    have hid : (wreathSection μ hμ σ).1 ((wreathSection μ hμ σ).1⁻¹ t) = t := by simp
    change canonWordFun μ hμ ((wreathSection μ hμ σ).1 ((wreathSection μ hμ σ).1⁻¹ t)) =
      σ.1.1 (canonWordFun μ hμ ((wreathSection μ hμ σ).1⁻¹ t)) at hs
    rw [hid] at hs
    exact (Equiv.Perm.inv_eq_iff_eq).2 hs

end Part5

section Part6

lemma wreath_decomp {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (η : WreathNormalizer μ hμ) :
    η.1 * (wreathSection μ hμ (wreathProj μ hμ η)).1⁻¹ ∈ YoungSubgroup μ hμ := by
  have h1 : (η * (wreathSection μ hμ (wreathProj μ hμ η))⁻¹).1 =
      η.1 * (wreathSection μ hμ (wreathProj μ hμ η)).1⁻¹ := rfl
  rw [← h1, ← wreathProj_eq_one_iff μ hμ, map_mul, map_inv, wreathProj_section, mul_inv_cancel]

lemma frobTo_aux {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    (α : YoungInvariantDual K lam μ hμ)
    (η : WreathNormalizer μ hμ) (τ : Equiv.Perm (Fin d)) (x : SpechtModule K lam) :
    α.1 (spechtAct K lam (η.1 * τ) x) =
      α.1 (spechtAct K lam (wreathSection μ hμ (wreathProj μ hμ η)).1 (spechtAct K lam τ x)) := by
  let τ_Y := η.1 * (wreathSection μ hμ (wreathProj μ hμ η)).1⁻¹
  have hτ_Y : τ_Y ∈ YoungSubgroup μ hμ := wreath_decomp μ hμ η
  have hmul : η.1 * τ = τ_Y * ((wreathSection μ hμ (wreathProj μ hμ η)).1 * τ) := by
    simp [τ_Y, mul_assoc]
  rw [hmul, spechtAct_mul, α.2 ⟨τ_Y, hτ_Y⟩, spechtAct_mul]

noncomputable def frobToFun {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U)
    (F : EquivLinearMap (K := K) R.act (gayDualAct (K := K) lam μ hμ (wreathSection μ hμ)))
    (x : SpechtModule K lam) :
    CoIndSpace d (WreathNormalizer μ hμ) K (U →ₗ[K] K) (dualInflRep (wreathProj μ hμ) R) :=
  ⟨fun τ =>
    { toFun := fun u => (F.toLinearMap u).1 (spechtAct K lam τ x)
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c u => by simp [map_smul] },
   fun η τ => by
     ext u
     change (F.toLinearMap u).1 (spechtAct K lam (η.1 * τ) x) =
       (F.toLinearMap (R.act (wreathProj μ hμ η)⁻¹ u)).1 (spechtAct K lam τ x)
     have hact := F.map_act (wreathProj μ hμ η)⁻¹ u
     have hact' := congrArg (fun (α : YoungInvariantDual K lam μ hμ) =>
       α.1 (spechtAct K lam τ x)) hact
     dsimp [gayDualAct] at hact'
     rw [hact']
     have hsec : ((wreathSection μ hμ (wreathProj μ hμ η)⁻¹).1 : Equiv.Perm (Fin d))⁻¹ =
         (wreathSection μ hμ (wreathProj μ hμ η)).1 := by
       change ((wreathSection μ hμ (wreathProj μ hμ η)⁻¹).1)⁻¹ = _
       rw [map_inv, Subgroup.coe_inv, inv_inv]
     rw [hsec]
     exact frobTo_aux lam μ hμ (F.toLinearMap u) η τ x⟩

noncomputable def frobTo {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U)
    (F : EquivLinearMap (K := K) R.act (gayDualAct (K := K) lam μ hμ (wreathSection μ hμ))) :
    EquivLinearMap (K := K) (spechtAct K lam)
      (coIndAct (R := dualInflRep (wreathProj μ hμ) R)) where
  toLinearMap :=
    { toFun := frobToFun lam μ hμ R F
      map_add' := fun x y => by
        apply Subtype.ext; funext τ; apply LinearMap.ext; intro u
        change (F.toLinearMap u).1 (spechtAct K lam τ (x + y)) =
          (F.toLinearMap u).1 (spechtAct K lam τ x) + (F.toLinearMap u).1 (spechtAct K lam τ y)
        rw [spechtAct_add, map_add]
      map_smul' := fun c x => by
        apply Subtype.ext; funext τ; apply LinearMap.ext; intro u
        change (F.toLinearMap u).1 (spechtAct K lam τ (c • x)) =
          c • (F.toLinearMap u).1 (spechtAct K lam τ x)
        rw [spechtAct_smul, map_smul] }
  map_act := fun ρ x => by
    apply Subtype.ext; funext τ; apply LinearMap.ext; intro u
    change (F.toLinearMap u).1 (spechtAct K lam τ (spechtAct K lam ρ x)) =
      (F.toLinearMap u).1 (spechtAct K lam (τ * ρ) x)
    rw [spechtAct_mul]

noncomputable def frobFrom {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U)
    (H : EquivLinearMap (K := K) (spechtAct K lam)
      (coIndAct (R := dualInflRep (wreathProj μ hμ) R))) :
    EquivLinearMap (K := K) R.act (gayDualAct (K := K) lam μ hμ (wreathSection μ hμ)) where
  toLinearMap :=
    { toFun := fun u =>
        ⟨{ toFun := fun x => ((H.toLinearMap x).1 1) u
           map_add' := fun x y => by simp [map_add]
           map_smul' := fun c x => by simp [map_smul] },
         fun τ x => by
           change ((H.toLinearMap (spechtAct K lam τ.1 x)).1 1) u = ((H.toLinearMap x).1 1) u
           rw [H.map_act τ.1 x]
           change ((H.toLinearMap x).1 (1 * τ.1)) u = ((H.toLinearMap x).1 1) u
           rw [one_mul, ← mul_one τ.1]
           have hτW : τ.1 ∈ WreathNormalizer μ hμ := ⟨1, fun t => τ.2 t⟩
           have hco := congrArg (fun (f : U →ₗ[K] K) => f u)
             ((H.toLinearMap x).2 ⟨τ.1, hτW⟩ 1)
           rw [hco]
           change ((H.toLinearMap x).1 1) (R.act (wreathProj μ hμ ⟨τ.1, hτW⟩)⁻¹ u) = _
           have hp : wreathProj μ hμ ⟨τ.1, hτW⟩ = 1 :=
             (wreathProj_eq_one_iff μ hμ ⟨τ.1, hτW⟩).2 τ.2
           rw [hp, inv_one, R.act_one]⟩
      map_add' := fun u v => by
        apply Subtype.ext; apply LinearMap.ext; intro x
        change ((H.toLinearMap x).1 1) (u + v) = _
        rw [map_add]
        rfl
      map_smul' := fun c u => by
        apply Subtype.ext; apply LinearMap.ext; intro x
        change ((H.toLinearMap x).1 1) (c • u) = _
        rw [map_smul]
        rfl }
  map_act := fun σ u => by
    apply Subtype.ext; apply LinearMap.ext; intro x
    change ((H.toLinearMap x).1 1) (R.act σ u) =
      ((H.toLinearMap (spechtAct K lam (wreathSection μ hμ σ).1⁻¹ x)).1 1) u
    rw [H.map_act (wreathSection μ hμ σ).1⁻¹ x]
    change ((H.toLinearMap x).1 1) (R.act σ u) =
      ((H.toLinearMap x).1 (1 * (wreathSection μ hμ σ).1⁻¹)) u
    have hs : (1 : Equiv.Perm (Fin d)) * (wreathSection μ hμ σ).1⁻¹ =
        (wreathSection μ hμ σ⁻¹).1 * 1 := by
      rw [one_mul, mul_one, map_inv]
      rfl
    rw [hs]
    have hco := congrArg (fun (f : U →ₗ[K] K) => f u)
      ((H.toLinearMap x).2 (wreathSection μ hμ σ⁻¹) 1)
    rw [hco]
    change ((H.toLinearMap x).1 1) (R.act σ u) =
      ((H.toLinearMap x).1 1) (R.act (wreathProj μ hμ (wreathSection μ hμ σ⁻¹))⁻¹ u)
    rw [wreathProj_section, inv_inv]

lemma equivLinearMap_ext {G K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {actM : G → M → M} {actN : G → N → N}
    {f g : EquivLinearMap (K := K) actM actN}
    (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f
  cases g
  cases h
  rfl

noncomputable def part6 {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d)
    {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U) :
    EquivLinearMap (K := K) R.act (weightSpacePosAct K (lam := lam) (μ := μ)) ≃
      EquivLinearMap (K := K) (spechtAct K lam)
        (coIndAct (R := dualInflRep (wreathProj μ hμ) R)) :=
  let e := gayEquiv (K := K) lam μ hμ
  let equiv1 : EquivLinearMap (K := K) R.act (weightSpacePosAct K (lam := lam) (μ := μ)) ≃
      EquivLinearMap (K := K) R.act (gayDualAct (K := K) lam μ hμ (wreathSection μ hμ)) :=
    { toFun := fun F =>
        { toLinearMap := e.toLinearEquiv.toLinearMap.comp F.toLinearMap
          map_act := fun σ u => by
            change e.toLinearEquiv (F.toLinearMap (R.act σ u)) = _
            rw [F.map_act σ u, e.map_act σ]
            rfl }
      invFun := fun G =>
        { toLinearMap := e.toLinearEquiv.symm.toLinearMap.comp G.toLinearMap
          map_act := fun σ u => by
            change e.toLinearEquiv.symm (G.toLinearMap (R.act σ u)) =
              weightSpacePosAct K σ (e.toLinearEquiv.symm (G.toLinearMap u))
            apply e.toLinearEquiv.injective
            rw [e.toLinearEquiv.apply_symm_apply, G.map_act σ u, e.map_act σ,
              e.toLinearEquiv.apply_symm_apply] }
      left_inv := fun F => by
        apply equivLinearMap_ext
        apply LinearMap.ext; intro u
        exact e.toLinearEquiv.symm_apply_apply (F.toLinearMap u)
      right_inv := fun G => by
        apply equivLinearMap_ext
        apply LinearMap.ext; intro u
        exact e.toLinearEquiv.apply_symm_apply (G.toLinearMap u) }
  let equiv2 : EquivLinearMap (K := K) R.act (gayDualAct (K := K) lam μ hμ (wreathSection μ hμ)) ≃
      EquivLinearMap (K := K) (spechtAct K lam)
        (coIndAct (R := dualInflRep (wreathProj μ hμ) R)) :=
    { toFun := frobTo lam μ hμ R
      invFun := frobFrom lam μ hμ R
      left_inv := fun F => by
        apply equivLinearMap_ext
        apply LinearMap.ext; intro u
        apply Subtype.ext; apply LinearMap.ext; intro x
        change (F.toLinearMap u).1 (spechtAct K lam 1 x) = (F.toLinearMap u).1 x
        rw [spechtAct_one]
      right_inv := fun H => by
        apply equivLinearMap_ext
        apply LinearMap.ext; intro x
        apply Subtype.ext; funext τ; ext u
        change ((H.toLinearMap (spechtAct K lam τ x)).1 1) u = ((H.toLinearMap x).1 τ) u
        rw [H.map_act τ x]
        change ((H.toLinearMap x).1 (1 * τ)) u = ((H.toLinearMap x).1 τ) u
        rw [one_mul] }
  equiv1.trans equiv2

end Part6

section Part7

def idWeightWord {d n : ℕ} (hdn : d ≤ n) : WeightWord (d := d) (oneWeight d n) :=
  ⟨fun t => ⟨t.val, Nat.lt_of_lt_of_le t.isLt hdn⟩, by
    funext i
    unfold wordContent oneWeight
    by_cases hi : i.val < d
    · simp only [hi, ↓reduceIte]
      have hset : (Finset.univ.filter fun t : Fin d =>
          (⟨t.val, Nat.lt_of_lt_of_le t.isLt hdn⟩ : Fin n) = i) = {⟨i.val, hi⟩} := by
        ext t
        simp [Fin.ext_iff]
      rw [hset, Finset.card_singleton]
    · simp only [hi, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ h
      have hlt : t.val < d := t.isLt
      have : t.val = i.val := congrArg Fin.val h
      omega⟩

lemma oneWord_lt {d n : ℕ} (w : WeightWord (d := d) (oneWeight d n)) (t : Fin d) :
    (w.1 t).val < d := by
  by_contra h
  have hpos : 0 < oneWeight d n (w.1 t) := by
    rw [← congrFun w.2 (w.1 t)]
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, rfl⟩⟩
  simp [oneWeight, h] at hpos

lemma oneWord_inj {d n : ℕ} (w : WeightWord (d := d) (oneWeight d n)) :
    Function.Injective (fun t : Fin d => (⟨(w.1 t).val, oneWord_lt w t⟩ : Fin d)) := by
  intro t₁ t₂ h
  dsimp only at h
  have hval : (w.1 t₁).val = (w.1 t₂).val := congrArg (fun z : Fin d => z.val) h
  have hw : w.1 t₁ = w.1 t₂ := Fin.ext hval
  have hcard : (Finset.univ.filter fun s : Fin d => w.1 s = w.1 t₁).card ≤ 1 := by
    rw [← wordContent, congrFun w.2 (w.1 t₁)]
    simp [oneWeight, oneWord_lt w t₁]
  exact Finset.card_le_one.1 hcard t₁
    (Finset.mem_filter.2 ⟨Finset.mem_univ t₁, rfl⟩)
    t₂
    (Finset.mem_filter.2 ⟨Finset.mem_univ t₂, hw.symm⟩)

noncomputable def permOfOneWord {d n : ℕ} (w : WeightWord (d := d) (oneWeight d n)) :
    Equiv.Perm (Fin d) :=
  Equiv.ofBijective (fun t : Fin d => (⟨(w.1 t).val, oneWord_lt w t⟩ : Fin d))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨oneWord_inj w, rfl⟩)

lemma permOfOneWord_id {d n : ℕ} (hdn : d ≤ n) :
    permOfOneWord (idWeightWord hdn) = 1 := by
  ext t
  rfl

lemma permOfOneWord_comp {d n : ℕ} (w : WeightWord (d := d) (oneWeight d n))
    (ρ : Equiv.Perm (Fin d)) (hcomp : wordContent (w.1 ∘ ρ) = oneWeight d n) :
    permOfOneWord (⟨w.1 ∘ ρ, hcomp⟩ : WeightWord (d := d) (oneWeight d n)) =
      permOfOneWord w * ρ := by
  ext t
  rfl

lemma idWeightWord_comp_perm {d n : ℕ} (hdn : d ≤ n)
    (w : WeightWord (d := d) (oneWeight d n)) :
    ∀ t : Fin d, (idWeightWord hdn).1 (permOfOneWord w t) = w.1 t := by
  intro t
  apply Fin.ext
  rfl

def embedPermWeightStab {d n : ℕ} (hdn : d ≤ n) (τ : Equiv.Perm (Fin d)) :
    WeightStab (oneWeight d n) :=
  ⟨{ toFun := fun i => if h : i.val < d then ⟨(τ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (τ ⟨i.val, h⟩).isLt hdn⟩ else i
     invFun := fun i => if h : i.val < d then ⟨(τ⁻¹ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (τ⁻¹ ⟨i.val, h⟩).isLt hdn⟩ else i
     left_inv := fun i => by by_cases h : i.val < d <;> simp [h]
     right_inv := fun i => by by_cases h : i.val < d <;> simp [h] },
   fun i => by by_cases h : i.val < d <;> simp [oneWeight, h]⟩

lemma part7 {K : Type*} [CommRing K] {d n : ℕ} (lam : Partition d) (hdn : d ≤ n) :
    Nonempty (EquivLinearEquiv (K := K)
      (fun τ : Equiv.Perm (Fin d) =>
        weightSpaceAct K (lam := lam) (μ := oneWeight d n) (embedPermWeightStab hdn τ))
      (spechtDualAct K lam)) := by
  refine ⟨{
    toLinearEquiv :=
      { toFun := fun φ =>
          { toFun := fun x => (φ.1 x) (idWeightWord hdn)
            map_add' := fun x y => by simp [map_add]
            map_smul' := fun c x => by simp [map_smul] }
        invFun := fun α =>
          ⟨{ toFun := fun x w => α (spechtAct K lam (permOfOneWord w) x)
             map_add' := fun x y => by
               funext w
               rw [spechtAct_add, map_add]
               rfl
             map_smul' := fun c x => by
               funext w
               rw [spechtAct_smul, map_smul]
               rfl },
           fun ρ x => by
             funext w
             change α (spechtAct K lam (permOfOneWord w) (spechtAct K lam ρ x)) =
               α (spechtAct K lam (permOfOneWord ⟨w.1 ∘ ρ, _⟩) x)
             rw [← spechtAct_mul]
             congr 2
             exact (permOfOneWord_comp w ρ _).symm⟩
        map_add' := fun _ _ => by ext x; rfl
        map_smul' := fun _ _ => by ext x; rfl
        left_inv := fun φ => by
          apply Subtype.ext
          ext x w
          change (φ.1 (spechtAct K lam (permOfOneWord w) x)) (idWeightWord hdn) = (φ.1 x) w
          rw [φ.2 (permOfOneWord w) x]
          change (φ.1 x) ⟨(idWeightWord hdn).1 ∘ permOfOneWord w, _⟩ = (φ.1 x) w
          refine congrArg (φ.1 x) (Subtype.ext (funext (idWeightWord_comp_perm hdn w)))
        right_inv := fun α => by
          ext x
          change α (spechtAct K lam (permOfOneWord (idWeightWord hdn)) x) = α x
          rw [permOfOneWord_id hdn, spechtAct_one] }
    map_act := fun τ φ => by
      apply LinearMap.ext
      intro x
      change (tensorWAct K (oneWeight d n) (embedPermWeightStab hdn τ) (φ.1 x)) (idWeightWord hdn) =
        (φ.1 (spechtAct K lam τ⁻¹ x)) (idWeightWord hdn)
      rw [φ.2 τ⁻¹ x]
      change (φ.1 x) ⟨fun t => ((embedPermWeightStab hdn τ).1 : Equiv.Perm (Fin n))⁻¹
        ((idWeightWord hdn).1 t), _⟩ = (φ.1 x) ⟨fun t => (idWeightWord hdn).1 (τ⁻¹ t), _⟩
      refine congrArg (φ.1 x) (Subtype.ext (funext fun t => ?_))
      change (((embedPermWeightStab hdn τ).1 : Equiv.Perm (Fin n))⁻¹
        ⟨t.val, Nat.lt_of_lt_of_le t.isLt hdn⟩) = ⟨(τ⁻¹ t).val, Nat.lt_of_lt_of_le (τ⁻¹ t).isLt hdn⟩
      have hact : (embedPermWeightStab hdn τ).1
          ⟨(τ⁻¹ t).val, Nat.lt_of_lt_of_le (τ⁻¹ t).isLt hdn⟩ =
          ⟨t.val, Nat.lt_of_lt_of_le t.isLt hdn⟩ := by
        apply Fin.ext
        simp [embedPermWeightStab, (τ⁻¹ t).isLt]
      exact (Equiv.Perm.inv_eq_iff_eq).2 hact.symm
  }⟩

end Part7

end OMA.P_mo_260441

theorem OMA.solution : type_of% @OMA.S_mo_260441.main := by
  intro K _ _ d n lam μ hμ
  refine ⟨OMA.P_mo_260441.part1 μ, OMA.P_mo_260441.part2 lam μ,
    fun m => OMA.P_mo_260441.part3 lam μ m, ?_, fun hdn => OMA.P_mo_260441.part7 lam hdn⟩
  refine ⟨OMA.P_mo_260441.wreathProj μ hμ, OMA.P_mo_260441.wreathSection μ hμ,
    OMA.P_mo_260441.wreathProj_surjective μ hμ,
    OMA.P_mo_260441.wreathProj_eq_one_iff μ hμ,
    OMA.P_mo_260441.wreathProj_section μ hμ,
    ⟨OMA.P_mo_260441.gayEquiv lam μ hμ⟩,
    fun {U} _ _ R => ⟨OMA.P_mo_260441.part6 lam μ hμ R⟩⟩
