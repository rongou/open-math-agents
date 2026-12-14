import OMAStatements.S_mo_288986

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-90076.lean#L843-L3954
namespace OMA.P_mo_90076

namespace Part4

open scoped commutatorElement

structure TruncAlg (n d : ℕ) : Type where
  val : {w : List (Fin n) // w.length ≤ d} → ℤ

namespace TruncAlg

instance (n d : ℕ) : CoeFun (TruncAlg n d) (fun _ => {w : List (Fin n) // w.length ≤ d} → ℤ) :=
  ⟨TruncAlg.val⟩

lemma ext {n d : ℕ} {a b : TruncAlg n d} (h : ∀ w, a w = b w) : a = b := by
  cases a; cases b; congr; funext w; exact h w

instance (n d : ℕ) : Add (TruncAlg n d) := ⟨fun a b => ⟨fun w => a w + b w⟩⟩
instance (n d : ℕ) : Zero (TruncAlg n d) := ⟨⟨fun _ => 0⟩⟩
instance (n d : ℕ) : Neg (TruncAlg n d) := ⟨fun a => ⟨fun w => -a w⟩⟩
instance (n d : ℕ) : Sub (TruncAlg n d) := ⟨fun a b => ⟨fun w => a w - b w⟩⟩

instance (n d : ℕ) : AddCommGroup (TruncAlg n d) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _

def mul {n d : ℕ} (a b : TruncAlg n d) : TruncAlg n d :=
  ⟨fun w => ∑ j : Fin (w.1.length + 1),
    a ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
    b ⟨w.1.drop j.1, le_trans (by simp) w.2⟩⟩

def one (n d : ℕ) : TruncAlg n d :=
  ⟨fun w => if w.1 = [] then 1 else 0⟩

instance (n d : ℕ) : One (TruncAlg n d) := ⟨one n d⟩
instance (n d : ℕ) : Mul (TruncAlg n d) := ⟨mul⟩

@[simp] lemma zero_apply {n d : ℕ} (w : {w : List (Fin n) // w.length ≤ d}) :
    (0 : TruncAlg n d) w = 0 := rfl

@[simp] lemma add_apply {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a + b) w = a w + b w := rfl

@[simp] lemma sub_apply {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a - b) w = a w - b w := rfl

@[simp] lemma neg_apply {n d : ℕ} (a : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (-a) w = -a w := rfl

lemma one_apply {n d : ℕ} (w : {w : List (Fin n) // w.length ≤ d}) :
    (1 : TruncAlg n d) w = if w.1 = [] then 1 else 0 := rfl

lemma mul_apply {n d : ℕ} (a b : TruncAlg n d) (w : {w : List (Fin n) // w.length ≤ d}) :
    (a * b) w = ∑ j : Fin (w.1.length + 1),
      a ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      b ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ := rfl

private lemma take_drop_sub {α : Type*} (l : List α) {i j : ℕ} (hij : i ≤ j) :
    (l.drop i).take (j - i) = (l.take j).drop i := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < j - i
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_drop,
      List.getElem?_take_of_lt (by omega)]
  · have h1 : ((l.drop i).take (j - i))[k]? = none :=
      List.getElem?_eq_none (le_trans (List.length_take_le _ _) (le_of_not_gt hk))
    have h2 : ((l.take j).drop i)[k]? = none := by
      rw [List.getElem?_drop]
      exact List.getElem?_eq_none (le_trans (List.length_take_le _ _) (by omega))
    rw [h1, h2]

private lemma mul_assoc_aux {n d : ℕ} (a b c : TruncAlg n d) :
    a * b * c = a * (b * c) := by
  apply ext; intro w
  rw [mul_apply, mul_apply]
  let L := w.1.length
  let F : Fin (L + 1) → Fin (L + 1) → ℤ := fun i j =>
    if i.1 ≤ j.1 then
      a ⟨w.1.take i.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      b ⟨(w.1.take j.1).drop i.1, le_trans (by simp) w.2⟩ *
      c ⟨w.1.drop j.1, le_trans (by simp) w.2⟩
    else 0
  have hL : ∑ j : Fin (L + 1), (a * b) ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      c ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ = ∑ j : Fin (L + 1), ∑ i : Fin (L + 1), F i j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_apply, Finset.sum_mul]
    have hlen_j : (w.1.take j.1).length = j.1 := List.length_take_of_le (by omega)
    rw [← Finset.sum_filter (p := fun i : Fin (L + 1) => i.1 ≤ j.1)]
    refine Finset.sum_bij (fun i _ => ⟨i.1, by have hi := i.2; dsimp only at hi; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := i.2; dsimp only at hi; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1, by dsimp only; omega⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      have hi : i.1 ≤ j.1 := by have h := i.2; dsimp only at h; omega
      congr 2; congr 1
      apply Subtype.ext; simp [List.take_take, Nat.min_eq_left hi]
  have hR : ∑ i : Fin (L + 1), a ⟨w.1.take i.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      (b * c) ⟨w.1.drop i.1, le_trans (by simp) w.2⟩ = ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), F i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply, Finset.mul_sum]
    have hlen_i : (w.1.drop i.1).length = L - i.1 := by simp [L]
    rw [← Finset.sum_filter (p := fun j : Fin (L + 1) => i.1 ≤ j.1)]
    refine Finset.sum_bij (fun k _ => ⟨i.1 + k.1, by have hk := k.2; dsimp only at hk; omega⟩) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro k₁ _ k₂ _ h
      have := Fin.mk.inj h; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - i.1, by dsimp only; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro k _
      rw [← mul_assoc]
      congr 1
      · congr 1; congr 1; apply Subtype.ext
        have := take_drop_sub w.1 (i := i.1) (j := i.1 + k.1) (by omega)
        simpa [Nat.add_sub_cancel_left] using this
      · congr 1; apply Subtype.ext; simp [List.drop_drop]
  rw [hL, hR, Finset.sum_comm]

instance (n d : ℕ) : Ring (TruncAlg n d) where
  mul_assoc := mul_assoc_aux
  one_mul a := by
    apply ext; intro w
    rw [mul_apply, Finset.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin (w.1.length + 1))]
    · simp [one_apply]
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      have hne : w.1.take j.1 ≠ [] := by
        intro h; have := congr_arg List.length h
        have hlt := Nat.le_of_lt_succ j.2
        rw [List.length_take_of_le hlt, List.length_nil] at this; omega
      simp [one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := by
    apply ext; intro w
    rw [mul_apply, Finset.sum_eq_single (⟨w.1.length, Nat.lt_succ_self _⟩ : Fin (w.1.length + 1))]
    · simp [one_apply]
    · intro j _ hj
      have hj_ne : j.1 ≠ w.1.length := fun h => hj (Fin.ext h)
      have hj_lt : j.1 < w.1.length := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) hj_ne
      have hne : w.1.drop j.1 ≠ [] := by
        intro h; have := congr_arg List.length h; simp at this; omega
      simp [one_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  left_distrib a b c := by
    apply ext; intro w; simp only [mul_apply, add_apply, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    apply ext; intro w; simp only [mul_apply, add_apply, add_mul, Finset.sum_add_distrib]
  zero_mul a := by apply ext; intro w; simp [mul_apply]
  mul_zero a := by apply ext; intro w; simp [mul_apply]

def InIdealPow {n d : ℕ} (m : ℕ) (a : TruncAlg n d) : Prop :=
  ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length < m → a w = 0

lemma inIdealPow_zero {n d : ℕ} (a : TruncAlg n d) : InIdealPow 0 a :=
  fun _ h => absurd h (Nat.not_lt_zero _)

lemma inIdealPow_mono {n d : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {a : TruncAlg n d}
    (ha : InIdealPow m₂ a) : InIdealPow m₁ a :=
  fun w hw => ha w (lt_of_lt_of_le hw h)

lemma inIdealPow_add {n d m : ℕ} {a b : TruncAlg n d}
    (ha : InIdealPow m a) (hb : InIdealPow m b) : InIdealPow m (a + b) :=
  fun w hw => by simp [ha w hw, hb w hw]

lemma inIdealPow_sub {n d m : ℕ} {a b : TruncAlg n d}
    (ha : InIdealPow m a) (hb : InIdealPow m b) : InIdealPow m (a - b) :=
  fun w hw => by simp [ha w hw, hb w hw]

lemma inIdealPow_neg {n d m : ℕ} {a : TruncAlg n d}
    (ha : InIdealPow m a) : InIdealPow m (-a) :=
  fun w hw => by simp [ha w hw]

lemma inIdealPow_mul {n d p q : ℕ} {a b : TruncAlg n d}
    (ha : InIdealPow p a) (hb : InIdealPow q b) : InIdealPow (p + q) (a * b) := by
  intro w hw
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.1 < p
  · rw [ha ⟨w.1.take j.1, _⟩ (by rw [List.length_take_of_le (Nat.le_of_lt_succ j.2)]; exact hj), zero_mul]
  · rw [hb ⟨w.1.drop j.1, _⟩ (by simp; omega), mul_zero]

lemma inIdealPow_pow {n d m : ℕ} {a : TruncAlg n d} (ha : InIdealPow m a) (r : ℕ) :
    InIdealPow (r * m) (a ^ r) := by
  induction r with
  | zero => simpa using inIdealPow_zero (1 : TruncAlg n d)
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact inIdealPow_mul ih ha

lemma inIdealPow_succ_eq_zero {n d : ℕ} {a : TruncAlg n d} (ha : InIdealPow (d + 1) a) : a = 0 := by
  apply ext; intro w
  exact ha w (Nat.lt_succ_of_le w.2)

def unitOfAug {n d : ℕ} (a : TruncAlg n d) (ha : InIdealPow 1 a) : (TruncAlg n d)ˣ where
  val := 1 + a
  inv := ∑ j ∈ Finset.range (d + 1), (-a) ^ j
  val_inv := by
    have hpow : (-a) ^ (d + 1) = 0 := by
      apply inIdealPow_succ_eq_zero
      simpa using inIdealPow_pow (inIdealPow_neg ha) (d + 1)
    have hgeom : ∀ k : ℕ, (1 - (-a)) * ∑ j ∈ Finset.range k, (-a) ^ j = 1 - (-a) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
        abel
    have h := hgeom (d + 1)
    rw [sub_neg_eq_add, hpow, sub_zero] at h
    exact h
  inv_val := by
    have hpow : (-a) ^ (d + 1) = 0 := by
      apply inIdealPow_succ_eq_zero
      simpa using inIdealPow_pow (inIdealPow_neg ha) (d + 1)
    have hgeom : ∀ k : ℕ, (∑ j ∈ Finset.range k, (-a) ^ j) * (1 - (-a)) = 1 - (-a) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, pow_succ]
        abel
    have h := hgeom (d + 1)
    rw [sub_neg_eq_add, hpow, sub_zero] at h
    exact h

def gen {n d : ℕ} (i : Fin n) : TruncAlg n d :=
  ⟨fun w => if w.1 = [i] then 1 else 0⟩

lemma gen_inIdealPow {n d : ℕ} (i : Fin n) : InIdealPow 1 (gen (d := d) i) := by
  intro w hw
  have hnil : w.1 = [] := List.length_eq_zero_iff.mp (by omega)
  change (if w.1 = [i] then (1 : ℤ) else 0) = 0
  simp [hnil]

def magnus (n d : ℕ) : FreeGroup (Fin n) →* (TruncAlg n d)ˣ :=
  FreeGroup.lift fun i => unitOfAug (gen i) (gen_inIdealPow i)

def restrict {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : TruncAlg n d₂ →+* TruncAlg n d₁ where
  toFun a := ⟨fun w => a ⟨w.1, le_trans w.2 h⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma magnus_restrict {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (g : FreeGroup (Fin n))
    (w : {w : List (Fin n) // w.length ≤ d₁}) :
    ((magnus n d₁ g : TruncAlg n d₁) w) = (magnus n d₂ g : TruncAlg n d₂) ⟨w.1, le_trans w.2 h⟩ := by
  have hhom : (Units.map (restrict h).toMonoidHom).comp (magnus n d₂) = magnus n d₁ := by
    apply FreeGroup.ext_hom
    intro i
    apply Units.ext
    apply ext; intro w'
    simp [magnus, unitOfAug, restrict, gen, one_apply]; rfl
  have h1 := congr_arg (fun f => ((f g : (TruncAlg n d₁)ˣ) : TruncAlg n d₁) w) hhom
  exact h1.symm

lemma unit_inv_aug {n d : ℕ} (u : (TruncAlg n d)ˣ)
    (hu : InIdealPow 1 ((u : TruncAlg n d) - 1)) :
    InIdealPow 1 (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
  intro w hw
  have hnil : w.1 = [] := List.length_eq_zero_iff.mp (by omega)
  have h1 := congr_arg (fun a : TruncAlg n d => a w) (Units.mul_inv u)
  rw [mul_apply] at h1
  have hsum : ∑ j : Fin (w.1.length + 1),
      (u : TruncAlg n d) ⟨w.1.take j.1, le_trans (List.length_take_le' _ _) w.2⟩ *
      ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) ⟨w.1.drop j.1, le_trans (by simp) w.2⟩ =
      (u : TruncAlg n d) w * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) w := by
    rw [Finset.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin (w.1.length + 1))]
    · congr 1
      congr 1; apply Subtype.ext; simp [hnil]
    · intro j _ hj; exfalso; apply hj; apply Fin.ext
      have := j.2; simp [hnil] at this; omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, one_apply, if_pos hnil] at h1
  have hu1 : (u : TruncAlg n d) w = 1 := by
    have := hu w hw; simp [one_apply, hnil] at this; linarith
  rw [hu1, one_mul] at h1
  simp [one_apply, hnil, h1]

lemma magnus_aug (n d : ℕ) (g : FreeGroup (Fin n)) :
    InIdealPow 1 ((magnus n d g : TruncAlg n d) - 1) := by
  let S : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {x | InIdealPow 1 ((magnus n d x : TruncAlg n d) - 1)}
      one_mem' := by simp [InIdealPow]
      mul_mem' := fun {a b} ha hb => by
        change InIdealPow 1 ((magnus n d (a * b) : TruncAlg n d) - 1)
        have h : (magnus n d (a * b) : TruncAlg n d) - 1 =
            ((magnus n d a : TruncAlg n d) - 1) + ((magnus n d b : TruncAlg n d) - 1) +
            ((magnus n d a : TruncAlg n d) - 1) * ((magnus n d b : TruncAlg n d) - 1) := by
          rw [map_mul, Units.val_mul]; noncomm_ring
        rw [h]
        exact inIdealPow_add (inIdealPow_add ha hb) (inIdealPow_mono (by omega) (inIdealPow_mul ha hb))
      inv_mem' := fun {a} ha => by
        change InIdealPow 1 ((magnus n d a⁻¹ : TruncAlg n d) - 1)
        rw [map_inv]; exact unit_inv_aug (magnus n d a) ha }
  have hof : ∀ i : Fin n, FreeGroup.of i ∈ S := fun i => by
    change InIdealPow 1 ((magnus n d (FreeGroup.of i) : TruncAlg n d) - 1)
    have hval : (magnus n d (FreeGroup.of i) : TruncAlg n d) = 1 + gen i := by
      simp [magnus, unitOfAug]
    rw [hval, add_sub_cancel_left]
    exact gen_inIdealPow i
  have htop : S = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => exact S.one_mem
    | of i => exact hof i
    | inv_of i => exact S.inv_mem (hof i)
    | mul x y hx hy => exact S.mul_mem hx hy
  have : g ∈ S := by rw [htop]; trivial
  exact this

lemma mul_sub_one_lead {n d m : ℕ} (hm : 1 ≤ m) {u v : (TruncAlg n d)ˣ}
    (hu : InIdealPow m ((u : TruncAlg n d) - 1))
    (hv : InIdealPow m ((v : TruncAlg n d) - 1)) :
    InIdealPow m (((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = m →
      (((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w =
        ((u : TruncAlg n d) - 1) w + ((v : TruncAlg n d) - 1) w := by
  have hid : ((u * v : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      ((u : TruncAlg n d) - 1) + ((v : TruncAlg n d) - 1) +
      ((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) := by
    rw [Units.val_mul]; noncomm_ring
  have hprod : InIdealPow (m + m) (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1)) :=
    inIdealPow_mul hu hv
  constructor
  · rw [hid]
    exact inIdealPow_add (inIdealPow_add hu hv) (inIdealPow_mono (by omega) hprod)
  · intro w hw
    rw [hid, add_apply, add_apply, hprod w (by omega), add_zero]

lemma inv_sub_one_lead {n d m : ℕ} (hm : 1 ≤ m) {u : (TruncAlg n d)ˣ}
    (hu : InIdealPow m ((u : TruncAlg n d) - 1)) :
    InIdealPow m (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = m →
      (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w = -((u : TruncAlg n d) - 1) w := by
  have haug : InIdealPow 1 (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) :=
    unit_inv_aug u (inIdealPow_mono hm hu)
  have hid : ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      -(((u : TruncAlg n d) - 1) * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) := by
    rw [sub_mul, one_mul, Units.mul_inv]; abel
  have h1 : InIdealPow m (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hid]
    apply inIdealPow_neg
    simpa using inIdealPow_mul hu (inIdealPow_zero _)
  have hid2 : ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      -((u : TruncAlg n d) - 1) -
      ((u : TruncAlg n d) - 1) * (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [mul_sub, mul_one, sub_mul, one_mul, Units.mul_inv]; abel
  refine ⟨h1, fun w hw => ?_⟩
  rw [hid2, sub_apply, neg_apply, inIdealPow_mul hu haug w (by omega), sub_zero]

lemma comm_sub_one_lead {n d a b : ℕ} (ha_pos : 1 ≤ a) (hb_pos : 1 ≤ b)
    {u v : (TruncAlg n d)ˣ}
    (hu : InIdealPow a ((u : TruncAlg n d) - 1))
    (hv : InIdealPow b ((v : TruncAlg n d) - 1)) :
    InIdealPow (a + b) (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) ∧
    ∀ w : {w : List (Fin n) // w.length ≤ d}, w.1.length = a + b →
      (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) w =
        (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
         ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) w := by
  have hcomm_id : ((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) *
      (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) := by
    rw [commutatorElement_def]
    simp only [Units.val_mul]
    have hvu : (v : TruncAlg n d) * (u : TruncAlg n d) *
        (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) = 1 := by
      calc (v : TruncAlg n d) * (u : TruncAlg n d) *
              (((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d))
          = (v : TruncAlg n d) * ((u : TruncAlg n d) * ((u⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d)) *
              ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) := by noncomm_ring
        _ = (v : TruncAlg n d) * 1 * ((v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) := by rw [Units.mul_inv]
        _ = 1 := by rw [mul_one, Units.mul_inv]
    have hbr_eq : ((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
        ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1) =
        (u : TruncAlg n d) * (v : TruncAlg n d) - (v : TruncAlg n d) * (u : TruncAlg n d) := by
      noncomm_ring
    rw [hbr_eq, sub_mul, hvu]
    noncomm_ring
  have hbr : InIdealPow (a + b) (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
      ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) := by
    refine inIdealPow_sub (inIdealPow_mul hu hv) ?_
    rw [add_comm]
    exact inIdealPow_mul hv hu
  have h1 : InIdealPow (a + b) (((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hcomm_id]
    simpa using inIdealPow_mul hbr (inIdealPow_zero _)
  have huinv := (inv_sub_one_lead ha_pos hu).1
  have hvinv := (inv_sub_one_lead hb_pos hv).1
  have huvinv : InIdealPow 1 (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) :=
    (mul_sub_one_lead (m := 1) le_rfl (inIdealPow_mono ha_pos huinv) (inIdealPow_mono hb_pos hvinv)).1
  have hcomm_id2 : ((⁅u, v⁆ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1 =
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) +
      (((u : TruncAlg n d) - 1) * ((v : TruncAlg n d) - 1) -
       ((v : TruncAlg n d) - 1) * ((u : TruncAlg n d) - 1)) *
      (((u⁻¹ * v⁻¹ : (TruncAlg n d)ˣ) : TruncAlg n d) - 1) := by
    rw [hcomm_id]; noncomm_ring
  refine ⟨h1, fun w hw => ?_⟩
  rw [hcomm_id2, add_apply, inIdealPow_mul hbr huvinv w (by omega), add_zero]

end TruncAlg

def gamma (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | m + 1 => (⊤ : Subgroup G).lowerCentralSeries m

lemma gamma_succ {G : Type*} [Group G] (m : ℕ) (hm : 1 ≤ m) :
    gamma G (m + 1) = ⁅gamma G m, (⊤ : Subgroup G)⁆ := by
  cases m with
  | zero => omega
  | succ m' => rfl

instance gamma_normal (G : Type*) [Group G] (m : ℕ) : (gamma G m).Normal := by
  cases m with
  | zero => change (⊤ : Subgroup G).Normal; infer_instance
  | succ m' => change ((⊤ : Subgroup G).lowerCentralSeries m').Normal; infer_instance

lemma magnus_gamma_inIdealPow (n d : ℕ) : ∀ m ≥ 1, ∀ g ∈ gamma (FreeGroup (Fin n)) m,
    TruncAlg.InIdealPow m ((TruncAlg.magnus n d g : TruncAlg n d) - 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm0 : m' = 0
    · subst hm0; intro g _; exact TruncAlg.magnus_aug n d g
    · have hm' : 1 ≤ m' := by omega
      intro g hg
      rw [gamma_succ m' hm'] at hg
      have hle : ⁅gamma (FreeGroup (Fin n)) m', (⊤ : Subgroup (FreeGroup (Fin n)))⁆ ≤
          { carrier := {x | TruncAlg.InIdealPow (m' + 1) ((TruncAlg.magnus n d x : TruncAlg n d) - 1)}
            one_mem' := by simp [TruncAlg.InIdealPow]
            mul_mem' := fun {a b} ha hb => by
              have := (TruncAlg.mul_sub_one_lead (by omega) ha hb).1
              rwa [← map_mul] at this
            inv_mem' := fun {a} ha => by
              have := (TruncAlg.inv_sub_one_lead (by omega) ha).1
              rwa [← map_inv] at this : Subgroup (FreeGroup (Fin n)) } := by
        rw [Subgroup.commutator_le]
        intro a ha b _
        have h1 := ih hm' a ha
        have h2 := TruncAlg.magnus_aug n d b
        have h3 := (TruncAlg.comm_sub_one_lead hm' le_rfl h1 h2).1
        rwa [← map_commutatorElement] at h3
      exact hle hg

end Part4
end OMA.P_mo_90076

open CategoryTheory HomologicalComplex

namespace OMA.Mo288986

open CategoryTheory.Limits

section FilteredExactness

variable {R : Type*} [Ring R]
variable {L M N QL QM QN : Type*}
variable [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] [AddCommGroup QL] [Module R QL]
variable [AddCommGroup QM] [Module R QM] [AddCommGroup QN] [Module R QN]

-- Project a cycle to the quotient complex, lift a filling there, and then
-- fill the resulting cycle in the kernel by descending through its filtration.
theorem exact_of_quotient_and_filtered_kernel
    (d : L →ₗ[R] M) (e : M →ₗ[R] N) (he : e.comp d = 0)
    (qd : QL →ₗ[R] QM) (qe : QM →ₗ[R] QN) (hq : Function.Exact qd qe)
    (πL : L →ₗ[R] QL) (πM : M →ₗ[R] QM) (πN : N →ₗ[R] QN)
    (hsurj : Function.Surjective πL) (hd : πM.comp d = qd.comp πL)
    (he' : πN.comp e = qe.comp πM) (F : ℕ → Submodule R M) (m : ℕ)
    (hbot : F 0 = ⊥) (htop : LinearMap.ker πM ≤ F m)
    (hstep : ∀ p < m, ∀ x ∈ F (p + 1), e x = 0 → πM x = 0 →
      ∃ y, πL y = 0 ∧ x - d y ∈ F p) : Function.Exact d e := by
  have hde (y : L) : e (d y) = 0 := LinearMap.congr_fun he y
  have hπd (y : L) : πM (d y) = qd (πL y) := LinearMap.congr_fun hd y
  have hπe (x : M) : πN (e x) = qe (πM x) := LinearMap.congr_fun he' x
  have fill : ∀ p ≤ m, ∀ x ∈ F p, e x = 0 → πM x = 0 → ∃ y, d y = x := by
    intro p
    induction p with
    | zero =>
      intro _ x hx _ _
      rw [hbot, Submodule.mem_bot] at hx
      exact ⟨0, (map_zero d).trans hx.symm⟩
    | succ p ih =>
      intro hp x hx hex hπx
      obtain ⟨y, hπy, hy⟩ := hstep p hp x hx hex hπx
      have hh₁ : e (x - d y) = 0 := by rw [map_sub, hex, hde, sub_zero]
      have hh₂ : πM (x - d y) = 0 := by rw [map_sub, hπx, hπd, hπy, map_zero, sub_zero]
      obtain ⟨z, hz⟩ := ih (Nat.le_of_lt hp) _ hy hh₁ hh₂
      exact ⟨z + y, by rw [map_add, hz, sub_add_cancel]⟩
  intro x
  constructor
  · intro hx
    have hxq : qe (πM x) = 0 := by rw [← hπe, hx, map_zero]
    obtain ⟨a, ha⟩ := (hq (πM x)).mp hxq
    obtain ⟨y, hy⟩ := hsurj a
    have hker : πM (x - d y) = 0 := by rw [map_sub, hπd, hy, ha, sub_self]
    obtain ⟨z, hz⟩ := fill m le_rfl _ (htop hker)
      (by rw [map_sub, hx, hde, sub_zero]) hker
    exact ⟨z + y, by rw [map_add, hz, sub_add_cancel]⟩
  · rintro ⟨y, rfl⟩
    exact hde y

variable {BL BM BN : Type*} [AddCommGroup BL] [Module R BL]
variable [AddCommGroup BM] [Module R BM] [AddCommGroup BN] [Module R BN]

-- Use the differential on one block of the associated graded complex to
-- lower a cycle by one step. The lifts are restricted to the quotient kernel.
end FilteredExactness

section CubicalChains

open Finsupp

section FinitelySupportedExactness

variable {R : Type*} [Ring R] {I A B C : Type*}
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
variable [AddCommGroup C] [Module R C]

theorem exact_finsupp_mapRange (d : A →ₗ[R] B) (e : B →ₗ[R] C)
    (hex : Function.Exact d e) :
    Function.Exact (mapRange.linearMap (α := I) d) (mapRange.linearMap (α := I) e) := by
  classical
  intro x
  constructor
  · intro hx
    have h (i : I) : e (x i) = 0 := by
      simpa using congrArg (fun z : I →₀ C => z i) hx
    choose y hy using fun i => (hex (x i)).mp (h i)
    refine ⟨∑ i ∈ x.support, single i (y i), ?_⟩
    ext i
    by_cases hi : i ∈ x.support
    · rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simpa using hy i
      · intro j _ hj
        simp [hj]
      · exact fun hn => False.elim (hn hi)
    · have hxi : x i = 0 := notMem_support_iff.mp hi
      rw [hxi, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  · rintro ⟨y, rfl⟩
    ext i
    change e (d (y i)) = 0
    exact (hex _).mpr ⟨_, rfl⟩

theorem surjective_finsupp_mapRange (d : A →ₗ[R] B) (hs : Function.Surjective d) :
    Function.Surjective (mapRange.linearMap (α := I) d) :=
  Finsupp.mapRange_surjective d d.map_zero hs

end FinitelySupportedExactness

section IntegralLine

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

noncomputable def lineTranslate : (ℤ →₀ A) ≃ₗ[ℤ] ℤ →₀ A :=
  Finsupp.domLCongr (Equiv.addRight (1 : ℤ))

noncomputable def lineDifference : (ℤ →₀ A) →ₗ[ℤ] ℤ →₀ A :=
  lineTranslate.toLinearMap - LinearMap.id

noncomputable def lineSum : (ℤ →₀ A) →ₗ[ℤ] A :=
  Finsupp.lsum ℤ (fun _ => LinearMap.id)

theorem lineDifference_single (i : ℤ) (a : A) :
    lineDifference (single i a) = single (i + 1) a - single i a := by
  simp [lineDifference, lineTranslate]

theorem lineSum_single (i : ℤ) (a : A) : lineSum (single i a) = a := by
  simp [lineSum]

theorem lineDifference_natural (f : A →ₗ[ℤ] B) (x : ℤ →₀ A) :
    Finsupp.mapRange.linearMap f (lineDifference x) =
      lineDifference (Finsupp.mapRange.linearMap f x) := by
  change ((Finsupp.mapRange.linearMap f).comp lineDifference) x =
    (lineDifference.comp (Finsupp.mapRange.linearMap f)) x
  congr 1
  apply Finsupp.lhom_ext
  intro i a
  have hs (j : ℤ) : Finsupp.mapRange.linearMap f (single j a) = single j (f a) :=
    Finsupp.mapRange_single (hf := f.map_zero)
  simp only [LinearMap.comp_apply, lineDifference_single, map_sub, hs]

theorem lineDifference_injective : Function.Injective (lineDifference (A := A)) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hn
  have hs : x.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hn (Finsupp.support_eq_empty.mp h))
  let j := x.support.max' hs
  have hmem : j ∈ x.support := Finset.max'_mem _ _
  have hj : x (j + 1) = 0 := Finsupp.notMem_support_iff.mp fun h => by
    have hle := Finset.le_max' _ _ h
    change j + 1 ≤ j at hle
    omega
  have hzero := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (j + 1)
  change lineTranslate x (j + 1) - x (j + 1) = 0 at hzero
  have htr : lineTranslate x (j + 1) = x j := by simp [lineTranslate]
  rw [htr, hj, sub_zero] at hzero
  exact Finsupp.mem_support_iff.mp hmem hzero

private noncomputable def linePath (i : ℤ) (a : A) : ℤ →₀ A :=
  if 0 ≤ i then ∑ k ∈ Finset.Ico 0 i, single k a else
    -(∑ k ∈ Finset.Ico i 0, single k a)

private theorem lineDifference_interval (l u : ℤ) (h : l ≤ u) (a : A) :
    lineDifference (∑ k ∈ Finset.Ico l u, single k a) = single u a - single l a := by
  obtain ⟨n, hn⟩ := Int.le.dest h
  subst u
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep (z : ℤ) (hz : l ≤ z) : insert z (Finset.Ico l z) = Finset.Ico l (z + 1) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [Int.natCast_succ, ← add_assoc, ← hstep _ (by omega),
      Finset.sum_insert (by simp), map_add, ih, lineDifference_single]
    abel

private theorem lineDifference_linePath (i : ℤ) (a : A) :
    lineDifference (linePath i a) = single i a - single 0 a := by
  unfold linePath
  split_ifs with h
  · exact lineDifference_interval 0 i h a
  · rw [map_neg, lineDifference_interval i 0 (by omega), neg_sub]

theorem exact_lineDifference_lineSum : Function.Exact (lineDifference (A := A)) lineSum := by
  have hsum : lineSum.comp (lineDifference (A := A)) = 0 := by
    apply Finsupp.lhom_ext
    intro i a
    simp [lineDifference_single, lineSum_single]
  intro x
  constructor
  · intro hx
    have hpath (z : ℤ →₀ A) :
        ∃ y, lineDifference y = z - single 0 (lineSum z) := by
      classical
      induction z using Finsupp.induction with
      | zero => exact ⟨0, by simp⟩
      | single_add i a z _ _ ih =>
        obtain ⟨y, hy⟩ := ih
        use linePath i a + y
        rw [map_add, lineDifference_linePath, hy, map_add, lineSum_single, single_add]
        abel
    obtain ⟨y, hy⟩ := hpath x
    exact ⟨y, by simpa [hx] using hy⟩
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun hsum y

end IntegralLine

section AddingAxis

private abbrev Line (A : Type*) [AddCommGroup A] := ℤ →₀ A

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

private noncomputable abbrev alongLine (d : A →ₗ[ℤ] B) : Line A →ₗ[ℤ] Line B :=
  Finsupp.mapRange.linearMap d

private noncomputable def lineConeFirst (d : A →ₗ[ℤ] B) : Line A × Line B →ₗ[ℤ] Line B :=
  (alongLine d).comp (LinearMap.fst _ _ _) + lineDifference.comp (LinearMap.snd _ _ _)

private noncomputable def lineCone (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) :
    Line A × Line B →ₗ[ℤ] Line B × Line C :=
  (lineConeFirst d).prod (-(alongLine e).comp (LinearMap.snd _ _ _))

@[simp] private theorem lineConeFirst_apply (d : A →ₗ[ℤ] B) (x : Line A × Line B) :
    lineConeFirst d x = alongLine d x.1 + lineDifference x.2 := rfl

@[simp] private theorem lineCone_apply (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (x : Line A × Line B) :
    lineCone d e x = (alongLine d x.1 + lineDifference x.2, -alongLine e x.2) := rfl

private theorem fill_lineCone (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (hde : Function.Exact d e)
    {x : Line B} {y : Line C} (h : alongLine e x + lineDifference y = 0) {v : Line B}
    (hv : alongLine e v = -y) : ∃ u, lineCone d e (u, v) = (x, y) := by
  have hvx : alongLine e (x - lineDifference v) = 0 := by
    rw [map_sub, lineDifference_natural, hv, map_neg, sub_neg_eq_add, h]
  obtain ⟨u, hu⟩ := (exact_finsupp_mapRange d e hde (x - lineDifference v)).mp hvx
  exact ⟨u, by simp only [lineCone_apply, hu, sub_add_cancel, hv, neg_neg]⟩

private theorem lineCone_exact (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (f : C →ₗ[ℤ] D)
    (hde : Function.Exact d e) (hef : Function.Exact e f) :
    Function.Exact (lineCone d e) (lineCone e f) := by
  have hde' := exact_finsupp_mapRange (I := ℤ) d e hde
  have hef' := exact_finsupp_mapRange (I := ℤ) e f hef
  rintro ⟨x, y⟩
  constructor
  · intro h
    simp only [lineCone_apply, Prod.mk_eq_zero, neg_eq_zero] at h
    obtain ⟨v, hv⟩ := (hef' (-y)).mp (by rw [map_neg, h.2, neg_zero])
    obtain ⟨u, hu⟩ := fill_lineCone d e hde h.1 hv
    exact ⟨(u, v), hu⟩
  · rintro ⟨⟨u, v⟩, h⟩
    have h₁ : alongLine e (alongLine d u) = 0 := (hde' _).mpr ⟨u, rfl⟩
    have h₂ : alongLine f (alongLine e v) = 0 := (hef' _).mpr ⟨v, rfl⟩
    rw [← h]
    simp only [lineCone_apply, map_add, h₁, zero_add, lineDifference_natural, map_neg, h₂,
      add_neg_cancel, neg_zero, Prod.zero_eq_mk]

private theorem lineCone_exact_one (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (ε : C →ₗ[ℤ] ℤ)
    (hde : Function.Exact d e) (heε : Function.Exact e ε) :
    Function.Exact (lineCone d e) (lineConeFirst e) := by
  have hde' := exact_finsupp_mapRange (I := ℤ) d e hde
  have heε' := exact_finsupp_mapRange (I := ℤ) e ε heε
  rintro ⟨x, y⟩
  constructor
  · intro h
    change alongLine e x + lineDifference y = 0 at h
    have hz : alongLine ε (alongLine e x) = 0 := (heε' _).mpr ⟨x, rfl⟩
    have hy := congrArg (alongLine ε) h
    rw [map_add, hz, zero_add, lineDifference_natural, map_zero] at hy
    have hεy : alongLine ε y = 0 := lineDifference_injective (hy.trans (map_zero _).symm)
    obtain ⟨v, hv⟩ := (heε' (-y)).mp (by rw [map_neg, hεy, neg_zero])
    obtain ⟨u, hu⟩ := fill_lineCone d e hde h hv
    exact ⟨(u, v), hu⟩
  · rintro ⟨⟨u, v⟩, h⟩
    have hz : alongLine e (alongLine d u) = 0 := (hde' _).mpr ⟨u, rfl⟩
    rw [← h]
    simp only [lineCone_apply, lineConeFirst_apply, map_add, hz, zero_add, lineDifference_natural,
      map_neg, add_neg_cancel]

private noncomputable def lineAugmentation (ε : B →ₗ[ℤ] ℤ) : Line B →ₗ[ℤ] ℤ :=
  lineSum.comp (alongLine ε)

private theorem lineCone_exact_zero (d : A →ₗ[ℤ] B) (ε : B →ₗ[ℤ] ℤ)
    (hex : Function.Exact d ε) (hs : Function.Surjective ε) :
    Function.Exact (lineConeFirst d) (lineAugmentation ε) := by
  have he := exact_finsupp_mapRange (I := ℤ) d ε hex
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := (exact_lineDifference_lineSum (alongLine ε x)).mp hx
    obtain ⟨y, hy⟩ := surjective_finsupp_mapRange (I := ℤ) ε hs w
    have hε : alongLine ε (x - lineDifference y) = 0 := by
      rw [map_sub, lineDifference_natural, hy, hw, sub_self]
    obtain ⟨u, hu⟩ := (he _).mp hε
    exact ⟨(u, y), by simp only [lineConeFirst_apply, hu, sub_add_cancel]⟩
  · rintro ⟨⟨u, v⟩, rfl⟩
    have hz : alongLine ε (alongLine d u) = 0 := (he _).mpr ⟨u, rfl⟩
    change lineSum (alongLine ε (alongLine d u + lineDifference v)) = 0
    rw [map_add, hz, zero_add, lineDifference_natural]
    exact (exact_lineDifference_lineSum _).mpr ⟨_, rfl⟩

end AddingAxis

section CubicalResolution

structure ExactIntResolution where
  term : ℕ → AddCommGrpCat
  differential (n : ℕ) : term (n + 1) →ₗ[ℤ] term n
  augmentation : term 0 →ₗ[ℤ] ℤ
  exact_differential (n : ℕ) : Function.Exact (differential (n + 1)) (differential n)
  exact_augmentation : Function.Exact (differential 0) augmentation
  surjective_augmentation : Function.Surjective augmentation

private noncomputable def cubeBase : ℕ → AddCommGrpCat
  | 0 => AddCommGrpCat.of ℤ
  | _ + 1 => AddCommGrpCat.of (Fin 0 →₀ ℤ)

private noncomputable def pointResolution : ExactIntResolution where
  term := cubeBase
  differential _ := 0
  augmentation := LinearMap.id
  exact_differential _ x := by
    constructor
    · intro _
      exact ⟨0, Subsingleton.elim _ (show (Fin 0 →₀ ℤ) from x)⟩
    · intro _
      rfl
  exact_augmentation x := by
    constructor
    · intro hx
      exact ⟨0, hx.symm⟩
    · rintro ⟨y, rfl⟩
      rfl
  surjective_augmentation := Function.surjective_id

private noncomputable def axisTerm (Q : ExactIntResolution) : ℕ → AddCommGrpCat
  | 0 => AddCommGrpCat.of (Line (Q.term 0))
  | n + 1 => AddCommGrpCat.of (Line (Q.term (n + 1)) × Line (Q.term n))

private noncomputable def axisDifferential (Q : ExactIntResolution) :
    ∀ n, axisTerm Q (n + 1) →ₗ[ℤ] axisTerm Q n
  | 0 => lineConeFirst (Q.differential 0)
  | n + 1 => lineCone (Q.differential (n + 1)) (Q.differential n)

private noncomputable def addAxis (Q : ExactIntResolution) : ExactIntResolution where
  term := axisTerm Q
  differential := axisDifferential Q
  augmentation := lineAugmentation Q.augmentation
  exact_differential
    | 0 => lineCone_exact_one _ _ _ (Q.exact_differential 0) Q.exact_augmentation
    | n + 1 => lineCone_exact _ _ _ (Q.exact_differential (n + 1)) (Q.exact_differential n)
  exact_augmentation := lineCone_exact_zero _ _ Q.exact_augmentation Q.surjective_augmentation
  surjective_augmentation a := by
    obtain ⟨b, hb⟩ := Q.surjective_augmentation a
    refine ⟨single (0 : ℤ) b, ?_⟩
    change lineSum (alongLine Q.augmentation (single 0 b)) = a
    have hs : alongLine Q.augmentation (single 0 b) = single 0 a :=
      (Finsupp.mapRange_single (hf := Q.augmentation.map_zero)).trans (congrArg (single 0) hb)
    rw [hs, lineSum_single]

noncomputable def cubicalResolution : ℕ → ExactIntResolution
  | 0 => pointResolution
  | k + 1 => addAxis (cubicalResolution k)

-- The basis of cells distinguishes cells lying in a slice from cells with
-- their first axis oriented along the extra copy of the integer line.
def CubicalIndex : ℕ → ℕ → Type
  | 0, 0 => PUnit
  | 0, _ + 1 => Fin 0
  | k + 1, 0 => ℤ × CubicalIndex k 0
  | k + 1, n + 1 => (ℤ × CubicalIndex k (n + 1)) ⊕ (ℤ × CubicalIndex k n)

private noncomputable def lineBasisEquiv {I : Type} {A : Type} [AddCommGroup A]
    (e : (I →₀ ℤ) ≃ₗ[ℤ] A) : (ℤ × I →₀ ℤ) ≃ₗ[ℤ] Line A :=
  (Finsupp.curryLinearEquiv ℤ).trans (Finsupp.mapRange.linearEquiv e)

noncomputable def cubicalBasisEquiv : ∀ k n,
    (CubicalIndex k n →₀ ℤ) ≃ₗ[ℤ] (cubicalResolution k).term n
  | 0, 0 => Finsupp.uniqueLinearEquiv ℤ ℤ (α := PUnit) PUnit.unit
  | 0, _ + 1 => LinearEquiv.refl _ _
  | k + 1, 0 => lineBasisEquiv (cubicalBasisEquiv k 0)
  | k + 1, n + 1 => (Finsupp.sumFinsuppLEquivProdFinsupp ℤ).trans
    ((lineBasisEquiv (cubicalBasisEquiv k (n + 1))).prodCongr (lineBasisEquiv (cubicalBasisEquiv k n)))

noncomputable def cubicalCell (k n : ℕ) (c : CubicalIndex k n) : (cubicalResolution k).term n :=
  cubicalBasisEquiv k n (Finsupp.single c 1)

private theorem lineBasisEquiv_single {I A : Type} [AddCommGroup A]
    (e : (I →₀ ℤ) ≃ₗ[ℤ] A) (j : ℤ) (i : I) (a : ℤ) :
    lineBasisEquiv e (Finsupp.single (j, i) a) = Finsupp.single j (e (Finsupp.single i a)) := by
  simp only [lineBasisEquiv, LinearEquiv.trans_apply, Finsupp.curryLinearEquiv_apply,
    Finsupp.curry_single]
  exact Finsupp.mapRange_single (hf := e.map_zero)

theorem cubicalCell_slice_zero (k : ℕ) (j : ℤ) (i : CubicalIndex k 0) :
    (show Line ((cubicalResolution k).term 0) from cubicalCell (k + 1) 0 (j, i)) =
      Finsupp.single j (cubicalCell k 0 i) :=
  lineBasisEquiv_single _ _ _ _

theorem cubicalCell_slice_succ (k n : ℕ) (j : ℤ) (i : CubicalIndex k (n + 1)) :
    (show Line ((cubicalResolution k).term (n + 1)) × Line ((cubicalResolution k).term n)
      from cubicalCell (k + 1) (n + 1) (Sum.inl (j, i))) =
      (Finsupp.single j (cubicalCell k (n + 1) i), 0) := by
  change ((lineBasisEquiv _).prodCongr (lineBasisEquiv _))
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ (Finsupp.single (Sum.inl (j, i)) 1)) = _
  have hs : Finsupp.sumFinsuppLEquivProdFinsupp (β := ℤ × CubicalIndex k n) ℤ
      (Finsupp.single (Sum.inl (j, i)) (1 : ℤ)) = (Finsupp.single (j, i) 1, 0) := by
    apply Prod.ext <;> ext x <;> simp
  rw [hs]
  exact Prod.ext (lineBasisEquiv_single _ _ _ _)
    (lineBasisEquiv (cubicalBasisEquiv k n)).map_zero

theorem cubicalCell_axis (k n : ℕ) (j : ℤ) (i : CubicalIndex k n) :
    (show Line ((cubicalResolution k).term (n + 1)) × Line ((cubicalResolution k).term n)
      from cubicalCell (k + 1) (n + 1) (Sum.inr (j, i))) =
      (0, Finsupp.single j (cubicalCell k n i)) := by
  change ((lineBasisEquiv _).prodCongr (lineBasisEquiv _))
    (Finsupp.sumFinsuppLEquivProdFinsupp ℤ (Finsupp.single (Sum.inr (j, i)) 1)) = _
  have hs : Finsupp.sumFinsuppLEquivProdFinsupp (α := ℤ × CubicalIndex k (n + 1)) ℤ
      (Finsupp.single (Sum.inr (j, i)) (1 : ℤ)) = (0, Finsupp.single (j, i) 1) := by
    apply Prod.ext <;> ext x <;> simp
  rw [hs]
  exact Prod.ext (lineBasisEquiv (cubicalBasisEquiv k (n + 1))).map_zero
    (lineBasisEquiv_single _ _ _ _)

private theorem alongLine_single {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (d : A →ₗ[ℤ] B) (j : ℤ) (a : A) : alongLine d (Finsupp.single j a) = Finsupp.single j (d a) :=
  Finsupp.mapRange_single (hf := d.map_zero)

theorem cubicalAugmentation_cell (k : ℕ) (i : CubicalIndex k 0) :
    (cubicalResolution k).augmentation (cubicalCell k 0 i) = 1 := by
  induction k with
  | zero =>
    obtain ⟨⟩ := (show PUnit from i)
    change (Finsupp.single PUnit.unit (1 : ℤ)) PUnit.unit = 1
    exact Finsupp.single_eq_same
  | succ k ih =>
    obtain ⟨j, i⟩ := (show ℤ × CubicalIndex k 0 from i)
    change lineAugmentation (cubicalResolution k).augmentation (cubicalCell (k + 1) 0 (j, i)) = 1
    calc
      _ = lineAugmentation (cubicalResolution k).augmentation (single j (cubicalCell k 0 i)) :=
        congrArg (lineAugmentation (cubicalResolution k).augmentation) (cubicalCell_slice_zero k j i)
      _ = 1 := by
        rw [lineAugmentation, LinearMap.comp_apply, alongLine_single, lineSum_single]
        exact ih i

theorem cubicalDifferential_slice_zero (k : ℕ) (j : ℤ) (i : CubicalIndex k 1) :
    (show Line ((cubicalResolution k).term 0) from
      (cubicalResolution (k + 1)).differential 0 (cubicalCell (k + 1) 1 (Sum.inl (j, i)))) =
      Finsupp.single j ((cubicalResolution k).differential 0 (cubicalCell k 1 i)) := by
  let d := (cubicalResolution k).differential 0
  calc
    _ = lineConeFirst d (single j (cubicalCell k 1 i), 0) :=
      congrArg (lineConeFirst d) (cubicalCell_slice_succ k 0 j i)
    _ = _ := by rw [lineConeFirst_apply, map_zero, add_zero, alongLine_single]

theorem cubicalDifferential_axis_zero (k : ℕ) (j : ℤ) (i : CubicalIndex k 0) :
    (show Line ((cubicalResolution k).term 0) from
      (cubicalResolution (k + 1)).differential 0 (cubicalCell (k + 1) 1 (Sum.inr (j, i)))) =
      cubicalCell (k + 1) 0 (j + 1, i) - cubicalCell (k + 1) 0 (j, i) := by
  let d := (cubicalResolution k).differential 0
  calc
    _ = lineConeFirst d (0, single j (cubicalCell k 0 i)) :=
      congrArg (lineConeFirst d) (cubicalCell_axis k 0 j i)
    _ = single (j + 1) (cubicalCell k 0 i) - single j (cubicalCell k 0 i) := by
      rw [lineConeFirst_apply, map_zero, zero_add, lineDifference_single]
    _ = _ := (congrArg₂ (· - ·) (cubicalCell_slice_zero k (j + 1) i) (cubicalCell_slice_zero k j i)).symm

theorem cubicalDifferential_slice_succ (k n : ℕ) (j : ℤ) (i : CubicalIndex k (n + 2)) :
    (show Line ((cubicalResolution k).term (n + 1)) × Line ((cubicalResolution k).term n) from
      (cubicalResolution (k + 1)).differential (n + 1)
        (cubicalCell (k + 1) (n + 2) (Sum.inl (j, i)))) =
      (Finsupp.single j ((cubicalResolution k).differential (n + 1) (cubicalCell k (n + 2) i)), 0) := by
  let d := lineCone ((cubicalResolution k).differential (n + 1)) ((cubicalResolution k).differential n)
  calc
    _ = d (single j (cubicalCell k (n + 2) i), 0) :=
      congrArg d (cubicalCell_slice_succ k (n + 1) j i)
    _ = _ := by simp only [d, lineCone_apply, alongLine_single, map_zero, add_zero, neg_zero]

theorem cubicalDifferential_axis_succ (k n : ℕ) (j : ℤ) (i : CubicalIndex k (n + 1)) :
    (show Line ((cubicalResolution k).term (n + 1)) × Line ((cubicalResolution k).term n) from
      (cubicalResolution (k + 1)).differential (n + 1)
        (cubicalCell (k + 1) (n + 2) (Sum.inr (j, i)))) =
      (Finsupp.single (j + 1) (cubicalCell k (n + 1) i) - Finsupp.single j (cubicalCell k (n + 1) i),
        -Finsupp.single j ((cubicalResolution k).differential n (cubicalCell k (n + 1) i))) := by
  let d := lineCone ((cubicalResolution k).differential (n + 1)) ((cubicalResolution k).differential n)
  calc
    _ = d (0, single j (cubicalCell k (n + 1) i)) :=
      congrArg d (cubicalCell_axis k (n + 1) j i)
    _ = _ := by simp only [d, lineCone_apply, alongLine_single, map_zero, zero_add, lineDifference_single]

end CubicalResolution

end CubicalChains

universe v u

section ExactAugmentation

variable {C : Type u} [Category.{v} C] [Abelian C]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9476bf3305f0f07542ea93feb51a7cc07674ddf/proofs/mo-300462.lean#L2910-L2945

noncomputable def resolutionOfExactAugmentation {X : C} (P : ℕ → C)
    (projective : ∀ n, Projective (P n)) (d : ∀ n, P (n + 1) ⟶ P n)
    (w : ∀ n, d (n + 1) ≫ d n = 0)
    (exactAt : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (w n)).Exact)
    (e : P 0 ⟶ X) [Epi e] (we : d 0 ≫ e = 0)
    (he : (ShortComplex.mk (d 0) e we).Exact) : ProjectiveResolution X where
  complex := ChainComplex.of P d w
  projective := projective
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨e,
    (congrArg (fun f => f ≫ e) (ChainComplex.of_d P d (0 : ℕ))).trans we⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨he, ‹Epi e›⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change 𝟙 (P 1) ≫ d 0 = ChainComplex.of.d P d (0 + 1) 0 ≫ 𝟙 (P 0)
            rw [Category.id_comp, Category.comp_id]
            exact (ChainComplex.of_d P d (0 : ℕ)).symm)
          (by
            have hp : (ChainComplex.of P d w).d 1 0 ≫ e = 0 :=
              (congrArg (fun f => f ≫ e) (ChainComplex.of_d P d (0 : ℕ))).trans we
            change 𝟙 (P 0) ≫ e =
              ((ChainComplex.toSingle₀Equiv (ChainComplex.of P d w) X).symm ⟨e, hp⟩).f 0 ≫ 𝟙 X
            rw [Category.id_comp]
            exact (Category.comp_id e).symm.trans
              (congrArg (fun g : P 0 ⟶ X => g ≫ 𝟙 X)
                (ChainComplex.toSingle₀Equiv_symm_apply_f_zero (C := ChainComplex.of P d w) (X := X) e hp).symm))

      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
        simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ChainComplex.of_d]
        exact exactAt n
      · apply ChainComplex.exactAt_succ_single_obj⟩

end ExactAugmentation

section ResolutionPrefix

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9476bf3305f0f07542ea93feb51a7cc07674ddf/proofs/mo-300462.lean#L4488-L4500
private noncomputable def resolutionTail (T : Arrow C) : ℕ → Arrow C
  | 0 => T
  | n + 1 => Arrow.mk (Projective.d (resolutionTail T n).hom)

variable (P : Fin 6 → C) (d : ∀ i : Fin 5, P i.succ ⟶ P i.castSucc)

private noncomputable def resolutionTerm : ℕ → C
  | 0 => P 0
  | 1 => P 1
  | 2 => P 2
  | 3 => P 3
  | n + 4 => (resolutionTail (Arrow.mk (d 4)) n).right

private noncomputable def resolutionDifferential :
    ∀ n, resolutionTerm P d (n + 1) ⟶ resolutionTerm P d n
  | 0 => d 0
  | 1 => d 1
  | 2 => d 2
  | 3 => d 3
  | n + 4 => (resolutionTail (Arrow.mk (d 4)) n).hom

variable (hsq : ∀ i : Fin 4, d i.succ ≫ d i.castSucc = 0)

include hsq in
private theorem resolutionDifferential_sq : ∀ n,
    resolutionDifferential P d (n + 1) ≫ resolutionDifferential P d n = 0
  | 0 => hsq 0
  | 1 => hsq 1
  | 2 => hsq 2
  | 3 => hsq 3
  | n + 4 => by
    let f := (resolutionTail (Arrow.mk (d 4)) n).hom
    change (Projective.π (kernel f) ≫ kernel.ι f) ≫ f = 0
    rw [Category.assoc, kernel.condition, comp_zero]

noncomputable def extendSixTermResolution {X : C} (hp : ∀ i, Projective (P i))
    (hex : ∀ i : Fin 4, (ShortComplex.mk (d i.succ) (d i.castSucc) (hsq i)).Exact)
    (e : P 0 ⟶ X) [Epi e] (he : d 0 ≫ e = 0)
    (hex₀ : (ShortComplex.mk (d 0) e he).Exact) : ProjectiveResolution X := by
  refine @resolutionOfExactAugmentation C _ _ X (resolutionTerm P d) ?_ (resolutionDifferential P d)
    (resolutionDifferential_sq P d hsq) ?_ e ‹Epi e› he hex₀
  · intro n
    match n with
    | 0 => exact hp 0
    | 1 => exact hp 1
    | 2 => exact hp 2
    | 3 => exact hp 3
    | 4 => exact hp 4
    | 5 => exact hp 5
    | k + 6 => exact Projective.projective_over _
  · intro n
    match n with
    | 0 => exact hex 0
    | 1 => exact hex 1
    | 2 => exact hex 2
    | 3 => exact hex 3
    | k + 4 => exact exact_d_f (resolutionTail (Arrow.mk (d 4)) k).hom

end ResolutionPrefix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/mo-157395.lean#L5713-L5724
private theorem homologyπ_eq_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ)
    (n : ℕ) (z : K.cycles n) : K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← hi.eq_iff, map_zero]
  change ((K.homologyπ n ≫ K.homologyι n) z = 0) ↔ _
  rw [K.homology_π_ι]
  have h := (K.sc n).moduleCat_pOpcycles_eq_zero_iff (K.iCycles n z)
  change (K.pOpcycles n (K.iCycles n z) = 0) ↔
    ∃ b : K.X ((ComplexShape.down ℕ).prev n), K.d _ n b = K.iCycles n z at h
  rw [ChainComplex.prev ℕ n] at h
  exact h

theorem homology_has_order_two (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    [IsAddTorsionFree (K.X ((ComplexShape.down ℕ).next n))]
    (z : K.X n) (w : K.X (n + 1)) (hz : K.d (n + 1) n w = 2 • z)
    (f : K.X n →ₗ[ℤ] ZMod 2) (hf : ∀ y, f (K.d (n + 1) n y) = 0)
    (hfz : f z ≠ 0) : ∃ x : K.homology n, x ≠ 0 ∧ 2 • x = 0 := by
  let j := (ComplexShape.down ℕ).next n
  have hcycle : K.d n j z = 0 := by
    apply nsmul_right_injective (n := 2) (by decide)
    change 2 • K.d n j z = 2 • (0 : K.X j)
    rw [← map_nsmul, nsmul_zero, ← hz, ← ModuleCat.comp_apply, K.d_comp_d]
    rfl
  let c : K.cycles n := K.cyclesMk z j rfl hcycle
  have hc : K.iCycles n c = z := K.i_cyclesMk z j rfl hcycle
  refine ⟨K.homologyπ n c, ?_, ?_⟩
  · intro hzero
    obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff K n c).mp hzero
    exact hfz (by rw [← hc, ← hy, hf])
  · rw [← map_nsmul, homologyπ_eq_zero_iff]
    exact ⟨w, by rw [map_nsmul, hc, hz]⟩

theorem groupHomology_has_order_two_of_resolution {G : Type} [Group G]
    (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ)
    (h : ∃ x : (P.complex.coinvariantsTensorObj (Rep.trivial ℤ G ℤ)).homology n,
      x ≠ 0 ∧ 2 • x = 0) :
    ∃ x : groupHomology (Rep.trivial ℤ G ℤ) n, x ≠ 0 ∧ 2 • x = 0 := by
  classical
  let e := groupHomologyIso (Rep.trivial ℤ G ℤ) n P
  obtain ⟨x, hx, hx2⟩ := h
  refine ⟨e.inv x, ?_, by rw [← map_nsmul, hx2, map_zero]⟩
  intro hzero
  have hi := (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  apply hx
  apply hi
  rw [hzero, map_zero]

theorem groupHomology_has_order_two_of_boundary_matrix {G V W : Type} [Group G]
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    {n : ℕ} (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) :
    let K := P.complex.coinvariantsTensorObj (Rep.trivial ℤ G ℤ)
    ∀ [IsAddTorsionFree (K.X ((ComplexShape.down ℕ).next n))]
      (e₀ : K.X n ≃ₗ[ℤ] V) (e₁ : K.X (n + 1) ≃ₗ[ℤ] W)
      (d : W →ₗ[ℤ] V), (∀ a, e₀ (K.d (n + 1) n a) = d (e₁ a)) →
      ∀ (z : V) (w : W), d w = 2 • z →
      ∀ (f : V →ₗ[ℤ] ZMod 2), (∀ a, f (d a) = 0) → f z ≠ 0 →
      ∃ x : groupHomology (Rep.trivial ℤ G ℤ) n, x ≠ 0 ∧ 2 • x = 0 := by
  intro K hfree e₀ e₁ d hd z w hw f hf hfz
  apply groupHomology_has_order_two_of_resolution P n
  refine homology_has_order_two K n (e₀.symm z) (e₁.symm w) ?_ (f.comp e₀.toLinearMap) ?_ ?_
  · apply e₀.injective
    rw [hd, e₁.apply_symm_apply, map_nsmul, e₀.apply_symm_apply, hw]
  · intro a
    change f (e₀ (K.d (n + 1) n a)) = 0
    rw [hd, hf]
  · change f (e₀ (e₀.symm z)) ≠ 0
    rwa [e₀.apply_symm_apply]

section Augmentation

open Finsupp Representation MonoidAlgebra

noncomputable def sumGroupRing {G : Type*} [Group G] : MonoidAlgebra ℤ G →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun _ : G => (1 : ℤ)).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

noncomputable def augmentRows {G I : Type} [Group G] :
    (I →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (I →₀ ℤ) :=
  Finsupp.mapRange.linearMap sumGroupRing

private abbrev A (G : Type) [Group G] := Rep.trivial ℤ G ℤ

open TensorProduct in
theorem coinvariants_augmented_column {G I : Type} [Group G] [DecidableEq I]
    (v : I →₀ MonoidAlgebra ℤ G) :
    Rep.coinvariantsTensorFreeLEquiv (A G) I
      (Coinvariants.mk _ ((1 : A G) ⊗ₜ[ℤ] v)) = augmentRows v := by
  let left : (I →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (I →₀ ℤ) :=
    (Rep.coinvariantsTensorFreeLEquiv (A G) I).toLinearMap.comp
      (Rep.coinvariantsTensorMk (A G) (Rep.free ℤ G I) (1 : A G))
  change left v = _
  suffices h : left = augmentRows from LinearMap.congr_fun h v
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro r
  calc
    _ = Finsupp.single i (r • (A G).ρ g⁻¹ 1) :=
      Rep.coinvariantsTensorFreeToFinsupp_mk_tmul_single (A G) (1 : A G) i g r
    _ = _ := by simp [augmentRows, sumGroupRing, A]

open TensorProduct in
theorem coinvariantsTensor_map_mk {k G : Type} [CommRing k] [Group G] {A' B C : Rep k G}
    (f : B ⟶ C) (a : A') (b : B) :
    ((Rep.coinvariantsTensor k G).obj A').map f (Rep.coinvariantsTensorMk A' B a b) =
      Rep.coinvariantsTensorMk A' C a (f.hom b) := by
  change Coinvariants.mk _ (TensorProduct.map LinearMap.id f.hom.toLinearMap (a ⊗ₜ[k] b)) = _
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  rfl

theorem coinvariants_freeLift_eq {G I J : Type} [Group G] [DecidableEq I] [DecidableEq J]
    (v : I → J →₀ MonoidAlgebra ℤ G) (x : I →₀ ℤ) :
    Rep.coinvariantsTensorFreeLEquiv (A G) J
      (((Rep.coinvariantsTensor ℤ G).obj (A G)).map (Rep.freeLift ℤ G (Rep.free ℤ G J) v)
        ((Rep.coinvariantsTensorFreeLEquiv (A G) I).symm x)) =
    Finsupp.linearCombination ℤ (fun i => augmentRows (v i)) x := by
  let left : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ) :=
    (Rep.coinvariantsTensorFreeLEquiv (A G) J).toLinearMap.comp
      ((((Rep.coinvariantsTensor ℤ G).obj (A G)).map
        (Rep.freeLift ℤ G (Rep.free ℤ G J) v)).hom.comp
        (Rep.coinvariantsTensorFreeLEquiv (A G) I).symm.toLinearMap)
  change left x = _
  suffices h : left = Finsupp.linearCombination ℤ (fun i => augmentRows (v i)) from
    LinearMap.congr_fun h x
  apply Finsupp.lhom_ext
  intro i r
  rw [show Finsupp.single i r = r • Finsupp.single i (1 : ℤ) by simp]
  rw [map_smul, map_smul]
  congr 1
  change Rep.coinvariantsTensorFreeLEquiv (A G) J
      (((Rep.coinvariantsTensor ℤ G).obj (A G)).map (Rep.freeLift ℤ G (Rep.free ℤ G J) v)
        ((Rep.coinvariantsTensorFreeLEquiv (A G) I).symm (Finsupp.single i 1))) = _
  rw [Rep.coinvariantsTensorFreeLEquiv_symm_apply, Rep.finsuppToCoinvariantsTensorFree_single]
  change Rep.coinvariantsTensorFreeLEquiv (A G) J
      (((Rep.coinvariantsTensor ℤ G).obj (A G)).map (Rep.freeLift ℤ G (Rep.free ℤ G J) v)
        (Rep.coinvariantsTensorMk (A G) (Rep.free ℤ G I) 1 (Finsupp.single i (MonoidAlgebra.single 1 1)))) = _
  rw [coinvariantsTensor_map_mk, Finsupp.linearCombination_single, one_smul]
  change Rep.coinvariantsTensorFreeLEquiv (A G) J
      (Coinvariants.mk _ ((1 : A G) ⊗ₜ[ℤ]
        (Representation.freeLift (Rep.free ℤ G J).ρ v (Finsupp.single i (MonoidAlgebra.single 1 1))))) = _
  simpa only [Representation.freeLift_single_single, map_one, Module.End.one_apply, one_smul]
    using coinvariants_augmented_column (v i)

end Augmentation

section GroupExtensions

variable {G Q : Type*} [Group G] [Group Q]

-- The coordinates on each fiber use the left-translate convention of
-- MonoidHom.fiberEquivKer. Right multiplication by the kernel stays in the fiber.
def cosetCoordinates (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π) :
    G ≃ Q × π.ker where
  toFun g := (π g, ⟨(s (π g))⁻¹ * g, by simp [MonoidHom.mem_ker, hs (π g)]⟩)
  invFun q := s q.1 * q.2.val
  left_inv g := by simp
  right_inv := by
    rintro ⟨q, g⟩
    have hg : π (g : G) = 1 := g.property
    refine Prod.ext (by simp [hs q, hg]) (Subtype.ext ?_)
    change (s (π (s q * (g : G))))⁻¹ * (s q * (g : G)) = g.val
    simp [hs q, hg]

theorem cosetCoordinates_mul_kernel (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (g : G) (k : π.ker) :
    cosetCoordinates π s hs (g * k.val) = (π g, (cosetCoordinates π s hs g).2 * k) := by
  have hk : π k.val = 1 := k.property
  refine Prod.ext (by simp [cosetCoordinates, hk]) (Subtype.ext ?_)
  change (s (π (g * k.val)))⁻¹ * (g * k.val) = ((s (π g))⁻¹ * g) * k.val
  simp [hk, mul_assoc]

noncomputable def groupRingCosetEquiv (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π) :
    MonoidAlgebra ℤ G ≃ₗ[ℤ] Q →₀ MonoidAlgebra ℤ π.ker :=
  (MonoidAlgebra.coeffLinearEquiv ℤ).trans
    ((Finsupp.domLCongr (cosetCoordinates π s hs)).trans
      ((Finsupp.curryLinearEquiv ℤ).trans
        (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm)))

theorem groupRingCosetEquiv_single (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (g : G) (a : ℤ) : groupRingCosetEquiv π s hs (MonoidAlgebra.single g a) =
      Finsupp.single (π g) (MonoidAlgebra.single (cosetCoordinates π s hs g).2 a) := by
  let e : (π.ker →₀ ℤ) ≃ₗ[ℤ] MonoidAlgebra ℤ π.ker := (MonoidAlgebra.coeffLinearEquiv ℤ).symm
  simp only [groupRingCosetEquiv, LinearEquiv.trans_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.coeff_single, Finsupp.domLCongr_single, Finsupp.curryLinearEquiv_apply,
    Finsupp.curry_single]
  exact Finsupp.mapRange_single (hf := e.map_zero)

set_option maxHeartbeats 500000 in
theorem sumGroupRing_single {H : Type*} [Group H] (g : H) (a : ℤ) :
    sumGroupRing (MonoidAlgebra.single g a) = a := by
  simp [sumGroupRing]

end GroupExtensions

section NilpotentQuotients

open S_mo_288986
open scoped commutatorElement

private abbrev lower (r k : ℕ) : Subgroup (FreeGroup (Fin r)) :=
  (⊤ : Subgroup (FreeGroup (Fin r))).lowerCentralSeries k

abbrev freeNilpotentMk (r k : ℕ) : FreeGroup (Fin r) →* FreeNilpotent r k :=
  QuotientGroup.mk' (lower r k)

def freeNilpotentProjection (r : ℕ) {a b : ℕ} (h : a ≤ b) :
    FreeNilpotent r b →* FreeNilpotent r a :=
  QuotientGroup.map (lower r b) (lower r a) (MonoidHom.id _)
    (Subgroup.lowerCentralSeries_antitone _ h)

@[simp] theorem freeNilpotentProjection_mk (r : ℕ) {a b : ℕ} (h : a ≤ b) (g : FreeGroup (Fin r)) :
    freeNilpotentProjection r h (freeNilpotentMk r b g) = freeNilpotentMk r a g := rfl

theorem freeNilpotentProjection_surjective (r : ℕ) {a b : ℕ} (h : a ≤ b) :
    Function.Surjective (freeNilpotentProjection r h) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (lower r a) q
  exact ⟨freeNilpotentMk r b g, rfl⟩

theorem freeNilpotentProjection_ker (r : ℕ) {a b : ℕ} (h : a ≤ b) :
    (freeNilpotentProjection r h).ker =
      (⊤ : Subgroup (FreeNilpotent r b)).lowerCentralSeries a := by
  have hmap : (lower r a).map (freeNilpotentMk r b) =
      (⊤ : Subgroup (FreeNilpotent r b)).lowerCentralSeries a := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  rw [← hmap]
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (lower r b) q
  constructor
  · intro hg
    exact ⟨g, (QuotientGroup.eq_one_iff g).mp hg, rfl⟩
  · rintro ⟨x, hx, hxg⟩
    rw [← hxg, MonoidHom.mem_ker, freeNilpotentProjection_mk]
    exact (QuotientGroup.eq_one_iff x).mpr hx

theorem freeNilpotent_lowerCentralSeries_eq_bot (r k : ℕ) :
    (⊤ : Subgroup (FreeNilpotent r k)).lowerCentralSeries k = ⊥ := by
  have hh : (⊤ : Subgroup (FreeGroup (Fin r))).map (freeNilpotentMk r k) = ⊤ :=
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)
  rw [← hh, ← Subgroup.map_lowerCentralSeries]
  exact QuotientGroup.map_mk'_self (lower r k)

theorem freeNilpotentProjection_ker_central (r k : ℕ) :
    (freeNilpotentProjection r (Nat.le_succ k)).ker ≤ Subgroup.center (FreeNilpotent r (k + 1)) := by
  rw [freeNilpotentProjection_ker, ← Subgroup.commutator_top_right_eq_bot_iff_le_center,
    ← Subgroup.lowerCentralSeries_succ]
  exact freeNilpotent_lowerCentralSeries_eq_bot r (k + 1)

noncomputable def freeNilpotentOneEquiv (r : ℕ) : FreeNilpotent r 1 ≃* Multiplicative (Fin r → ℤ) := by
  let e : FreeNilpotent r 1 ≃* Abelianization (FreeGroup (Fin r)) :=
    QuotientGroup.quotientMulEquivOfEq (Subgroup.top_lowerCentralSeries_one)
  let u : FreeAbelianGroup (Fin r) ≃+ (Fin r → ℤ) :=
    (FreeAbelianGroup.equivFinsupp (Fin r)).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
  refine e.trans { toEquiv := u.toEquiv, map_mul' := ?_ }
  exact u.map_add

@[simp] theorem freeNilpotentOneEquiv_generator (r : ℕ) (i : Fin r) :
    freeNilpotentOneEquiv r (freeNilpotentMk r 1 (FreeGroup.of i)) =
      Multiplicative.ofAdd (Pi.single i (1 : ℤ)) := by
  change ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)) (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of i)) :
      Fin r → ℤ) = _
  rw [FreeAbelianGroup.toFinsupp_of, Finsupp.linearEquivFunOnFinite_single]
  rfl

-- GAP writes the commutator of x and y as x⁻¹ y⁻¹ x y.
def pcCommutator {G : Type*} [Group G] (x y : G) : G := ⁅x⁻¹, y⁻¹⁆

theorem map_pcCommutator {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (x y : G) :
    f (pcCommutator x y) = pcCommutator (f x) (f y) := by
  simp only [pcCommutator, map_commutatorElement, map_inv]

theorem pcCommutator_eq_one_iff {G : Type*} [Group G] (x y : G) :
    pcCommutator x y = 1 ↔ Commute x y := by
  rw [pcCommutator, commutatorElement_eq_one_iff_commute]
  exact ⟨fun h => by simpa using h.inv_inv, Commute.inv_inv⟩

private theorem map_generator_closure {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) (s : Set G) (hs : Subgroup.closure s = ⊤) :
    Subgroup.closure (f '' s) = ⊤ := by
  rw [← f.map_closure, hs, Subgroup.map_top_of_surjective f hf]

theorem commutator_le_of_generators {G : Type*} [Group G] (s : Set G) (hs : Subgroup.closure s = ⊤)
    (H : Subgroup G) [H.Normal] (h : ∀ x ∈ s, ∀ y ∈ s, pcCommutator x y ∈ H) :
    commutator G ≤ H := by
  let π := QuotientGroup.mk' H
  have hs' := map_generator_closure π (QuotientGroup.mk'_surjective H) s hs
  have hcomm : ∀ a ∈ π '' s, ∀ b ∈ π '' s, a * b = b * a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    apply (pcCommutator_eq_one_iff _ _).mp
    rw [← map_pcCommutator]
    exact (QuotientGroup.eq_one_iff _).mpr (h x hx y hy)
  have hc := Subgroup.isMulCommutative_closure hcomm
  rw [hs'] at hc
  change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ H
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅x, y⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact congrArg Subtype.val (mul_comm' (⟨π x, trivial⟩ : (⊤ : Subgroup (G ⧸ H))) ⟨π y, trivial⟩)

theorem lowerCentralSeries_two_le_of_generators {G : Type*} [Group G] (s : Set G)
    (hs : Subgroup.closure s = ⊤) (H : Subgroup G) [H.Normal]
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, pcCommutator (pcCommutator x y) z ∈ H) :
    (⊤ : Subgroup G).lowerCentralSeries 2 ≤ H := by
  let π := QuotientGroup.mk' H
  have hs' := map_generator_closure π (QuotientGroup.mk'_surjective H) s hs
  have hc : commutator (G ⧸ H) ≤ Subgroup.center (G ⧸ H) := by
    apply commutator_le_of_generators (π '' s) hs'
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Subgroup.center_eq_iInf hs']
    simp only [Subgroup.mem_iInf]
    rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hz' : pcCommutator (pcCommutator (π x) (π y)) (π z) = 1 := by
      rw [← map_pcCommutator, ← map_pcCommutator]
      exact (QuotientGroup.eq_one_iff _).mpr (h x hx y hy z hz)
    exact (pcCommutator_eq_one_iff _ _).mp hz'
  have hbot : (⊤ : Subgroup (G ⧸ H)).lowerCentralSeries 2 = ⊥ := by
    rw [show 2 = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.commutator_top_right_eq_bot_iff_le_center.mpr hc
  have hm : ((⊤ : Subgroup G).lowerCentralSeries 2).map π = ⊥ := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective H), hbot]
  intro x hx
  apply (QuotientGroup.eq_one_iff _).mp
  have hx' : π x ∈ ((⊤ : Subgroup G).lowerCentralSeries 2).map π := ⟨x, hx, rfl⟩
  rw [hm, Subgroup.mem_bot] at hx'
  exact hx'

def n3Generators {G : Type*} [Group G] (x y z : G) : Fin 14 → G :=
  let a := pcCommutator y x
  let b := pcCommutator z x
  let c := pcCommutator z y
  ![x, y, z, a, b, c, pcCommutator a x, pcCommutator a y,
    pcCommutator b x, pcCommutator b y, pcCommutator b z,
    pcCommutator c x, pcCommutator c y, pcCommutator c z]

def freeNilpotentN3Generator (k : ℕ) (i : Fin 14) : FreeNilpotent 3 k :=
  freeNilpotentMk 3 k (n3Generators (FreeGroup.of 0) (FreeGroup.of 1) (FreeGroup.of 2) i)

@[simp] theorem freeNilpotentProjection_n3Generator {a b : ℕ} (h : a ≤ b) (i : Fin 14) :
    freeNilpotentProjection 3 h (freeNilpotentN3Generator b i) = freeNilpotentN3Generator a i := rfl

theorem freeNilpotent_generators_closure (r k : ℕ) :
    Subgroup.closure (Set.range fun i : Fin r => freeNilpotentMk r k (FreeGroup.of i)) = ⊤ := by
  change Subgroup.closure (Set.range ((freeNilpotentMk r k) ∘ (FreeGroup.of : Fin r → _))) = ⊤
  rw [Set.range_comp]
  exact map_generator_closure _ (QuotientGroup.mk'_surjective _) _ (FreeGroup.closure_range_of _)

end NilpotentQuotients

section Certificate

abbrev C4 := Fin 1001 →₀ ℤ
abbrev C5 := Fin 2002 →₀ ℤ

-- Columns of d₅ on the support of w, and rows on the support of f in every
-- other column. Both row and column indices are zero-based.
set_option maxHeartbeats 0 in
private def columns : List (ℕ × List (ℕ × ℤ)) := [
  (0, [(143, -1), (324, -1), (625, 1), (666, -1)]),
  (1, [(235, 1), (517, 1)]),
  (2, [(442, -1), (554, 1)]),
  (4, [(442, -1), (571, 1)]),
  (6, [(319, -1), (571, 1)]),
  (10, [(324, -1), (625, 1), (666, -1), (709, 1)]),
  (11, [(235, 1), (571, 1)]),
  (13, [(433, -1), (517, 1)]),
  (14, [(143, 1), (571, -1)]),
  (15, [(324, 1), (380, -1)]),
  (19, [(442, -1), (554, 1)]),
  (22, [(235, -1), (517, -1)]),
  (24, [(442, 1), (554, -1)]),
  (37, [(517, -1), (661, -1)]),
  (42, [(324, 1), (666, 1)]),
  (51, [(312, 1), (554, -1)]),
  (55, [(268, 1), (625, 1)]),
  (59, [(281, -1), (442, 1)]),
  (60, [(312, -1), (716, -1)]),
  (62, [(319, 1), (517, 1), (571, -1), (614, -1)]),
  (64, [(276, 1), (442, -1)]),
  (67, [(487, -1), (571, -1)]),
  (71, [(324, -1), (730, -1)]),
  (78, [(571, 1), (666, 1)]),
  (107, [(554, -1), (571, 1), (883, 1)]),
  (118, [(517, -1), (571, 1)]),
  (130, [(319, -1), (571, 1)]),
  (132, [(433, -1), (517, 1)]),
  (135, [(324, -1), (380, 1)]),
  (141, [(442, -1), (554, 1)]),
  (171, [(620, -1), (661, 1)]),
  (176, [(625, -1), (666, 1)]),
  (188, [(517, -1), (609, 1), (661, -1), (773, 1), (777, 1), (949, -1)]),
  (198, [(527, -1), (633, 1), (801, 1)]),
  (213, [(611, -1), (666, 1)]),
  (225, [(554, -1), (638, -1), (806, -1)]),
  (244, [(517, 1), (609, 1), (614, -1), (833, 1), (838, -1)]),
  (247, [(625, 1), (709, 1)]),
  (254, [(527, 1), (633, 1), (638, -1), (716, 1), (828, -1), (857, 1), (862, -1), (948, 1), (953, -1)]),
  (271, [(611, 1), (716, -1)]),
  (276, [(625, 1), (730, -1)]),
  (298, [(571, -1), (614, -1), (838, -1)]),
  (301, [(620, -1), (730, 1)]),
  (325, [(666, 1), (709, -1)]),
  (337, [(554, 1), (730, 1)]),
  (354, [(571, 1), (666, 1)]),
  (379, [(661, -1), (716, 1), (884, -1), (885, -1), (955, -1)]),
  (412, [(773, -1)]),
  (422, [(828, -1)]),
  (449, [(883, -1)]),
  (478, [(862, -1)]),
  (559, [(857, 1)]),
  (700, [(777, 1)]),
  (724, [(801, 1)]),
  (729, [(806, 1)]),
  (756, [(833, 1)]),
  (807, [(884, 1)]),
  (808, [(885, 1)]),
  (892, [(948, 1)]),
  (893, [(949, 1)]),
  (897, [(953, 1)]),
  (899, [(955, 1)])
]

private def rawW : List (Fin 2002) := [107, 188, 198, 225, 244, 254, 298, 379, 412, 422, 449, 478, 559, 700, 724, 729, 756, 807, 808, 892, 893, 897, 899]
private def rawZ : List (Fin 1001 × ℤ) := [(554, -1), (609, 1), (614, -1), (633, 1), (638, -1), (661, -1), (716, 1), (777, 1), (801, 1), (828, -1), (833, 1), (838, -1), (857, 1), (862, -1), (948, 1)]
private def detector : List (Fin 1001) := [143, 235, 268, 276, 281, 312, 319, 324, 380, 433, 442, 487, 517, 554, 571, 611, 614, 620, 625, 638, 661, 666, 709, 716, 730]

private def indexColumn (v : List (ℕ × ℤ)) : List (Fin 1001 × ℤ) :=
  v.map fun p => (Fin.ofNat 1001 p.1, p.2)

private def column (j : Fin 2002) : List (Fin 1001 × ℤ) :=
  indexColumn (((columns.find? fun p => p.1 == j.val).map Prod.snd).getD [])

private noncomputable def vec {n : ℕ} (v : List (Fin n × ℤ)) : Fin n →₀ ℤ :=
  (v.map fun p => Finsupp.single p.1 p.2).sum

noncomputable def certificateBoundary : C5 →ₗ[ℤ] C4 :=
  Finsupp.linearCombination ℤ fun j => vec (column j)

noncomputable def multipleChain : C5 := vec (rawW.map fun j => (j, 1))
noncomputable def torsionChain : C4 := vec rawZ

-- Bit i of the detector marks row i in degree four.
private def detectorBits : ℕ := 0x400102000000000042000004002104800000000080004000000002000000080000000000402000000000000100000000000001081000000021010000000080000000000000000000000800000000000000000000000000000000000

private def rawWeight (i : ℕ) : ℤ := bif detectorBits.testBit (i % 1001) then 1 else 0

private def weight (i : Fin 1001) : ZMod 2 := (rawWeight i.val : ZMod 2)

noncomputable def detectingCochain : C4 →ₗ[ℤ] ZMod 2 := Finsupp.linearCombination ℤ weight

private def pairing (v : List (Fin 1001 × ℤ)) : ZMod 2 :=
  (v.map fun p => (p.2 : ZMod 2) * weight p.1).sum

private def rawPairing (v : List (ℕ × ℤ)) : ℤ :=
  (v.map fun p => p.2 * rawWeight p.1).sum

private theorem pairing_indexColumn (v : List (ℕ × ℤ)) :
    pairing (indexColumn v) = (rawPairing v : ZMod 2) := by
  induction v with
  | nil => simp [pairing, indexColumn, rawPairing]
  | cons p v ih =>
    simp only [pairing, indexColumn, rawPairing, List.map_cons, List.sum_cons] at ih ⊢
    rw [Int.cast_add, ← ih, Int.cast_mul]
    simp [weight, rawWeight, Fin.ofNat]

private theorem detectingCochain_vec (v : List (Fin 1001 × ℤ)) :
    detectingCochain (vec v) = pairing v := by
  induction v with
  | nil => simp [vec, pairing]
  | cons p v ih =>
    simp only [vec, pairing, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih]
    simp [detectingCochain, zsmul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem all_pairings_zero :
    columns.all (fun v => rawPairing v.2 % 2 == 0) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem pairing_column (j : Fin 2002) : pairing (column j) = 0 := by
  unfold column
  cases h : columns.find? (fun p => p.1 == j.val) with
  | none => simp [pairing, indexColumn]
  | some v =>
    have hv : v ∈ columns := List.mem_of_find?_eq_some h
    have hmod := beq_iff_eq.mp ((List.all_eq_true.mp all_pairings_zero) v hv)
    rw [Option.map_some, Option.getD_some, pairing_indexColumn, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero hmod

theorem detectingCochain_certificateBoundary (y : C5) : detectingCochain (certificateBoundary y) = 0 := by
  have hcomp : detectingCochain.comp certificateBoundary = 0 := by
    apply Finsupp.lhom_ext
    intro j a
    simp [certificateBoundary, detectingCochain_vec, pairing_column]
  exact LinearMap.congr_fun hcomp y

theorem detectingCochain_torsionChain : detectingCochain torsionChain ≠ 0 := by
  rw [torsionChain, detectingCochain_vec]
  decide +kernel

private def rawImage : List (Fin 1001 × ℤ) := rawW.flatMap column

private def evaluatedRawImage : List (Fin 1001 × ℤ) := [(554, -1), (571, 1), (883, 1), (517, -1), (609, 1), (661, -1), (773, 1), (777, 1), (949, -1), (527, -1), (633, 1), (801, 1), (554, -1), (638, -1), (806, -1), (517, 1), (609, 1), (614, -1), (833, 1), (838, -1), (527, 1), (633, 1), (638, -1), (716, 1), (828, -1), (857, 1), (862, -1), (948, 1), (953, -1), (571, -1), (614, -1), (838, -1), (661, -1), (716, 1), (884, -1), (885, -1), (955, -1), (773, -1), (828, -1), (883, -1), (862, -1), (857, 1), (777, 1), (801, 1), (806, 1), (833, 1), (884, 1), (885, 1), (948, 1), (949, 1), (953, 1), (955, 1)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem rawImage_eq : rawImage = evaluatedRawImage := by
  decide +kernel

private theorem boundary_on_ones (l : List (Fin 2002)) :
    certificateBoundary (vec (l.map fun j => (j, 1))) = vec (l.flatMap column) := by
  induction l with
  | nil => simp [vec]
  | cons j l ih =>
    simpa [certificateBoundary, vec, List.map_append, List.sum_append] using congrArg
      (fun v => vec (column j) + v) ih

private def sumAt {n : ℕ} (l : List (Fin n × ℤ)) (i : Fin n) : ℤ :=
  (l.map fun p => if p.1 = i then p.2 else 0).sum

private theorem vec_apply {n : ℕ} (l : List (Fin n × ℤ)) (i : Fin n) :
    vec l i = sumAt l i := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [vec, sumAt, List.map_cons, List.sum_cons] at ih ⊢
    simp [Finsupp.single_apply, ih]

private theorem sumAt_eq_zero_of_not_mem {n : ℕ} (l : List (Fin n × ℤ)) (i : Fin n)
    (hi : i ∉ l.map Prod.fst) : sumAt l i = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    simp [sumAt, Ne.symm hi.1, show (l.map fun p : Fin n × ℤ => if p.1 = i then p.2 else 0).sum = 0 from ih hi.2]

private def relevant : List (Fin 1001) := rawImage.map Prod.fst ++ rawZ.map Prod.fst

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem doubled_check :
    relevant.all (fun i => sumAt rawImage i == 2 * sumAt rawZ i) = true := by
  unfold relevant
  rw [rawImage_eq]
  decide +kernel

theorem certificateBoundary_multipleChain : certificateBoundary multipleChain = 2 • torsionChain := by
  rw [multipleChain, boundary_on_ones, torsionChain]
  change vec rawImage = 2 • vec rawZ
  ext i
  rw [Finsupp.smul_apply, vec_apply, vec_apply, two_nsmul, ← two_mul]
  by_cases h : i ∈ relevant
  · exact beq_iff_eq.mp ((List.all_eq_true.mp doubled_check) i h)
  · simp only [relevant, List.mem_append, not_or] at h
    rw [sumAt_eq_zero_of_not_mem _ _ h.1, sumAt_eq_zero_of_not_mem _ _ h.2, mul_zero]

theorem certificate_of_columns (d : C5 →ₗ[ℤ] C4)
    (hw : ∀ j ∈ rawW, d (Finsupp.single j 1) = certificateBoundary (Finsupp.single j 1))
    (hf : ∀ j, detectingCochain (d (Finsupp.single j 1)) =
      detectingCochain (certificateBoundary (Finsupp.single j 1))) :
    d multipleChain = 2 • torsionChain ∧ ∀ x, detectingCochain (d x) = 0 := by
  constructor
  · rw [← certificateBoundary_multipleChain]
    have sum_eq (l : List (Fin 2002))
        (hl : ∀ j ∈ l, d (Finsupp.single j 1) = certificateBoundary (Finsupp.single j 1)) :
        d (vec (l.map fun j => (j, 1))) = certificateBoundary (vec (l.map fun j => (j, 1))) := by
      induction l with
      | nil => simp [vec]
      | cons j l ih =>
        have hj := hl j (by simp)
        have ht := ih (fun a ha => hl a (List.mem_cons_of_mem j ha))
        simp only [vec, List.map_cons, List.sum_cons] at ht ⊢
        rw [map_add, map_add, hj, ht]
    exact sum_eq rawW hw
  · intro x
    have h : detectingCochain.comp d = detectingCochain.comp certificateBoundary := by
      apply Finsupp.lhom_ext
      intro i r
      rw [show Finsupp.single i r = r • Finsupp.single i (1 : ℤ) by simp]
      simp only [map_smul, LinearMap.comp_apply, hf]
    exact (LinearMap.congr_fun h x).trans (detectingCochain_certificateBoundary x)

theorem solution_of_N33_resolution
    (P : ProjectiveResolution (Rep.trivial ℤ (S_mo_288986.FreeNilpotent 3 3) ℤ)) :
    let K := P.complex.coinvariantsTensorObj (Rep.trivial ℤ (S_mo_288986.FreeNilpotent 3 3) ℤ)
    ∀ [IsAddTorsionFree (K.X ((ComplexShape.down ℕ).next 4))]
      (e₄ : K.X 4 ≃ₗ[ℤ] C4) (e₅ : K.X 5 ≃ₗ[ℤ] C5) (d : C5 →ₗ[ℤ] C4),
      (∀ a, e₄ (K.d 5 4 a) = d (e₅ a)) →
      (∀ j ∈ rawW, d (Finsupp.single j 1) = certificateBoundary (Finsupp.single j 1)) →
      (∀ j, detectingCochain (d (Finsupp.single j 1)) =
        detectingCochain (certificateBoundary (Finsupp.single j 1))) →
      type_of% @OMA.S_mo_288986.main := by
  intro K hfree e₄ e₅ d hd hw hf
  obtain ⟨hmul, hdetect⟩ := certificate_of_columns d hw hf
  exact ⟨3, 3, 4, groupHomology_has_order_two_of_boundary_matrix P e₄ e₅ d hd
    torsionChain multipleChain hmul detectingCochain hdetect detectingCochain_torsionChain⟩

private abbrev N33 := S_mo_288986.FreeNilpotent 3 3

private abbrev n33Rank (i : Fin 6) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 14
  | 2 => 91
  | 3 => 364
  | 4 => 1001
  | _ => 2002

private noncomputable abbrev n33Term (i : Fin 6) := Rep.free ℤ N33 (Fin (n33Rank i))

abbrev N33Columns := ∀ i : Fin 5,
  Fin (n33Rank i.succ) → Fin (n33Rank i.castSucc) →₀ MonoidAlgebra ℤ N33

noncomputable def n33Differential (v : N33Columns) (i : Fin 5) :
    n33Term i.succ ⟶ n33Term i.castSucc := Rep.freeLift ℤ N33 _ (v i)

noncomputable def n33Augmentation : n33Term 0 ⟶ A N33 := Rep.freeLift ℤ N33 _ (fun _ => 1)

private theorem n33Augmentation_epi : Epi n33Augmentation := by
  apply (Rep.epi_iff_surjective _).mpr
  intro a
  refine ⟨Finsupp.single (0 : Fin 1) (MonoidAlgebra.single 1 a), ?_⟩
  change Representation.freeLift (A N33).ρ (fun _ : Fin 1 => 1)
    (Finsupp.single 0 (MonoidAlgebra.single 1 a)) = a
  simp [Representation.freeLift_single_single]

private theorem rep_comp_eq_zero_of_exact {k G : Type} [CommRing k] [Group G] {U V W : Rep.{0} k G}
    (d : U ⟶ V) (e : V ⟶ W) (h : Function.Exact d.hom e.hom) : d ≫ e = 0 := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  exact (h (d.hom x)).mpr ⟨x, rfl⟩

private theorem rep_exact_of_functionExact {k G : Type} [CommRing k] [Group G] {U V W : Rep.{0} k G}
    (d : U ⟶ V) (e : V ⟶ W) (h : Function.Exact d.hom e.hom) :
    (ShortComplex.mk d e (rep_comp_eq_zero_of_exact d e h)).Exact := by
  let S := ShortComplex.mk d e (rep_comp_eq_zero_of_exact d e h)
  change S.Exact
  apply (forget₂ (Rep.{0} k G) (ModuleCat.{0} k)).reflects_exact_of_faithful S
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact (h x).mp hx

set_option maxHeartbeats 1500000 in

theorem solution_of_N33_columns (v : N33Columns)
    (h₀ : Function.Exact (n33Differential v 0).hom n33Augmentation.hom)
    (hex : ∀ i : Fin 4, Function.Exact (n33Differential v i.succ).hom
      (n33Differential v i.castSucc).hom)
    (hw : ∀ j ∈ rawW, augmentRows (v 4 j) = certificateBoundary (Finsupp.single j 1))
    (hf : ∀ j, detectingCochain (augmentRows (v 4 j)) =
      detectingCochain (certificateBoundary (Finsupp.single j 1))) :
    type_of% @OMA.S_mo_288986.main := by
  let d := n33Differential v
  let : Epi n33Augmentation := n33Augmentation_epi
  let hsq i := rep_comp_eq_zero_of_exact (d i.succ) (d i.castSucc) (hex i)
  let P := extendSixTermResolution n33Term d hsq (fun _ => inferInstance)
    (fun i => rep_exact_of_functionExact _ _ (hex i)) n33Augmentation
    (rep_comp_eq_zero_of_exact _ _ h₀) (rep_exact_of_functionExact _ _ h₀)
  let D : C5 →ₗ[ℤ] C4 := Finsupp.linearCombination ℤ (fun j => augmentRows (v 4 j))
  have hD (j : Fin 2002) : D (Finsupp.single j 1) = augmentRows (v 4 j) := by
    simp only [D, Finsupp.linearCombination_single, one_smul]
  let K := P.complex.coinvariantsTensorObj (A N33)
  let e₃ : K.X 3 ≃ₗ[ℤ] Fin 364 →₀ ℤ := Rep.coinvariantsTensorFreeLEquiv (A N33) (Fin 364)
  let e₄ : K.X 4 ≃ₗ[ℤ] C4 := Rep.coinvariantsTensorFreeLEquiv (A N33) (Fin 1001)
  let e₅ : K.X 5 ≃ₗ[ℤ] C5 := Rep.coinvariantsTensorFreeLEquiv (A N33) (Fin 2002)
  have : IsAddTorsionFree (K.X ((ComplexShape.down ℕ).next 4)) := by
    rw [ComplexShape.next_eq' _ (show (ComplexShape.down ℕ).Rel 4 3 from rfl)]
    constructor
    intro n hn x y hxy
    apply e₃.injective
    apply nsmul_right_injective hn
    simpa only [map_nsmul] using congrArg e₃ hxy
  refine solution_of_N33_resolution P e₄ e₅ D ?_ ?_ ?_
  · intro a
    have hd : P.complex.d 5 4 = d 4 := by
      exact ChainComplex.of_d (resolutionTerm n33Term d) (resolutionDifferential n33Term d) (4 : ℕ)
    change e₄ (((Rep.coinvariantsTensor ℤ N33).obj (A N33)).map (P.complex.d 5 4) a) = D (e₅ a)
    rw [hd]
    have h := coinvariants_freeLift_eq (v 4) (e₅ a)
    change e₄ (((Rep.coinvariantsTensor ℤ N33).obj (A N33)).map (d 4) (e₅.symm (e₅ a))) = D (e₅ a) at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h
  · intro j hj
    exact (hD j).trans (hw j hj)
  · intro j
    exact (congrArg detectingCochain (hD j)).trans (hf j)

end Certificate
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.P_mo_90076
open scoped commutatorElement

abbrev Trunc3 := Part4.TruncAlg 3 3

def boundedWords : List {w : List (Fin 3) // w.length ≤ 3} :=
  [⟨[], by decide⟩] ++
    (List.finRange 3).map (fun i => ⟨[i], by simp⟩) ++
    (List.finRange 3).flatMap (fun i => (List.finRange 3).map (fun j => ⟨[i, j], by simp⟩)) ++
    (List.finRange 3).flatMap (fun i => (List.finRange 3).flatMap (fun j =>
      (List.finRange 3).map (fun k => ⟨[i, j, k], by simp⟩)))

theorem mem_boundedWords (w : {w : List (Fin 3) // w.length ≤ 3}) : w ∈ boundedWords := by
  obtain ⟨w, hw⟩ := w
  rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, w⟩⟩⟩⟩
  · simp [boundedWords]
  · simp [boundedWords, List.mem_finRange]
  · simp [boundedWords, List.mem_finRange]
  · simp [boundedWords, List.mem_finRange]
  · simp only [List.length_cons] at hw
    omega

def truncCoeffs (u : Trunc3) : List ℤ := boundedWords.map fun w => u w

theorem truncCoeffs_injective : Function.Injective truncCoeffs := by
  intro u v huv
  apply Part4.TruncAlg.ext
  intro w
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (mem_boundedWords w)
  have h := congrArg (fun l : List ℤ => l[i]?) huv
  simpa [truncCoeffs, hi] using h

def magnusGen (i : Fin 3) : Trunc3ˣ := Part4.TruncAlg.unitOfAug (Part4.TruncAlg.gen i)
  (Part4.TruncAlg.gen_inIdealPow i)

private def cm (u v : Trunc3ˣ) : Trunc3ˣ := ⁅u⁻¹, v⁻¹⁆
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.P_mo_90076.Part4
open scoped commutatorElement

abbrev CoeffTable := List ℤ

def tableAt (t : CoeffTable) (i : ℕ) : ℤ := t[i]?.getD 0

def tableIndex (w : {w : List (Fin 3) // w.length ≤ 3}) : ℕ :=
  boundedWords.idxOf w

theorem tableAt_truncCoeffs (u : Trunc3) (w : {w : List (Fin 3) // w.length ≤ 3}) :
    tableAt (truncCoeffs u) (tableIndex w) = u w := by
  have hw := List.getElem?_idxOf (mem_boundedWords w)
  simp [tableAt, tableIndex, truncCoeffs, hw]

private def takeWord (w : {w : List (Fin 3) // w.length ≤ 3}) (j : ℕ) :
    {w : List (Fin 3) // w.length ≤ 3} :=
  ⟨w.val.take j, (List.length_take_le' _ _).trans w.property⟩

private def dropWord (w : {w : List (Fin 3) // w.length ≤ 3}) (j : ℕ) :
    {w : List (Fin 3) // w.length ≤ 3} :=
  ⟨w.val.drop j, (by simp : (w.val.drop j).length ≤ w.val.length).trans w.property⟩

private def wordSplits : List (List (ℕ × ℕ)) :=
  boundedWords.map fun w => (List.finRange (w.val.length + 1)).map fun j =>
    (tableIndex (takeWord w j.val), tableIndex (dropWord w j.val))

private def wordSplitTable : List (List (ℕ × ℕ)) :=
  [
    [(0,0)],
    [(0,1), (1,0)],
    [(0,2), (2,0)],
    [(0,3), (3,0)],
    [(0,4), (1,1), (4,0)],
    [(0,5), (1,2), (5,0)],
    [(0,6), (1,3), (6,0)],
    [(0,7), (2,1), (7,0)],
    [(0,8), (2,2), (8,0)],
    [(0,9), (2,3), (9,0)],
    [(0,10), (3,1), (10,0)],
    [(0,11), (3,2), (11,0)],
    [(0,12), (3,3), (12,0)],
    [(0,13), (1,4), (4,1), (13,0)],
    [(0,14), (1,5), (4,2), (14,0)],
    [(0,15), (1,6), (4,3), (15,0)],
    [(0,16), (1,7), (5,1), (16,0)],
    [(0,17), (1,8), (5,2), (17,0)],
    [(0,18), (1,9), (5,3), (18,0)],
    [(0,19), (1,10), (6,1), (19,0)],
    [(0,20), (1,11), (6,2), (20,0)],
    [(0,21), (1,12), (6,3), (21,0)],
    [(0,22), (2,4), (7,1), (22,0)],
    [(0,23), (2,5), (7,2), (23,0)],
    [(0,24), (2,6), (7,3), (24,0)],
    [(0,25), (2,7), (8,1), (25,0)],
    [(0,26), (2,8), (8,2), (26,0)],
    [(0,27), (2,9), (8,3), (27,0)],
    [(0,28), (2,10), (9,1), (28,0)],
    [(0,29), (2,11), (9,2), (29,0)],
    [(0,30), (2,12), (9,3), (30,0)],
    [(0,31), (3,4), (10,1), (31,0)],
    [(0,32), (3,5), (10,2), (32,0)],
    [(0,33), (3,6), (10,3), (33,0)],
    [(0,34), (3,7), (11,1), (34,0)],
    [(0,35), (3,8), (11,2), (35,0)],
    [(0,36), (3,9), (11,3), (36,0)],
    [(0,37), (3,10), (12,1), (37,0)],
    [(0,38), (3,11), (12,2), (38,0)],
    [(0,39), (3,12), (12,3), (39,0)]
  ]

private theorem wordSplitTable_eq : wordSplitTable = wordSplits := by decide +kernel

def tableMul (s t : CoeffTable) : CoeffTable :=
  wordSplitTable.map fun splits => (splits.map fun (i, j) => tableAt s i * tableAt t j).sum

theorem truncCoeffs_mul (u v : Trunc3) :
    truncCoeffs (u * v) = tableMul (truncCoeffs u) (truncCoeffs v) := by
  change boundedWords.map (fun w => (u * v) w) = _
  unfold tableMul
  rw [wordSplitTable_eq, wordSplits, List.map_map]
  congr 1
  funext w
  rw [TruncAlg.mul_apply, Fin.sum_univ_def]
  simp [Function.comp_def, List.map_map, tableAt_truncCoeffs, takeWord, dropWord]

def tableOne : CoeffTable := 1 :: List.replicate 39 0

theorem truncCoeffs_one : truncCoeffs 1 = tableOne := by decide +kernel

def tableGenerator (i : Fin 3) : CoeffTable :=
  1 :: ((List.finRange 3).map fun j => if i = j then 1 else 0) ++ List.replicate 36 0

def tableGeneratorInv (i : Fin 3) : CoeffTable :=
  boundedWords.map fun w => if w.val = List.replicate w.val.length i then
    if w.val.length % 2 = 0 then 1 else -1 else 0

theorem truncCoeffs_generator (i : Fin 3) :
    truncCoeffs (magnusGen i : Trunc3) = tableGenerator i := by
  fin_cases i <;> decide +kernel

private theorem tableGenerator_mul_inv (i : Fin 3) :
    tableMul (tableGenerator i) (tableGeneratorInv i) = tableOne := by
  fin_cases i <;> decide +kernel

private def inversePolynomial (i : Fin 3) : Trunc3 :=
  ⟨fun w => if w.val = List.replicate w.val.length i then
    if w.val.length % 2 = 0 then 1 else -1 else 0⟩

theorem truncCoeffs_generator_inv (i : Fin 3) :
    truncCoeffs ((magnusGen i)⁻¹ : Trunc3ˣ) = tableGeneratorInv i := by
  have h : (magnusGen i : Trunc3) * inversePolynomial i = 1 := by
    apply truncCoeffs_injective
    rw [truncCoeffs_mul, truncCoeffs_generator, truncCoeffs_one]
    exact tableGenerator_mul_inv i
  have hi : ((magnusGen i)⁻¹ : Trunc3ˣ).val = inversePolynomial i := by
    calc
      _ = ((magnusGen i)⁻¹ : Trunc3ˣ).val * 1 := (mul_one _).symm
      _ = _ := by rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
  exact congrArg truncCoeffs hi

structure UnitTable where
  val : CoeffTable
  inv : CoeffTable

def unitTable (u : Trunc3ˣ) : UnitTable :=
  ⟨truncCoeffs u.val, truncCoeffs u.inv⟩

def unitTableMul (u v : UnitTable) : UnitTable :=
  ⟨tableMul u.val v.val, tableMul v.inv u.inv⟩

def unitTableInv (u : UnitTable) : UnitTable := ⟨u.inv, u.val⟩

def unitTableOne : UnitTable := ⟨tableOne, tableOne⟩

def unitTableGenerator (i : Fin 3) : UnitTable :=
  ⟨tableGenerator i, tableGeneratorInv i⟩

theorem unitTable_one : unitTable 1 = unitTableOne := by
  exact congrArg (fun l => UnitTable.mk l l) truncCoeffs_one

theorem unitTable_inv (u : Trunc3ˣ) : unitTable u⁻¹ = unitTableInv (unitTable u) := rfl

theorem unitTable_mul (u v : Trunc3ˣ) :
    unitTable (u * v) = unitTableMul (unitTable u) (unitTable v) := by
  change UnitTable.mk (truncCoeffs (u.val * v.val)) (truncCoeffs (v.inv * u.inv)) = _
  rw [truncCoeffs_mul, truncCoeffs_mul]
  rfl

theorem unitTable_generator (i : Fin 3) : unitTable (magnusGen i) = unitTableGenerator i := by
  unfold unitTable unitTableGenerator
  rw [truncCoeffs_generator]
  exact congrArg (UnitTable.mk (tableGenerator i)) (truncCoeffs_generator_inv i)
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4
open scoped commutatorElement

def freeNilpotentMagnus (r d : ℕ) :
    FreeNilpotent r d →* (TruncAlg r d)ˣ :=
  QuotientGroup.lift _ (TruncAlg.magnus r d) (by
    intro g hg
    change TruncAlg.magnus r d g = 1
    apply Units.ext
    apply TruncAlg.ext
    intro w
    have hw := magnus_gamma_inIdealPow r d (d + 1) (by omega) g hg w (by omega)
    simpa [TruncAlg.sub_apply, sub_eq_zero] using hw)

@[simp] theorem freeNilpotentMagnus_mk (r d : ℕ) (g : FreeGroup (Fin r)) :
    freeNilpotentMagnus r d (freeNilpotentMk r d g) = TruncAlg.magnus r d g := rfl

theorem freeNilpotentMagnus_projection {r a b : ℕ} (h : a ≤ b) (g : FreeNilpotent r b) :
    freeNilpotentMagnus r a (freeNilpotentProjection r h g) =
      Units.map (TruncAlg.restrict h).toMonoidHom (freeNilpotentMagnus r b g) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective _ g
  apply Units.ext
  apply TruncAlg.ext
  intro w
  exact TruncAlg.magnus_restrict h f w

theorem unitTable_pcCommutator (u v : Trunc3ˣ) :
    unitTable (pcCommutator u v) =
      unitTableMul (unitTableMul (unitTableMul (unitTableInv (unitTable u))
        (unitTableInv (unitTable v))) (unitTable u)) (unitTable v) := by
  simp only [pcCommutator, commutatorElement_def, inv_inv, unitTable_mul, unitTable_inv]

def tableCommutator (u v : UnitTable) : UnitTable :=
  unitTableMul (unitTableMul (unitTableMul (unitTableInv u) (unitTableInv v)) u) v

def pcTable (i : Fin 14) : UnitTable :=
  let x := unitTableGenerator 0
  let y := unitTableGenerator 1
  let z := unitTableGenerator 2
  let a := tableCommutator y x
  let b := tableCommutator z x
  let c := tableCommutator z y
  ![x, y, z, a, b, c, tableCommutator a x, tableCommutator a y,
    tableCommutator b x, tableCommutator b y, tableCommutator b z,
    tableCommutator c x, tableCommutator c y, tableCommutator c z] i

private theorem magnus_of (i : Fin 3) :
    TruncAlg.magnus 3 3 (FreeGroup.of i) = magnusGen i := FreeGroup.lift_apply_of

theorem unitTable_n3Generator (i : Fin 14) :
    unitTable (freeNilpotentMagnus 3 3 (freeNilpotentN3Generator 3 i)) = pcTable i := by
  fin_cases i <;>
    simp only [freeNilpotentN3Generator, freeNilpotentMagnus_mk, n3Generators, pcTable,
      Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, map_pcCommutator,
      unitTable_pcCommutator, magnus_of, unitTable_generator, tableCommutator]

def tablePow (a : UnitTable) : ℕ → UnitTable
  | 0 => unitTableOne
  | n + 1 => unitTableMul (tablePow a n) a

def tableZPow (a : UnitTable) : ℤ → UnitTable
  | .ofNat n => tablePow a n
  | .negSucc n => unitTableInv (tablePow a (n + 1))

theorem unitTable_pow (u : Trunc3ˣ) (n : ℕ) :
    unitTable (u ^ n) = tablePow (unitTable u) n := by
  induction n with
  | zero => rw [pow_zero, unitTable_one, tablePow]
  | succ n ih => rw [pow_succ, unitTable_mul, ih, tablePow]

theorem unitTable_zpow (u : Trunc3ˣ) (n : ℤ) :
    unitTable (u ^ n) = tableZPow (unitTable u) n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, unitTable_pow]; rfl
  | negSucc n => rw [zpow_negSucc, unitTable_inv, unitTable_pow]; rfl

abbrev PcWord := List (Fin 14 × ℤ)

def evalPcWord (d : ℕ) (w : PcWord) : FreeNilpotent 3 d :=
  (w.map fun (i, z) => freeNilpotentN3Generator d i ^ z).prod

def evalPcTable : PcWord → UnitTable
  | [] => unitTableOne
  | (i, z) :: w => unitTableMul (tableZPow (pcTable i) z) (evalPcTable w)

theorem unitTable_evalPcWord (w : PcWord) :
    unitTable (freeNilpotentMagnus 3 3 (evalPcWord 3 w)) = evalPcTable w := by
  induction w with
  | nil => exact unitTable_one
  | cons p w ih =>
    obtain ⟨i, z⟩ := p
    simp only [evalPcWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, unitTable_mul, map_zpow, unitTable_zpow, unitTable_n3Generator, ih]
    rfl

theorem evalPcWord_project {a b : ℕ} (h : a ≤ b) (w : PcWord) :
    freeNilpotentProjection 3 h (evalPcWord b w) = evalPcWord a w := by
  induction w with
  | nil => exact map_one _
  | cons p w ih =>
    obtain ⟨i, z⟩ := p
    simp only [evalPcWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [map_mul, map_zpow, freeNilpotentProjection_n3Generator, ih]

end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4
open scoped commutatorElement

private theorem pcCommutator_inv_swap {G : Type*} [Group G] (x y : G) :
    (pcCommutator x y)⁻¹ = pcCommutator y x := commutatorElement_inv _ _

private theorem pcCommutator_mem_commutator {G : Type*} [Group G] (x y : G) :
    pcCommutator x y ∈ commutator G :=
  Subgroup.commutator_mem_commutator (show x⁻¹ ∈ (⊤ : Subgroup G) by trivial)
    (show y⁻¹ ∈ (⊤ : Subgroup G) by trivial)

private theorem pcTriple_mem_lowerCentralSeries {G : Type*} [Group G] (x y z : G) :
    pcCommutator (pcCommutator x y) z ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  rw [show 2 = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.commutator_mem_commutator ((commutator G).inv_mem (pcCommutator_mem_commutator x y))
    (show z⁻¹ ∈ (⊤ : Subgroup G) by trivial)

abbrev kernel32 := (freeNilpotentProjection 3 (Nat.le_succ 2)).ker
abbrev kernel21 := (freeNilpotentProjection 3 (Nat.le_succ 1)).ker

private def commIndex (i : Fin 3) : Fin 14 := ⟨i.val + 3, by omega⟩
private def tripleIndex (i : Fin 8) : Fin 14 := ⟨i.val + 6, by omega⟩

private def basic (d : ℕ) (i : Fin 3) : FreeNilpotent 3 d := freeNilpotentMk 3 d (FreeGroup.of i)

private def comm (d : ℕ) (i : Fin 3) : FreeNilpotent 3 d :=
  ![pcCommutator (basic d 1) (basic d 0), pcCommutator (basic d 2) (basic d 0),
    pcCommutator (basic d 2) (basic d 1)] i

private theorem generator_comm (d : ℕ) (i : Fin 3) :
    freeNilpotentN3Generator d (commIndex i) = comm d i := by
  fin_cases i <;>
    simp [freeNilpotentN3Generator, n3Generators, commIndex, comm, basic, map_pcCommutator]

private def triple (d : ℕ) (i : Fin 8) : FreeNilpotent 3 d :=
  ![pcCommutator (comm d 0) (basic d 0), pcCommutator (comm d 0) (basic d 1),
    pcCommutator (comm d 1) (basic d 0), pcCommutator (comm d 1) (basic d 1),
    pcCommutator (comm d 1) (basic d 2), pcCommutator (comm d 2) (basic d 0),
    pcCommutator (comm d 2) (basic d 1), pcCommutator (comm d 2) (basic d 2)] i

private theorem generator_triple (d : ℕ) (i : Fin 8) :
    freeNilpotentN3Generator d (tripleIndex i) = triple d i := by
  fin_cases i <;>
    simp [freeNilpotentN3Generator, n3Generators, tripleIndex, triple, comm, basic, map_pcCommutator]

def kernel21Generator (i : Fin 3) : kernel21 :=
  ⟨freeNilpotentN3Generator 2 (commIndex i), by
    unfold kernel21
    rw [freeNilpotentProjection_ker, Subgroup.top_lowerCentralSeries_one, generator_comm]
    fin_cases i <;> exact pcCommutator_mem_commutator _ _⟩

def kernel32Generator (i : Fin 8) : kernel32 :=
  ⟨freeNilpotentN3Generator 3 (tripleIndex i), by
    unfold kernel32
    rw [freeNilpotentProjection_ker, generator_triple]
    fin_cases i <;> exact pcTriple_mem_lowerCentralSeries _ _ _⟩

private theorem kernel21Generator_coe (i : Fin 3) : (kernel21Generator i : FreeNilpotent 3 2) = comm 2 i :=
  generator_comm _ _

private theorem kernel32Generator_coe (i : Fin 8) : (kernel32Generator i : FreeNilpotent 3 3) = triple 3 i :=
  generator_triple _ _

private theorem pcCommutator_basic_mem {d : ℕ} (H : Subgroup (FreeNilpotent 3 d))
    (h : ∀ i, comm d i ∈ H) (i j : Fin 3) :
    pcCommutator (basic d i) (basic d j) ∈ H := by
  have inv (i j : Fin 3) (hab : pcCommutator (basic d i) (basic d j) ∈ H) :
      pcCommutator (basic d j) (basic d i) ∈ H := by
    rw [← pcCommutator_inv_swap]
    exact H.inv_mem hab
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h 0
    | exact h 1
    | exact h 2
    | exact inv _ _ (h 0)
    | exact inv _ _ (h 1)
    | exact inv _ _ (h 2)
    | simp [pcCommutator]

private theorem pcHallWitt {G : Type*} [Group G]
    (hc : ∀ u ∈ commutator G, ∀ v, ⁅u, v⁆ ∈ Subgroup.center G) (x y z : G) :
    pcCommutator (pcCommutator y x) z =
      pcCommutator (pcCommutator z x) y * (pcCommutator (pcCommutator z y) x)⁻¹ := by
  have hmul {u : G} (hu : u ∈ commutator G) (a b : G) : ⁅u, a * b⁆ = ⁅u, a⁆ * ⁅u, b⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅u, a⁆,
      Subgroup.mem_center_iff.mp (hc u hu b) a]
    simp [mul_assoc]
  have hconj {u : G} (hu : u ∈ commutator G) (a b : G) : ⁅u, a * b * a⁻¹⁆ = ⁅u, b⁆ := by
    have hh : ⁅u, a⁆ * ⁅u, a⁻¹⁆ = 1 := by rw [← hmul hu, mul_inv_cancel, commutatorElement_one_right]
    rw [hmul hu, hmul hu, Subgroup.mem_center_iff.mp (hc u hu b) ⁅u, a⁆, mul_assoc, hh, mul_one]
  have hinv {u : G} (hu : u ∈ commutator G) (a : G) : ⁅u⁻¹, a⁆ = ⁅u, a⁆⁻¹ := by
    rw [commutatorElement_inv_left, ← commutatorElement_inv]
    have hv := (Subgroup.center G).inv_mem (hc u hu a)
    rw [Subgroup.mem_center_iff.mp hv u⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  have hmem (a b : G) : ⁅a, b⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (show a ∈ (⊤ : Subgroup G) by trivial) (show b ∈ (⊤ : Subgroup G) by trivial)
  have h := commutatorElement_commutatorElement_conj_mul y⁻¹ x⁻¹ z⁻¹
  rw [hconj (hmem y⁻¹ x⁻¹), hconj (hmem x⁻¹ z⁻¹), hconj (hmem z⁻¹ y⁻¹),
    ← commutatorElement_inv z⁻¹ x⁻¹, hinv (hmem z⁻¹ x⁻¹)] at h
  simp only [pcCommutator, hinv (hmem y⁻¹ x⁻¹), hinv (hmem z⁻¹ x⁻¹), hinv (hmem z⁻¹ y⁻¹), inv_inv]
  calc
    ⁅⁅y⁻¹, x⁻¹⁆, z⁻¹⁆⁻¹ = ⁅⁅y⁻¹, x⁻¹⁆, z⁻¹⁆⁻¹ * 1 := by rw [mul_one]
    _ = _ := by rw [← h]; group

private theorem pcCommutator_missing :
    pcCommutator (freeNilpotentN3Generator 3 3) (freeNilpotentN3Generator 3 2) =
      freeNilpotentN3Generator 3 9 * (freeNilpotentN3Generator 3 11)⁻¹ := by
  change pcCommutator (comm 3 0) (basic 3 2) = triple 3 3 * (triple 3 5)⁻¹
  apply pcHallWitt (x := basic 3 0) (y := basic 3 1) (z := basic 3 2)
  intro a ha b
  apply freeNilpotentProjection_ker_central 3 2
  rw [freeNilpotentProjection_ker]
  change ⁅a, b⁆ ∈ ⁅commutator (FreeNilpotent 3 3), (⊤ : Subgroup (FreeNilpotent 3 3))⁆
  exact Subgroup.commutator_mem_commutator ha (show b ∈ (⊤ : Subgroup _) by trivial)

private theorem triple_basic_mem (H : Subgroup (FreeNilpotent 3 3))
    (h : ∀ i, triple 3 i ∈ H) (i j : Fin 3) :
    pcCommutator (comm 3 i) (basic 3 j) ∈ H := by
  have missing :
      pcCommutator (comm 3 0) (basic 3 2) = triple 3 3 * (triple 3 5)⁻¹ := by
    rw [← generator_comm, ← generator_triple, ← generator_triple]
    exact pcCommutator_missing
  have missingMem : pcCommutator (comm 3 0) (basic 3 2) ∈ H :=
    missing ▸ H.mul_mem (h 3) (H.inv_mem (h 5))
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h 0
    | exact h 1
    | exact h 2
    | exact h 3
    | exact h 4
    | exact h 5
    | exact h 6
    | exact h 7
    | exact missingMem

private theorem pcTriple_basic_mem (H : Subgroup (FreeNilpotent 3 3)) [H.Normal]
    (h : ∀ i, triple 3 i ∈ H) (i j k : Fin 3) :
    pcCommutator (pcCommutator (basic 3 i) (basic 3 j)) (basic 3 k) ∈ H := by
  have inv (i j : Fin 3)
      (hab : pcCommutator (pcCommutator (basic 3 i) (basic 3 j)) (basic 3 k) ∈ H) :
      pcCommutator (pcCommutator (basic 3 j) (basic 3 i)) (basic 3 k) ∈ H := by
    let π := QuotientGroup.mk' H
    have hc : Commute (π (pcCommutator (basic 3 i) (basic 3 j))) (π (basic 3 k)) := by
      apply (pcCommutator_eq_one_iff _ _).mp
      rw [← map_pcCommutator]
      exact (QuotientGroup.eq_one_iff _).mpr hab
    apply (QuotientGroup.eq_one_iff _).mp
    change π (pcCommutator (pcCommutator (basic 3 j) (basic 3 i)) (basic 3 k)) = 1
    rw [← pcCommutator_inv_swap (basic 3 i) (basic 3 j), map_pcCommutator, map_inv]
    exact (pcCommutator_eq_one_iff _ _).mpr hc.inv_left
  fin_cases i <;> fin_cases j
  all_goals first
    | exact triple_basic_mem _ h 0 k
    | exact triple_basic_mem _ h 1 k
    | exact triple_basic_mem _ h 2 k
    | exact inv _ _ (triple_basic_mem _ h 0 k)
    | exact inv _ _ (triple_basic_mem _ h 1 k)
    | exact inv _ _ (triple_basic_mem _ h 2 k)
    | simp [pcCommutator]

private theorem closure_eq_top_of_coe {G : Type*} [Group G] (K : Subgroup G) {I : Type*}
    (g : I → K) (h : K ≤ Subgroup.closure (Set.range fun i => (g i : G))) :
    Subgroup.closure (Set.range g) = ⊤ := by
  apply Subgroup.map_injective (f := K.subtype) Subtype.val_injective
  apply le_antisymm
  · exact Subgroup.map_mono le_top
  · rintro x ⟨y, _, rfl⟩
    rw [K.subtype.map_closure, ← Set.range_comp]
    exact h y.property

private theorem normal_of_central {G : Type*} [Group G] {H : Subgroup G}
    (h : H ≤ Subgroup.center G) : H.Normal := by
  constructor
  intro x hx g
  rw [Subgroup.mem_center_iff.mp (h hx) g, mul_assoc, mul_inv_cancel, mul_one]
  exact hx

theorem kernel21_generators_closure : Subgroup.closure (Set.range kernel21Generator) = ⊤ := by
  apply closure_eq_top_of_coe
  let H := Subgroup.closure (Set.range fun i => (kernel21Generator i : FreeNilpotent 3 2))
  have hK : H ≤ kernel21 := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (kernel21Generator i).property
  let : H.Normal := normal_of_central (hK.trans (freeNilpotentProjection_ker_central 3 1))
  change (freeNilpotentProjection 3 (Nat.le_succ 1)).ker ≤ H
  rw [freeNilpotentProjection_ker, Subgroup.top_lowerCentralSeries_one]
  apply commutator_le_of_generators _ (freeNilpotent_generators_closure 3 2) H
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  apply pcCommutator_basic_mem H _ i j
  intro l
  exact Subgroup.subset_closure ⟨l, kernel21Generator_coe l⟩

theorem kernel32_generators_closure : Subgroup.closure (Set.range kernel32Generator) = ⊤ := by
  apply closure_eq_top_of_coe
  let H := Subgroup.closure (Set.range fun i => (kernel32Generator i : FreeNilpotent 3 3))
  have hK : H ≤ kernel32 := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (kernel32Generator i).property
  let : H.Normal := normal_of_central (hK.trans (freeNilpotentProjection_ker_central 3 2))
  change (freeNilpotentProjection 3 (Nat.le_succ 2)).ker ≤ H
  rw [freeNilpotentProjection_ker]
  apply lowerCentralSeries_two_le_of_generators _ (freeNilpotent_generators_closure 3 3) H
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  apply pcTriple_basic_mem H _ i j k
  intro l
  exact Subgroup.subset_closure ⟨l, kernel32Generator_coe l⟩
end OMA.Mo288986

namespace OMA.Mo288986

private def binaryCoeffTable (data : ℕ) : CoeffTable :=
  let width := (data &&& 7) + 1
  (List.range 40).map fun i =>
    let x := ((data >>> 3) >>> (width * i)) &&& ((1 <<< width) - 1)
    if x % 2 = 0 then (x / 2 : ℕ) else -(Int.ofNat (x / 2 + 1))

def pcTableLiteral (i : Fin 14) : UnitTable :=
  let (val, inv) := ([
    (0x51,0x20001031),
    (0x111,0x80000000100091),
    (0x411,0x200000000000010000211),
    (0x24000900042011,0x42001080024011),
    (0x20400000020401008011,0x40200000040200810011),
    (0x90002400000004200011,0x108004200000002400011),
    (0x1001900000011,0x200020200000000012),
    (0x44000040000000000012,0x46004000000011),
    (0x40000060400000011,0x1000000004001000000000012),
    (0x100810080000000011,0x81008100000000011),
    (0x40100000000040000000000000012,0x40600000400000000011),
    (0x1000800090000000011,0x801000108000000011),
    (0x4006400000000000011,0x1000101000000000000000000012),
    (0x220000200000000000000000000012,0x118010000000000000011)
  ][i.val]?).getD (17,17)
  ⟨binaryCoeffTable val, binaryCoeffTable inv⟩

private theorem unitTable_ext {s t : UnitTable} (hv : s.val = t.val) (hi : s.inv = t.inv) :
    s = t := by cases s; cases t; congr

set_option maxHeartbeats 8000000 in
theorem pcTable_eq_literal (i : Fin 14) : pcTable i = pcTableLiteral i := by
  apply unitTable_ext <;> fin_cases i <;> decide +kernel
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4

private theorem kernel_magnus_top (r k : ℕ) (g : (freeNilpotentProjection r (Nat.le_succ k)).ker) :
    TruncAlg.InIdealPow (k + 1) ((freeNilpotentMagnus r (k + 1) g.val : TruncAlg r (k + 1)) - 1) := by
  obtain ⟨f, hf⟩ := QuotientGroup.mk'_surjective _ g.val
  rw [← hf, freeNilpotentMagnus_mk]
  have hg := g.property
  change freeNilpotentProjection r (Nat.le_succ k) g.val = 1 at hg
  rw [← hf, freeNilpotentProjection_mk] at hg
  exact magnus_gamma_inIdealPow r (k + 1) (k + 1) (by omega) f
    ((QuotientGroup.eq_one_iff f).mp hg)

private def kernelCoefficient (r k : ℕ) (w : {w : List (Fin r) // w.length ≤ k + 1})
    (hw : w.val.length = k + 1) :
    (freeNilpotentProjection r (Nat.le_succ k)).ker →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd
    (((freeNilpotentMagnus r (k + 1) g.val : TruncAlg r (k + 1)) - 1) w)
  map_one' := by
    change Multiplicative.ofAdd (((freeNilpotentMagnus r (k + 1) 1 : TruncAlg r (k + 1)) - 1) w) = _
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change ((freeNilpotentMagnus r (k + 1) (x.val * y.val) : TruncAlg r (k + 1)) - 1) w = _
    rw [map_mul]
    exact (TruncAlg.mul_sub_one_lead (by omega) (kernel_magnus_top r k x)
      (kernel_magnus_top r k y)).2 _ hw

private def word21 (i : Fin 3) : {w : List (Fin 3) // w.length = 2} :=
  ![⟨[0, 1], rfl⟩, ⟨[0, 2], rfl⟩, ⟨[1, 2], rfl⟩] i

private def word32 (i : Fin 8) : {w : List (Fin 3) // w.length = 3} :=
  ![⟨[0, 0, 1], rfl⟩, ⟨[0, 1, 1], rfl⟩, ⟨[0, 0, 2], rfl⟩, ⟨[0, 2, 1], rfl⟩,
    ⟨[0, 2, 2], rfl⟩, ⟨[0, 1, 2], rfl⟩, ⟨[1, 1, 2], rfl⟩, ⟨[1, 2, 2], rfl⟩] i

private def coefficients (k : ℕ) {n : ℕ} (words : Fin n → {w : List (Fin 3) // w.length = k + 1}) :
    (freeNilpotentProjection 3 (Nat.le_succ k)).ker →* Multiplicative (Fin n → ℤ) where
  toFun g := Multiplicative.ofAdd fun i =>
    (kernelCoefficient 3 k ⟨(words i).val, (words i).property.le⟩ (words i).property g).toAdd
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    exact congrArg Multiplicative.toAdd (map_one (kernelCoefficient 3 k _ (words i).property))
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    funext i
    exact congrArg Multiplicative.toAdd (map_mul (kernelCoefficient 3 k _ (words i).property) g h)

private theorem coefficients_apply (k : ℕ) {n : ℕ}
    (words : Fin n → {w : List (Fin 3) // w.length = k + 1})
    (g : (freeNilpotentProjection 3 (Nat.le_succ k)).ker) (i : Fin n) :
    (coefficients k words g).toAdd i =
      (freeNilpotentMagnus 3 (k + 1) g.val : TruncAlg 3 (k + 1))
        ⟨(words i).val, (words i).property.le⟩ := by
  have hn : (words i).val ≠ [] := by
    intro h
    have := (words i).property
    rw [h] at this
    simp at this
  change (_ - (1 : TruncAlg 3 (k + 1))) _ = _
  rw [TruncAlg.sub_apply, TruncAlg.one_apply, if_neg hn, sub_zero]

private def adjusted32 : (Fin 8 → ℤ) →+ (Fin 8 → ℤ) where
  toFun v := ![v 0, -v 1, v 2, -v 3 - v 5, -v 4, v 5, v 6, -v 7]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' u v := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> abel

private def coordinate21 : kernel21 →* Multiplicative (Fin 3 → ℤ) :=
  ((- AddMonoidHom.id (Fin 3 → ℤ)).toMultiplicative).comp (coefficients 1 word21)

private def coordinate32 : kernel32 →* Multiplicative (Fin 8 → ℤ) :=
  adjusted32.toMultiplicative.comp (coefficients 2 word32)

private theorem coefficient_table32 (i j : Fin 8) :
    (coefficients 2 word32 (kernel32Generator j)).toAdd i =
      tableAt (pcTableLiteral (⟨j.val + 6, by omega⟩ : Fin 14)).val
        (tableIndex ⟨(word32 i).val, (word32 i).property.le⟩) := by
  rw [coefficients_apply, ← tableAt_truncCoeffs]
  have h := congrArg UnitTable.val (unitTable_n3Generator (⟨j.val + 6, by omega⟩ : Fin 14))
  rw [pcTable_eq_literal] at h
  exact congrArg (fun t => tableAt t _) h

private theorem coefficient_table21 (i j : Fin 3) :
    (coefficients 1 word21 (kernel21Generator j)).toAdd i =
      tableAt (pcTableLiteral (⟨j.val + 3, by omega⟩ : Fin 14)).val
        (tableIndex ⟨(word21 i).val, by rw [(word21 i).property]; decide⟩) := by
  rw [coefficients_apply]
  have hk : (kernel21Generator j).val =
      freeNilpotentProjection 3 (show 2 ≤ 3 by decide)
        (freeNilpotentN3Generator 3 ⟨j.val + 3, by omega⟩) := rfl
  rw [hk, freeNilpotentMagnus_projection]
  change ((freeNilpotentMagnus 3 3 (freeNilpotentN3Generator 3 ⟨j.val + 3, by omega⟩)) : Trunc3) _ = _
  rw [← tableAt_truncCoeffs]
  have h := congrArg UnitTable.val (unitTable_n3Generator (⟨j.val + 3, by omega⟩ : Fin 14))
  rw [pcTable_eq_literal] at h
  exact congrArg (fun t => tableAt t _) h

private theorem coordinate21_generator (j : Fin 3) :
    coordinate21 (kernel21Generator j) = Multiplicative.ofAdd (Pi.single j (1 : ℤ)) := by
  apply Multiplicative.toAdd.injective
  funext i
  change -(coefficients 1 word21 (kernel21Generator j)).toAdd i = _
  rw [coefficient_table21]
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem coordinate32_generator (j : Fin 8) :
    coordinate32 (kernel32Generator j) = Multiplicative.ofAdd (Pi.single j (1 : ℤ)) := by
  apply Multiplicative.toAdd.injective
  funext i
  change adjusted32 ((coefficients 2 word32 (kernel32Generator j)).toAdd) i = _
  have heq : (coefficients 2 word32 (kernel32Generator j)).toAdd =
      fun k => tableAt (pcTableLiteral (⟨j.val + 6, by omega⟩ : Fin 14)).val
        (tableIndex ⟨(word32 k).val, (word32 k).property.le⟩) :=
    funext fun k => coefficient_table32 k j
  rw [heq]
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem basisEquiv_exists {G : Type*} [CommGroup G] {n : ℕ} (g : Fin n → G)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (c : G →* Multiplicative (Fin n → ℤ))
    (hc : ∀ i, c (g i) = Multiplicative.ofAdd (Pi.single i (1 : ℤ))) :
    Function.Injective c ∧ ∃ e : Multiplicative (Fin n → ℤ) ≃* G,
      ∀ i, e (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = g i := by
  let ab : FreeAbelianGroup (Fin n) ≃+ (Fin n → ℤ) :=
    (FreeAbelianGroup.equivFinsupp (Fin n)).trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv
  have hab (i : Fin n) : ab (FreeAbelianGroup.of i) = Pi.single i (1 : ℤ) := by
    change Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)
      (FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of i)) = _
    rw [FreeAbelianGroup.toFinsupp_of, Finsupp.linearEquivFunOnFinite_single]
  let f : FreeAbelianGroup (Fin n) →+ Additive G := FreeAbelianGroup.lift fun i => Additive.ofMul (g i)
  let fm : Multiplicative (FreeAbelianGroup (Fin n)) →* G := f.toMultiplicativeLeft
  have hfm (i : Fin n) : fm (Multiplicative.ofAdd (FreeAbelianGroup.of i)) = g i := by
    change (f (FreeAbelianGroup.of i)).toMul = g i
    rw [show f (FreeAbelianGroup.of i) = Additive.ofMul (g i) from
      FreeAbelianGroup.lift_apply_of (fun i => Additive.ofMul (g i)) i]
    rfl
  have hs : Function.Surjective fm := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hg, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, hfm i⟩
  have hl : (c.comp fm).toAdditive = ab.toAddMonoidHom := by
    apply FreeAbelianGroup.lift_ext
    intro i
    change (c (fm (Multiplicative.ofAdd (FreeAbelianGroup.of i)))).toAdd = ab (FreeAbelianGroup.of i)
    rw [hfm, hc, hab]
    rfl
  have hi : Function.Injective fm := by
    intro x y h
    apply ab.injective
    have hh := congrArg (fun g : G => (c g).toAdd) h
    change (c.comp fm).toAdditive x.toAdd = (c.comp fm).toAdditive y.toAdd at hh
    rw [hl] at hh
    exact hh
  let em : Multiplicative (Fin n → ℤ) ≃* Multiplicative (FreeAbelianGroup (Fin n)) :=
    { toEquiv := ab.symm.toEquiv, map_mul' := ab.symm.map_add }
  refine ⟨?_, em.trans (MulEquiv.ofBijective fm ⟨hi, hs⟩), fun i => ?_⟩
  · intro x y h
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    have hh := congrArg Multiplicative.toAdd h
    change (c.comp fm).toAdditive a.toAdd = (c.comp fm).toAdditive b.toAdd at hh
    rw [hl] at hh
    exact congrArg fm (ab.injective hh)
  · change fm (Multiplicative.ofAdd (ab.symm (Pi.single i (1 : ℤ)))) = g i
    rw [← hab, AddEquiv.symm_apply_apply, hfm]

private abbrev centralCommGroup {G : Type*} [Group G] (K : Subgroup G) (h : K ≤ Subgroup.center G) :
    CommGroup K :=
  { (inferInstance : Group K) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (h b.property) a.val) }

private theorem kernel21Lattice_exists :
    ∃ e : Multiplicative (Fin 3 → ℤ) ≃* kernel21,
      ∀ i, e (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = kernel21Generator i := by
  let : CommGroup kernel21 := centralCommGroup _ (freeNilpotentProjection_ker_central 3 1)
  exact (basisEquiv_exists kernel21Generator kernel21_generators_closure coordinate21 coordinate21_generator).2

private theorem kernel32Lattice_exists :
    ∃ e : Multiplicative (Fin 8 → ℤ) ≃* kernel32,
      ∀ i, e (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = kernel32Generator i := by
  let : CommGroup kernel32 := centralCommGroup _ (freeNilpotentProjection_ker_central 3 2)
  exact (basisEquiv_exists kernel32Generator kernel32_generators_closure coordinate32 coordinate32_generator).2

noncomputable def kernel21Lattice : Multiplicative (Fin 3 → ℤ) ≃* kernel21 :=
  Classical.choose kernel21Lattice_exists

noncomputable def kernel32Lattice : Multiplicative (Fin 8 → ℤ) ≃* kernel32 :=
  Classical.choose kernel32Lattice_exists

@[simp] theorem kernel21Lattice_generator (i : Fin 3) :
    kernel21Lattice (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = kernel21Generator i :=
  Classical.choose_spec kernel21Lattice_exists i

@[simp] theorem kernel32Lattice_generator (i : Fin 8) :
    kernel32Lattice (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) = kernel32Generator i :=
  Classical.choose_spec kernel32Lattice_exists i
private theorem magnus_aug_quotient (d : ℕ) (g : FreeNilpotent 3 d) :
    TruncAlg.InIdealPow 1 (((freeNilpotentMagnus 3 d g : (TruncAlg 3 d)ˣ) : TruncAlg 3 d) - 1) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
  exact TruncAlg.magnus_aug 3 d g

private def degreeOneMagnus : FreeNilpotent 3 1 →* Multiplicative (Fin 3 → ℤ) where
  toFun g := Multiplicative.ofAdd fun i =>
    ((freeNilpotentMagnus 3 1 g : TruncAlg 3 1) - 1) ⟨[i], by simp⟩
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change ((freeNilpotentMagnus 3 1 1 : TruncAlg 3 1) - 1) ⟨[i], by simp⟩ = 0
    simp
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    funext i
    change ((freeNilpotentMagnus 3 1 (g * h) : TruncAlg 3 1) - 1) ⟨[i], by simp⟩ = _
    rw [map_mul]
    exact (TruncAlg.mul_sub_one_lead le_rfl (magnus_aug_quotient 1 g)
      (magnus_aug_quotient 1 h)).2 ⟨[i], by simp⟩ (by simp)

private theorem degreeOneMagnus_eq (g : FreeNilpotent 3 1) : degreeOneMagnus g = freeNilpotentOneEquiv 3 g := by
  have h : degreeOneMagnus.comp (freeNilpotentMk 3 1) =
      (freeNilpotentOneEquiv 3).toMonoidHom.comp (freeNilpotentMk 3 1) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, freeNilpotentOneEquiv_generator]
    apply Multiplicative.toAdd.injective
    funext j
    change ((freeNilpotentMagnus 3 1 (freeNilpotentMk 3 1 (FreeGroup.of i)) : TruncAlg 3 1) - 1)
        ⟨[j], by simp⟩ = Pi.single (M := fun _ : Fin 3 => ℤ) i 1 j
    rw [freeNilpotentMagnus_mk, TruncAlg.magnus, FreeGroup.lift_apply_of]
    change ((1 + TruncAlg.gen i : TruncAlg 3 1) - 1) ⟨[j], by simp⟩ = _
    rw [add_comm 1, add_sub_cancel_right]
    change (if [j] = [i] then (1 : ℤ) else 0) = _
    simp only [List.cons.injEq, and_true]
    by_cases hji : j = i
    · subst j; simp
    · simp [hji, Pi.single_eq_of_ne]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ g
  exact DFunLike.congr_fun h g

private theorem magnusInjective31 : Function.Injective (freeNilpotentMagnus 3 1) := by
  intro x y h
  apply (freeNilpotentOneEquiv 3).injective
  rw [← degreeOneMagnus_eq, ← degreeOneMagnus_eq]
  apply Multiplicative.toAdd.injective
  funext i
  change ((freeNilpotentMagnus 3 1 x : TruncAlg 3 1) - 1) ⟨[i], by simp⟩ =
    ((freeNilpotentMagnus 3 1 y : TruncAlg 3 1) - 1) ⟨[i], by simp⟩
  rw [h]

private theorem magnus_injective_step (k : ℕ)
    (c : (freeNilpotentProjection 3 (Nat.le_succ k)).ker →* Multiplicative (Fin m → ℤ))
    (hc : Function.Injective c)
    (hcoord : ∀ g, freeNilpotentMagnus 3 (k + 1) g.val = 1 → c g = 1)
    (hprev : Function.Injective (freeNilpotentMagnus 3 k)) :
    Function.Injective (freeNilpotentMagnus 3 (k + 1)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  refine le_antisymm ?_ bot_le
  intro g hg
  change freeNilpotentMagnus 3 (k + 1) g = 1 at hg
  have hp : freeNilpotentProjection 3 (Nat.le_succ k) g = 1 := by
    apply hprev
    rw [freeNilpotentMagnus_projection, hg, map_one, map_one]
  have h := hc ((hcoord ⟨g,hp⟩ hg).trans (map_one c).symm)
  exact (Subgroup.mem_bot).mpr (congrArg Subtype.val h)

private theorem coefficients_eq_one {k m : ℕ} (w : Fin m → {w : List (Fin 3) // w.length = k + 1})
    (g : (freeNilpotentProjection 3 (Nat.le_succ k)).ker)
    (hg : freeNilpotentMagnus 3 (k + 1) g.val = 1) : coefficients k w g = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  rw [coefficients_apply, hg]
  change (1 : TruncAlg 3 (k + 1)) ⟨(w i).val, le_of_eq (w i).property⟩ = 0
  rw [TruncAlg.one_apply, if_neg]
  intro h
  have hw := (w i).property
  rw [h] at hw
  simp at hw

private theorem magnusInjective32 : Function.Injective (freeNilpotentMagnus 3 2) := by
  let : CommGroup kernel21 := centralCommGroup _ (freeNilpotentProjection_ker_central 3 1)
  have hc := (basisEquiv_exists kernel21Generator kernel21_generators_closure coordinate21 coordinate21_generator).1
  refine magnus_injective_step 1 coordinate21 hc (fun g hg => ?_) magnusInjective31
  unfold coordinate21
  rw [MonoidHom.comp_apply, coefficients_eq_one _ g hg, map_one]

private theorem magnusInjective33 : Function.Injective (freeNilpotentMagnus 3 3) := by
  let : CommGroup kernel32 := centralCommGroup _ (freeNilpotentProjection_ker_central 3 2)
  have hc := (basisEquiv_exists kernel32Generator kernel32_generators_closure coordinate32 coordinate32_generator).1
  refine magnus_injective_step 2 coordinate32 hc (fun g hg => ?_) magnusInjective32
  unfold coordinate32
  rw [MonoidHom.comp_apply, coefficients_eq_one _ g hg, map_one]

theorem eq_of_unitTable_eq {u v : FreeNilpotent 3 3}
    (h : (unitTable (freeNilpotentMagnus 3 3 u)).val =
      (unitTable (freeNilpotentMagnus 3 3 v)).val) : u = v :=
  magnusInjective33 (Units.ext (truncCoeffs_injective h))

end OMA.Mo288986

namespace OMA.Mo288986

section GradedRows

variable {R : Type*} [Ring R]
variable {A : Type*} [AddCommGroup A] [Module R A]
variable {I : Type*}

abbrev RowBlock (p : I → ℕ) (j : ℕ) := {i : I // p i = j}

noncomputable def rowRestrict (p : I → ℕ) (j : ℕ) : (I →₀ A) →ₗ[R] RowBlock p j →₀ A :=
  Finsupp.lsubtypeDomain (R := R) {i | p i = j}

noncomputable def rowInclude (p : I → ℕ) (j : ℕ) : (RowBlock p j →₀ A) →ₗ[R] I →₀ A :=
  Finsupp.lmapDomain A R Subtype.val

@[simp] theorem rowRestrict_apply (p : I → ℕ) (j : ℕ) (x : I →₀ A) (i : RowBlock p j) :
    rowRestrict (R := R) p j x i = x i.val := rfl

theorem rowInclude_apply (p : I → ℕ) (j : ℕ) (x : RowBlock p j →₀ A) (i : I) :
    rowInclude (R := R) p j x i = if h : p i = j then x ⟨i, h⟩ else 0 := by
  classical
  change Finsupp.mapDomain Subtype.val x i = _
  by_cases h : p i = j
  · rw [dif_pos h]
    exact Finsupp.mapDomain_apply Subtype.val_injective x ⟨i, h⟩
  · rw [dif_neg h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨a, rfl⟩
    exact h a.property

@[simp] theorem rowRestrict_rowInclude (p : I → ℕ) (j : ℕ) (x : RowBlock p j →₀ A) :
    rowRestrict (R := R) p j (rowInclude (R := R) p j x) = x := by
  ext i
  rw [rowRestrict_apply, rowInclude_apply, dif_pos i.property]

def rowFiltration (p : I → ℕ) (j : ℕ) : Submodule R (I →₀ A) :=
  Finsupp.supported A R {i | p i < j}

theorem mem_rowFiltration_iff (p : I → ℕ) (j : ℕ) (x : I →₀ A) :
    x ∈ rowFiltration (R := R) p j ↔ ∀ i, j ≤ p i → x i = 0 := by
  rw [rowFiltration, Finsupp.mem_supported']
  simp

theorem rowFiltration_zero (p : I → ℕ) : rowFiltration (A := A) (R := R) p 0 = ⊥ := by
  rw [rowFiltration, show {i | p i < 0} = ∅ by simp, Finsupp.supported_empty]

theorem rowFiltration_eq_top (p : I → ℕ) (j : ℕ) (h : ∀ i, p i < j) :
    rowFiltration (A := A) (R := R) p j = ⊤ := by
  rw [rowFiltration, show {i | p i < j} = Set.univ by simpa [Set.eq_univ_iff_forall], Finsupp.supported_univ]

theorem rowInclude_mem_filtration (p : I → ℕ) (j : ℕ) (x : RowBlock p j →₀ A) :
    rowInclude (R := R) p j x ∈ rowFiltration (R := R) p (j + 1) := by
  rw [mem_rowFiltration_iff]
  intro i hi
  rw [rowInclude_apply, dif_neg (by omega)]

theorem sub_rowInclude_rowRestrict_mem (p : I → ℕ) (j : ℕ) {x : I →₀ A}
    (hx : x ∈ rowFiltration (R := R) p (j + 1)) :
    x - rowInclude (R := R) p j (rowRestrict (R := R) p j x) ∈ rowFiltration (R := R) p j := by
  rw [mem_rowFiltration_iff] at hx ⊢
  intro i hi
  by_cases hij : p i = j
  · simp [rowInclude_apply, hij]
  · simp [rowInclude_apply, hij, hx i (by omega)]

theorem rowRestrict_eq_zero_of_mem (p : I → ℕ) (j : ℕ) {x : I →₀ A}
    (hx : x ∈ rowFiltration (R := R) p j) : rowRestrict (R := R) p j x = 0 := by
  rw [mem_rowFiltration_iff] at hx
  ext i
  exact hx _ i.property.ge

variable {J : Type*}

theorem map_rowFiltration_of_columns (p : I → ℕ) (q : J → ℕ)
    (d : (I →₀ A) →ₗ[R] J →₀ A)
    (h : ∀ i a, d (Finsupp.single i a) ∈ rowFiltration (R := R) q (p i + 1))
    (j : ℕ) {x : I →₀ A} (hx : x ∈ rowFiltration (R := R) p j) :
    d x ∈ rowFiltration (R := R) q j := by
  have hm := (Finsupp.mem_supported R x).mp hx
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro i hi
  have hp : p i < j := hm hi
  exact Finsupp.supported_mono (fun _ hw => Nat.lt_of_lt_of_le hw hp) (h i (x i))

noncomputable def rowBlockMap (p : I → ℕ) (q : J → ℕ)
    (d : (I →₀ A) →ₗ[R] J →₀ A) (j : ℕ) : (RowBlock p j →₀ A) →ₗ[R] RowBlock q j →₀ A :=
  (rowRestrict q j).comp (d.comp (rowInclude p j))

theorem rowRestrict_eq_block (p : I → ℕ) (q : J → ℕ)
    (d : (I →₀ A) →ₗ[R] J →₀ A)
    (h : ∀ j, ∀ x ∈ rowFiltration (R := R) p j, d x ∈ rowFiltration (R := R) q j)
    (j : ℕ) {x : I →₀ A} (hx : x ∈ rowFiltration (R := R) p (j + 1)) :
    rowRestrict (R := R) q j (d x) = rowBlockMap p q d j (rowRestrict (R := R) p j x) := by
  have hz := rowRestrict_eq_zero_of_mem (R := R) q j
    (h j _ (sub_rowInclude_rowRestrict_mem p j hx))
  simp only [map_sub, sub_eq_zero] at hz
  exact hz

end GradedRows

section ExactGradedRows

variable {A : Type*} [AddCommGroup A]
variable {I J K : Type*}
variable {QL QM QN : Type*} [AddCommGroup QL] [AddCommGroup QM] [AddCommGroup QN]

theorem exact_of_row_blocks
    (pL : I → ℕ) (pM : J → ℕ) (pN : K → ℕ) (m : ℕ) (hM : ∀ i, pM i ≤ m)
    (d : (I →₀ A) →ₗ[ℤ] J →₀ A) (e : (J →₀ A) →ₗ[ℤ] K →₀ A) (he : e.comp d = 0)
    (qd : QL →ₗ[ℤ] QM) (qe : QM →ₗ[ℤ] QN) (hq : Function.Exact qd qe)
    (πL : (I →₀ A) →ₗ[ℤ] QL) (πM : (J →₀ A) →ₗ[ℤ] QM) (πN : (K →₀ A) →ₗ[ℤ] QN)
    (hsurj : Function.Surjective πL) (hd : πM.comp d = qd.comp πL) (he' : πN.comp e = qe.comp πM)
    (hL : ∀ x ∈ rowFiltration (R := ℤ) pL (m + 1), πL x = 0)
    (hP : ∀ x, πM (rowInclude (R := ℤ) pM m (rowRestrict (R := ℤ) pM m x)) = πM x)
    (hdf : ∀ j, ∀ x ∈ rowFiltration (R := ℤ) pL j, d x ∈ rowFiltration (R := ℤ) pM j)
    (hef : ∀ j, ∀ x ∈ rowFiltration (R := ℤ) pM j, e x ∈ rowFiltration (R := ℤ) pN j)
    (hblocks : ∀ j < m, Function.Exact (rowBlockMap pL pM d j) (rowBlockMap pM pN e j))
    (htop : Function.Exact (rowBlockMap pL pM d m) (πM.comp (rowInclude pM m))) :
    Function.Exact d e := by
  refine exact_of_quotient_and_filtered_kernel d e he qd qe hq πL πM πN hsurj hd he'
    (rowFiltration (R := ℤ) pM) (m + 1) (rowFiltration_zero pM) ?_ ?_
  · rw [rowFiltration_eq_top _ _ (fun i => Nat.lt_succ_of_le (hM i))]
    exact le_top
  · intro j hj x hx hex hπx
    have hjm : j ≤ m := Nat.le_of_lt_succ hj
    have hp : ∃ a, rowBlockMap pL pM d j a = rowRestrict (R := ℤ) pM j x := by
      rcases lt_or_eq_of_le hjm with hj' | rfl
      · apply (hblocks j hj' _).mp
        rw [← rowRestrict_eq_block pM pN e hef j hx, hex, map_zero]
      · apply (htop _).mp
        exact (hP x).trans hπx
    obtain ⟨a, ha⟩ := hp
    let y := rowInclude (R := ℤ) pL j a
    have hy : y ∈ rowFiltration (R := ℤ) pL (j + 1) := rowInclude_mem_filtration _ _ _
    have hyq := hL y (Finsupp.supported_mono (fun _ h => Nat.lt_of_lt_of_le h (Nat.succ_le_succ hjm)) hy)
    refine ⟨y, hyq, ?_⟩
    have hxy := (rowFiltration (R := ℤ) pM (j + 1)).sub_mem hx (hdf _ _ hy)
    have hz : rowRestrict (R := ℤ) pM j (x - d y) = 0 := by
      rw [map_sub, rowRestrict_eq_block pL pM d hdf j hy, show rowRestrict (R := ℤ) pL j y = a
        from rowRestrict_rowInclude _ _ _, ha, sub_self]
    simpa only [hz, map_zero, sub_zero] using sub_rowInclude_rowRestrict_mem pM j hxy

end ExactGradedRows
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open Finsupp
open CategoryTheory

abbrev SparseTerm := ℕ × ℕ × ℤ

private noncomputable def decodeTerm {G I : Type*} [Group G]
    (row : ℕ → I) (word : ℕ → G) (t : SparseTerm) : I →₀ MonoidAlgebra ℤ G :=
  Finsupp.single (row t.1) (MonoidAlgebra.single (word t.2.1) t.2.2)

noncomputable def decodeColumn {G I : Type*} [Group G]
    (row : ℕ → I) (word : ℕ → G) (terms : List SparseTerm) : I →₀ MonoidAlgebra ℤ G :=
  (terms.map (decodeTerm row word)).sum

private theorem map_listSum_map {R A B I : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    (f : A →ₗ[R] B) (g : I → A) (xs : List I) :
    f ((xs.map g).sum) = (xs.map fun i => f (g i)).sum := by
  rw [map_list_sum, List.map_map]
  rfl

theorem augmentRows_decodeColumn {G I : Type} [Group G] [DecidableEq I]
    (row : ℕ → I) (word : ℕ → G) (terms : List SparseTerm) :
    augmentRows (decodeColumn row word terms) =
      (terms.map fun t => Finsupp.single (row t.1) t.2.2).sum := by
  unfold decodeColumn
  rw [map_listSum_map]
  congr 1
  apply congrArg (fun f : SparseTerm → I →₀ ℤ => terms.map f)
  funext t
  change (Finsupp.mapRange.linearMap sumGroupRing)
      (Finsupp.single (row t.1) (MonoidAlgebra.single (word t.2.1) t.2.2)) = _
  exact (Finsupp.mapRange_single (hf := sumGroupRing.map_zero)).trans
    (congrArg (Finsupp.single (row t.1)) (sumGroupRing_single (word t.2.1) t.2.2))

theorem freeLift_decodeColumn {G I J : Type} [Group G]
    (v : I → J →₀ MonoidAlgebra ℤ G) (row : ℕ → I) (word : ℕ → G) (terms : List SparseTerm) :
    (Rep.freeLift ℤ G (Rep.free ℤ G J) v).hom (decodeColumn row word terms) =
      (terms.map fun t => t.2.2 • ((Representation.free ℤ G J) (word t.2.1) (v (row t.1)))).sum := by
  unfold decodeColumn
  change ((Rep.freeLift ℤ G (Rep.free ℤ G J) v).hom.toLinearMap) (_ : I →₀ MonoidAlgebra ℤ G) = _
  rw [map_listSum_map]
  congr 1
  apply congrArg (fun f : SparseTerm → J →₀ MonoidAlgebra ℤ G => terms.map f)
  funext t
  exact Representation.freeLift_single_single (σ := Representation.free ℤ G J)
    (row t.1) (word t.2.1) t.2.2 v

theorem free_action_single {G I : Type} [Group G] (g h : G) (i : I) (a : ℤ) :
    Representation.free ℤ G I g (Finsupp.single i (MonoidAlgebra.single h a)) =
      Finsupp.single i (MonoidAlgebra.single (g * h) a) := by
  exact Representation.free_single_single _ _ _ _

theorem freeLift_decodeColumn_comp {G I J : Type} [Group G]
    (lower : I → List SparseTerm) (row₁ : ℕ → I) (row₂ : ℕ → J)
    (word : ℕ → G) (upper : List SparseTerm) :
    (Rep.freeLift ℤ G (Rep.free ℤ G J) (fun i => decodeColumn row₂ word (lower i))).hom
        (decodeColumn row₁ word upper) =
      ((upper.flatMap fun t => (lower (row₁ t.1)).map fun s =>
        Finsupp.single (row₂ s.1) (MonoidAlgebra.single (word t.2.1 * word s.2.1) (t.2.2 * s.2.2)))).sum := by
  rw [freeLift_decodeColumn]
  induction upper with
  | nil => rfl
  | cons head tail ih =>
    rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    unfold decodeColumn
    rw [map_listSum_map, List.smul_sum]
    rw [List.map_map]
    congr 1
    apply congrArg (fun f : SparseTerm → J →₀ MonoidAlgebra ℤ G =>
      (lower (row₁ head.1)).map f)
    funext t
    simp only [Function.comp_apply, decodeTerm, free_action_single, Finsupp.smul_single,
      MonoidAlgebra.smul_single, smul_eq_mul]
end OMA.Mo288986

namespace OMA.Mo288986

def combineSparse [DecidableEq I] : List (I × ℤ) → List (I × ℤ)
  | [] => []
  | t :: ts => go t ts
where
  go (a : I × ℤ) : List (I × ℤ) → List (I × ℤ)
    | [] => if a.2 = 0 then [] else [a]
    | t :: ts =>
      if a.1 = t.1 then go (a.1, a.2 + t.2) ts
      else if a.2 = 0 then go t ts else a :: go t ts

theorem sum_combineSparse {I A : Type*} [DecidableEq I] [AddCommGroup A] (v : I → A)
    (ts : List (I × ℤ)) :
    ((combineSparse ts).map fun t => t.2 • v t.1).sum = (ts.map fun t => t.2 • v t.1).sum := by
  have h (a : I × ℤ) (ts : List (I × ℤ)) :
      ((combineSparse.go a ts).map fun t => t.2 • v t.1).sum =
        a.2 • v a.1 + (ts.map fun t => t.2 • v t.1).sum := by
    induction ts generalizing a with
    | nil =>
      by_cases ha : a.2 = 0 <;> simp [combineSparse.go, ha]
    | cons t ts ih =>
      by_cases hat : a.1 = t.1
      · rw [combineSparse.go, if_pos hat, ih]
        simp only [List.map_cons, List.sum_cons, add_zsmul]
        rw [← hat, add_assoc]
      · rw [combineSparse.go, if_neg hat]
        by_cases ha : a.2 = 0
        · rw [if_pos ha, ih]
          simp [ha]
        · rw [if_neg ha]
          simp only [List.map_cons, List.sum_cons, ih]
  cases ts with
  | nil => rfl
  | cons a ts => exact h a ts
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4
open CategoryTheory

private def smallPcPower (i : Fin 14) (z : ℤ) : UnitTable :=
  if z = 1 then pcTableLiteral i
  else if z = -1 then unitTableInv (pcTableLiteral i)
  else tableZPow (pcTableLiteral i) z

private theorem smallPcPower_eq (i : Fin 14) (z : ℤ) :
    smallPcPower i z = tableZPow (pcTableLiteral i) z := by
  unfold smallPcPower
  split
  · rename_i h
    rw [h, ← pcTable_eq_literal, ← unitTable_n3Generator, ← unitTable_zpow, zpow_one]
  · split
    · rename_i h
      rw [h, ← pcTable_eq_literal, ← unitTable_n3Generator, ← unitTable_zpow,
        zpow_neg_one, unitTable_inv]
    · rfl

def evalPcTableFast : PcWord → UnitTable
  | [] => unitTableOne
  | (i, z) :: w => unitTableMul (smallPcPower i z) (evalPcTableFast w)

theorem evalPcTable_eq_fast (w : PcWord) : evalPcTable w = evalPcTableFast w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨i, z⟩ := t
    rw [evalPcTable, evalPcTableFast, smallPcPower_eq, pcTable_eq_literal, ih]

theorem evalPcWord_product_eq_of_table {u v u' v' : PcWord} {a b a' b' : CoeffTable}
    (ha : (evalPcTable u).val = a) (hb : (evalPcTable v).val = b)
    (ha' : (evalPcTable u').val = a') (hb' : (evalPcTable v').val = b')
    (h : tableMul a b = tableMul a' b') :
    evalPcWord 3 u * evalPcWord 3 v = evalPcWord 3 u' * evalPcWord 3 v' := by
  apply eq_of_unitTable_eq
  simp only [map_mul, unitTable_mul, unitTable_evalPcWord, unitTableMul, ha, hb, ha', hb', h]

abbrev ProductTerm := (ℕ × ℕ × ℕ) × ℤ

def expandSparseColumn {I : Type*} (lower : I → List SparseTerm) (row₁ : ℕ → I)
    (upper : List SparseTerm) : List ProductTerm :=
  upper.flatMap fun t => (lower (row₁ t.1)).map fun s =>
    ((s.1, t.2.1, s.2.1), t.2.2 * s.2.2)

private noncomputable def productTermValue {G J : Type*} [Group G] (row : ℕ → J)
    (word : ℕ → G) (p : ℕ × ℕ × ℕ) : J →₀ MonoidAlgebra ℤ G :=
  Finsupp.single (row p.1) (MonoidAlgebra.single (word p.2.1 * word p.2.2) 1)

theorem freeLift_eq_product_sum {G I J : Type} [Group G] (lower : I → List SparseTerm)
    (row₁ : ℕ → I) (row₂ : ℕ → J) (word : ℕ → G) (upper : List SparseTerm) :
    (Rep.freeLift ℤ G (Rep.free ℤ G J) (fun i => decodeColumn row₂ word (lower i))).hom
        (decodeColumn row₁ word upper) =
      ((expandSparseColumn lower row₁ upper).map fun t => t.2 • productTermValue row₂ word t.1).sum := by
  rw [freeLift_decodeColumn_comp]
  unfold expandSparseColumn
  rw [List.map_flatMap]
  congr 1
  apply congrArg (fun f : SparseTerm → List (J →₀ MonoidAlgebra ℤ G) => upper.flatMap f)
  funext t
  rw [List.map_map]
  apply congrArg (fun f : SparseTerm → J →₀ MonoidAlgebra ℤ G => (lower (row₁ t.1)).map f)
  funext s
  simp [productTermValue, Finsupp.smul_single, MonoidAlgebra.smul_single]
end OMA.Mo288986

namespace OMA.Mo288986

def CubeShape : ℕ → ℕ → Type
  | 0, 0 => PUnit
  | 0, _ + 1 => Fin 0
  | k + 1, 0 => CubeShape k 0
  | k + 1, n + 1 => CubeShape k n ⊕ CubeShape k (n + 1)

instance cubeShapeFintype : ∀ k n, Fintype (CubeShape k n)
  | 0, 0 => inferInstanceAs (Fintype PUnit)
  | 0, _ + 1 => inferInstanceAs (Fintype (Fin 0))
  | k + 1, 0 => cubeShapeFintype k 0
  | k + 1, n + 1 =>
    letI := cubeShapeFintype k n
    letI := cubeShapeFintype k (n + 1)
    inferInstanceAs (Fintype (CubeShape k n ⊕ CubeShape k (n + 1)))

instance cubeShapeDecEq : ∀ k n, DecidableEq (CubeShape k n)
  | 0, 0 => inferInstanceAs (DecidableEq PUnit)
  | 0, _ + 1 => inferInstanceAs (DecidableEq (Fin 0))
  | k + 1, 0 => cubeShapeDecEq k 0
  | k + 1, n + 1 =>
    letI := cubeShapeDecEq k n
    letI := cubeShapeDecEq k (n + 1)
    inferInstanceAs (DecidableEq (CubeShape k n ⊕ CubeShape k (n + 1)))

def cubeShapeOrder : ∀ k n, List (CubeShape k n)
  | 0, 0 => [PUnit.unit]
  | 0, _ + 1 => []
  | k + 1, 0 => cubeShapeOrder k 0
  | k + 1, n + 1 => (cubeShapeOrder k n).map Sum.inl ++ (cubeShapeOrder k (n + 1)).map Sum.inr

theorem mem_cubeShapeOrder : ∀ k n (c : CubeShape k n), c ∈ cubeShapeOrder k n
  | 0, 0, ⟨⟩ => List.Mem.head _
  | 0, _ + 1, c => Fin.elim0 c
  | k + 1, 0, c => mem_cubeShapeOrder k 0 c
  | k + 1, n + 1, .inl c => List.mem_append_left _ (List.mem_map_of_mem (mem_cubeShapeOrder k n c))
  | k + 1, n + 1, .inr c => List.mem_append_right _ (List.mem_map_of_mem (mem_cubeShapeOrder k (n + 1) c))

theorem nodup_cubeShapeOrder : ∀ k n, (cubeShapeOrder k n).Nodup
  | 0, 0 => List.nodup_singleton _
  | 0, _ + 1 => by simp [cubeShapeOrder]
  | k + 1, 0 => nodup_cubeShapeOrder k 0
  | k + 1, n + 1 => by
    change ((cubeShapeOrder k n).map (Sum.inl : CubeShape k n → CubeShape k n ⊕ CubeShape k (n + 1)) ++
      (cubeShapeOrder k (n + 1)).map Sum.inr).Nodup
    rw [List.nodup_append]
    refine ⟨(nodup_cubeShapeOrder k n).map Sum.inl_injective,
      (nodup_cubeShapeOrder k (n + 1)).map Sum.inr_injective, ?_⟩
    intro a h₁ b h₂
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨b, _, hab⟩ := List.mem_map.mp h₂
    subst_vars
    exact Sum.inl_ne_inr

abbrev cubeShapeRank (k n : ℕ) := (cubeShapeOrder k n).length

noncomputable def cubeShapeFinEquiv (k n : ℕ) : Fin (cubeShapeRank k n) ≃ CubeShape k n :=
  Equiv.ofBijective (fun i => (cubeShapeOrder k n)[i.val]'i.isLt) ⟨by
    intro a b h
    apply Fin.ext
    have hh := congrArg (fun c => (cubeShapeOrder k n).idxOf c) h
    change (cubeShapeOrder k n).idxOf ((cubeShapeOrder k n)[a.val]'a.isLt) =
      (cubeShapeOrder k n).idxOf ((cubeShapeOrder k n)[b.val]'b.isLt) at hh
    rw [(nodup_cubeShapeOrder k n).idxOf_getElem, (nodup_cubeShapeOrder k n).idxOf_getElem] at hh
    exact hh,
    by
      intro c
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem (mem_cubeShapeOrder k n c)
      exact ⟨⟨i, hi⟩, he⟩⟩

def cubicalIndexEquiv : ∀ k n, ((Fin k → ℤ) × CubeShape k n) ≃ CubicalIndex k n
  | 0, 0 =>
    { toFun := fun x => x.2
      invFun := fun u => (Fin.elim0, u)
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  | 0, _ + 1 =>
    { toFun := fun x => x.2
      invFun := fun u => (Fin.elim0, u)
      left_inv := fun x => Fin.elim0 x.2
      right_inv := fun _ => rfl }
  | k + 1, 0 =>
    { toFun := fun x => (x.1 0, cubicalIndexEquiv k 0 (Fin.tail x.1, x.2))
      invFun := fun x =>
        let y := (cubicalIndexEquiv k 0).symm x.2
        (Fin.cons x.1 y.1, y.2)
      left_inv := by
        rintro ⟨v, c⟩
        simp
      right_inv := by
        rintro ⟨z, i⟩
        simp
        rfl }
  | k + 1, n + 1 =>
    { toFun := fun x => match x.2 with
        | .inl c => .inr (x.1 0, cubicalIndexEquiv k n (Fin.tail x.1, c))
        | .inr c => .inl (x.1 0, cubicalIndexEquiv k (n + 1) (Fin.tail x.1, c))
      invFun := fun x => match x with
        | .inr (j, c) =>
          let y := (cubicalIndexEquiv k n).symm c
          (Fin.cons j y.1, .inl y.2)
        | .inl (j, c) =>
          let y := (cubicalIndexEquiv k (n + 1)).symm c
          (Fin.cons j y.1, .inr y.2)
      left_inv := by
        rintro ⟨v, c | c⟩ <;> simp
      right_inv := by
        rintro (⟨j, c⟩ | ⟨j, c⟩) <;> simp <;> rfl }

noncomputable def latticeCellEquiv (k n : ℕ) {H : Type*} [Group H]
    (e : Multiplicative (Fin k → ℤ) ≃* H) :
    (CubeShape k n →₀ MonoidAlgebra ℤ H) ≃ₗ[ℤ] (cubicalResolution k).term n :=
  (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ)).trans
    ((Finsupp.curryLinearEquiv ℤ).symm.trans
      ((Finsupp.domLCongr ((Equiv.prodComm _ _).trans ((e.symm.toEquiv).prodCongr (Equiv.refl _)) |>.trans
        (cubicalIndexEquiv k n))).trans (cubicalBasisEquiv k n)))

theorem latticeCellEquiv_single (k n : ℕ) {H : Type*} [Group H]
    (e : Multiplicative (Fin k → ℤ) ≃* H) (c : CubeShape k n) (g : H) (a : ℤ) :
    latticeCellEquiv k n e (Finsupp.single c (MonoidAlgebra.single g a)) =
      cubicalBasisEquiv k n (Finsupp.single (cubicalIndexEquiv k n ((e.symm g).toAdd, c)) a) := by
  rw [latticeCellEquiv, LinearEquiv.trans_apply]
  have hm : Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ)
      (Finsupp.single c (MonoidAlgebra.single g a)) = Finsupp.single c (Finsupp.single g a) := by
    exact (Finsupp.mapRange_single (hf := (MonoidAlgebra.coeffLinearEquiv ℤ).map_zero)).trans
      (congrArg (Finsupp.single c) (MonoidAlgebra.coeff_single _ _))
  simp only [hm, LinearEquiv.trans_apply, Finsupp.curryLinearEquiv_symm_apply,
    Finsupp.uncurry_single, Finsupp.domLCongr_single]
  rfl
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

variable {G Q I : Type*} [Group G] [Group Q]

private def blockIndexEquiv (B : Type*) : (I × B) × Q ≃ (I × Q) × B where
  toFun := fun ((i, b), q) => ((i, q), b)
  invFun := fun ((i, q), b) => ((i, b), q)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

noncomputable def cosetBlockEquiv (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k n : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker) :
    (I × CubeShape k n →₀ MonoidAlgebra ℤ G) ≃ₗ[ℤ] (I × Q) →₀ (cubicalResolution k).term n :=
  (Finsupp.mapRange.linearEquiv (groupRingCosetEquiv π s hs)).trans
    ((Finsupp.curryLinearEquiv ℤ).symm.trans
      ((Finsupp.domLCongr (blockIndexEquiv _)).trans
        ((Finsupp.curryLinearEquiv ℤ).trans
          (Finsupp.mapRange.linearEquiv (latticeCellEquiv k n e)))))

theorem cosetBlockEquiv_single (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k n : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (i : I) (b : CubeShape k n) (g : G) (a : ℤ) :
    cosetBlockEquiv π s hs k n e (Finsupp.single (i, b) (MonoidAlgebra.single g a)) =
      Finsupp.single (i, π g) (latticeCellEquiv k n e
        (Finsupp.single b (MonoidAlgebra.single (cosetCoordinates π s hs g).2 a))) := by
  let f := groupRingCosetEquiv π s hs
  let t := latticeCellEquiv k n e
  have hf := Finsupp.mapRange_single (a := (i, b)) (b := MonoidAlgebra.single g a) (hf := f.map_zero)
  have ht := Finsupp.mapRange_single (a := (i, π g))
    (b := Finsupp.single b (MonoidAlgebra.single (cosetCoordinates π s hs g).2 a)) (hf := t.map_zero)
  simp only [cosetBlockEquiv, LinearEquiv.trans_apply]
  change ((Finsupp.mapRange.linearEquiv t).trans (LinearEquiv.refl ℤ
    ((I × Q) →₀ (cubicalResolution k).term n))) _ = _
  rw [LinearEquiv.trans_apply, LinearEquiv.refl_apply]
  have hs₁ : Finsupp.mapRange.linearEquiv f (Finsupp.single (i, b) (MonoidAlgebra.single g a)) =
      Finsupp.single (i, b) (Finsupp.single (π g) (MonoidAlgebra.single (cosetCoordinates π s hs g).2 a)) :=
    hf.trans (congrArg (Finsupp.single (i, b)) (groupRingCosetEquiv_single π s hs g a))
  rw [hs₁]
  simp only [Finsupp.curryLinearEquiv_symm_apply, Finsupp.uncurry_single, Finsupp.domLCongr_single,
    Finsupp.curryLinearEquiv_apply, Finsupp.curry_single]
  exact ht
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open scoped BigOperators

variable {G Q I : Type*} [Group G] [Group Q]

noncomputable def cosetBlockProjection (π : G →* Q) (k : ℕ) :
    (I × CubeShape k 0 →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (I × Q) →₀ ℤ :=
  Finsupp.lsum ℤ fun i => (Finsupp.lmapDomain ℤ ℤ (fun q : Q => (i.1, q))).comp
    ((MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap.comp (MonoidAlgebra.mapDomainLinearMap ℤ ℤ π))

theorem cosetBlockProjection_single (π : G →* Q) (k : ℕ)
    (i : I) (b : CubeShape k 0) (g : G) (a : ℤ) :
    cosetBlockProjection π k (Finsupp.single (i, b) (MonoidAlgebra.single g a)) =
      Finsupp.single (i, π g) a := by
  rw [cosetBlockProjection, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.comp_apply,
    MonoidAlgebra.mapDomainLinearMap_single, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem cosetBlockProjection_eq_aug (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker) :
    (cosetBlockProjection π k : (I × CubeShape k 0 →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] (I × Q) →₀ ℤ) =
      (Finsupp.mapRange.linearMap (cubicalResolution k).augmentation).comp
        (cosetBlockEquiv π s hs k 0 e).toLinearMap := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro a
  obtain ⟨i, b⟩ := i
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    LinearEquiv.coe_coe, cosetBlockProjection_single, cosetBlockEquiv_single]
  rw [latticeCellEquiv_single]
  have hx : (cubicalBasisEquiv k 0) (Finsupp.single
      (cubicalIndexEquiv k 0 ((e.symm (cosetCoordinates π s hs g).2).toAdd, b)) a) =
      a • cubicalCell k 0 (cubicalIndexEquiv k 0 ((e.symm (cosetCoordinates π s hs g).2).toAdd, b)) := by
    rw [cubicalCell, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hx]
  symm
  refine (Finsupp.mapRange_single (hf := (cubicalResolution k).augmentation.map_zero)).trans ?_
  rw [map_smul, cubicalAugmentation_cell, smul_eq_mul, mul_one]
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open scoped BigOperators

private def shapeZero (k : ℕ) (c : CubeShape k 0) : CubeShape (k + 1) 0 := c
private def shapeAxis (k n : ℕ) (c : CubeShape k n) : CubeShape (k + 1) (n + 1) := Sum.inl c
private def shapeSlice (k n : ℕ) (c : CubeShape k (n + 1)) : CubeShape (k + 1) (n + 1) := Sum.inr c

def cubeFaces : ∀ k n, CubeShape k (n + 1) → List (CubeShape k n × Fin k × ℤ)
  | 0, _, c => Fin.elim0 c
  | _k + 1, 0, .inl c => [(c, 0, 1)]
  | k + 1, 0, .inr c => (cubeFaces k 0 c).map fun (b, i, u) => (b, i.succ, u)
  | k + 1, n + 1, .inl c => (Sum.inr c, 0, 1) ::
      (cubeFaces k n c).map (fun (b, i, u) => (Sum.inl b, i.succ, -u))
  | k + 1, n + 1, .inr c =>
      (cubeFaces k (n + 1) c).map fun (b, i, u) => (Sum.inr b, i.succ, u)

private noncomputable def latticeCell (k n : ℕ) (v : Fin k → ℤ) (c : CubeShape k n) :
    (cubicalResolution k).term n :=
  cubicalCell k n (cubicalIndexEquiv k n (v, c))

private theorem fst_add_single_succ {k : ℕ} (v : Fin (k + 1) → ℤ) (i : Fin k) :
    (v + (Pi.single i.succ 1 : Fin (k + 1) → ℤ)) 0 = v 0 := by simp

private theorem tail_add_single_succ {k : ℕ} (v : Fin (k + 1) → ℤ) (i : Fin k) :
    Fin.tail (v + Pi.single i.succ 1) = Fin.tail v + Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [Fin.tail, h]

private theorem tail_add_single_zero {k : ℕ} (v : Fin (k + 1) → ℤ) :
    Fin.tail (v + Pi.single 0 1) = Fin.tail v := by
  funext j
  simp [Fin.tail]

private theorem latticeCell_zero_cons (k : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k 0) :
    (show ℤ →₀ (cubicalResolution k).term 0 from latticeCell (k + 1) 0 v c) =
      single (v 0) (latticeCell k 0 (Fin.tail v) c) :=
  cubicalCell_slice_zero k (v 0) (cubicalIndexEquiv k 0 (Fin.tail v, c))

private theorem latticeCell_cons_axis (k n : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k n) :
    (show (ℤ →₀ (cubicalResolution k).term (n + 1)) × (ℤ →₀ (cubicalResolution k).term n)
      from latticeCell (k + 1) (n + 1) v (Sum.inl c)) =
      (0, single (v 0) (latticeCell k n (Fin.tail v) c)) :=
  cubicalCell_axis k n (v 0) (cubicalIndexEquiv k n (Fin.tail v, c))

private theorem latticeCell_cons_slice (k n : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k (n + 1)) :
    (show (ℤ →₀ (cubicalResolution k).term (n + 1)) × (ℤ →₀ (cubicalResolution k).term n)
      from latticeCell (k + 1) (n + 1) v (Sum.inr c)) =
      (single (v 0) (latticeCell k (n + 1) (Fin.tail v) c), 0) :=
  cubicalCell_slice_succ k n (v 0) (cubicalIndexEquiv k (n + 1) (Fin.tail v, c))

private noncomputable def latticeFace (k n : ℕ) (v : Fin k → ℤ) (f : CubeShape k n × Fin k × ℤ) :
    (cubicalResolution k).term n :=
  f.2.2 • (latticeCell k n (v + Pi.single f.2.1 1) f.1 - latticeCell k n v f.1)

private noncomputable def sliceZeroMap (k : ℕ) (j : ℤ) :
    (cubicalResolution k).term 0 →ₗ[ℤ] (cubicalResolution (k + 1)).term 0 :=
  Finsupp.lsingle j

private noncomputable def sliceMap (k n : ℕ) (j : ℤ) :
    (cubicalResolution k).term (n + 1) →ₗ[ℤ] (cubicalResolution (k + 1)).term (n + 1) :=
  (LinearMap.inl ℤ _ _).comp (Finsupp.lsingle j)

private noncomputable def axisMap (k n : ℕ) (j : ℤ) :
    (cubicalResolution k).term n →ₗ[ℤ] (cubicalResolution (k + 1)).term (n + 1) :=
  (LinearMap.inr ℤ _ _).comp (Finsupp.lsingle j)

private theorem sliceZeroMap_cell (k : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k 0) :
    sliceZeroMap k (v 0) (latticeCell k 0 (Fin.tail v) c) = latticeCell (k + 1) 0 v c :=
  (latticeCell_zero_cons k v c).symm

private theorem sliceMap_cell (k n : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k (n + 1)) :
    sliceMap k n (v 0) (latticeCell k (n + 1) (Fin.tail v) c) =
      latticeCell (k + 1) (n + 1) v (Sum.inr c) :=
  (latticeCell_cons_slice k n v c).symm

private theorem axisMap_cell (k n : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k n) :
    axisMap k n (v 0) (latticeCell k n (Fin.tail v) c) =
      latticeCell (k + 1) (n + 1) v (Sum.inl c) :=
  (latticeCell_cons_axis k n v c).symm

private theorem sliceZeroMap_face (k : ℕ) (v : Fin (k + 1) → ℤ) (f : CubeShape k 0 × Fin k × ℤ) :
    sliceZeroMap k (v 0) (latticeFace k 0 (Fin.tail v) f) =
      latticeFace (k + 1) 0 v (f.1, f.2.1.succ, f.2.2) := by
  simp only [latticeFace, map_smul, map_sub]
  have h := sliceZeroMap_cell k (v + Pi.single f.2.1.succ 1) f.1
  rw [fst_add_single_succ, tail_add_single_succ] at h
  rw [h, sliceZeroMap_cell]

private theorem sliceMap_face (k n : ℕ) (v : Fin (k + 1) → ℤ)
    (f : CubeShape k (n + 1) × Fin k × ℤ) :
    sliceMap k n (v 0) (latticeFace k (n + 1) (Fin.tail v) f) =
      latticeFace (k + 1) (n + 1) v (Sum.inr f.1, f.2.1.succ, f.2.2) := by
  simp only [latticeFace, map_smul, map_sub]
  have h := sliceMap_cell k n (v + Pi.single f.2.1.succ 1) f.1
  rw [fst_add_single_succ, tail_add_single_succ] at h
  rw [h, sliceMap_cell]

private theorem axisMap_face (k n : ℕ) (v : Fin (k + 1) → ℤ)
    (f : CubeShape k n × Fin k × ℤ) :
    -axisMap k n (v 0) (latticeFace k n (Fin.tail v) f) =
      latticeFace (k + 1) (n + 1) v (Sum.inl f.1, f.2.1.succ, -f.2.2) := by
  simp only [latticeFace, map_smul, map_sub, neg_smul]
  have h := axisMap_cell k n (v + Pi.single f.2.1.succ 1) f.1
  rw [fst_add_single_succ, tail_add_single_succ] at h
  rw [h, axisMap_cell]

private theorem latticeCell_boundary_axis_zero (k : ℕ) (v : Fin (k + 1) → ℤ) (c : CubeShape k 0) :
    (cubicalResolution (k + 1)).differential 0 (latticeCell (k + 1) 1 v (Sum.inl c)) =
      latticeFace (k + 1) 0 v (c, 0, 1) := by
  refine (cubicalDifferential_axis_zero k (v 0) (cubicalIndexEquiv k 0 (Fin.tail v, c))).trans ?_
  simp only [latticeFace, one_smul]
  let u := v + (Pi.single (0 : Fin (k + 1)) 1 : Fin (k + 1) → ℤ)
  have hu₀ : u 0 = v 0 + 1 := by simp [u]
  have hu₁ : Fin.tail u = Fin.tail v := tail_add_single_zero _
  have he : (v 0 + 1, cubicalIndexEquiv k 0 (Fin.tail v, c)) =
      (u 0, cubicalIndexEquiv k 0 (Fin.tail u, c)) :=
    Prod.ext hu₀.symm (congrArg (fun z => cubicalIndexEquiv k 0 (z, c)) hu₁.symm)
  exact congrArg (fun i => cubicalCell (k + 1) 0 i - latticeCell (k + 1) 0 v c) he

private theorem latticeCell_boundary_axis_succ (k n : ℕ) (v : Fin (k + 1) → ℤ)
    (c : CubeShape k (n + 1)) :
    (cubicalResolution (k + 1)).differential (n + 1) (latticeCell (k + 1) (n + 2) v (Sum.inl c)) =
      latticeFace (k + 1) (n + 1) v (Sum.inr c, 0, 1) -
        axisMap k n (v 0) ((cubicalResolution k).differential n (latticeCell k (n + 1) (Fin.tail v) c)) := by
  refine (cubicalDifferential_axis_succ k n (v 0) (cubicalIndexEquiv k (n + 1) (Fin.tail v, c))).trans ?_
  let u := v + (Pi.single (0 : Fin (k + 1)) 1 : Fin (k + 1) → ℤ)
  have hu₀ : u 0 = v 0 + 1 := by simp [u]
  have hu₁ : Fin.tail u = Fin.tail v := tail_add_single_zero _
  have hu := latticeCell_cons_slice k n u c
  rw [hu₀, hu₁] at hu
  have hv := latticeCell_cons_slice k n v c
  simp only [latticeFace, one_smul]
  let T := (ℤ →₀ (cubicalResolution k).term (n + 1)) × (ℤ →₀ (cubicalResolution k).term n)
  let w := single (v 0) ((cubicalResolution k).differential n
    (latticeCell k (n + 1) (Fin.tail v) c))
  let sub (x y : T) := x - y - (0, w)
  refine Eq.trans ?_ (congrArg₂ sub hu hv).symm
  apply Prod.ext
  · change _ = _ - (0 : ℤ →₀ (cubicalResolution k).term (n + 1))
    exact (sub_zero _).symm
  · change -w = 0 - 0 - w
    simp

theorem latticeCell_boundary : ∀ k n (v : Fin k → ℤ) (c : CubeShape k (n + 1)),
    (cubicalResolution k).differential n (latticeCell k (n + 1) v c) =
      ((cubeFaces k n c).map (latticeFace k n v)).sum
  | 0, _, _, c => Fin.elim0 c
  | k + 1, 0, v, .inl c => by
    exact (latticeCell_boundary_axis_zero k v c).trans (add_zero _).symm
  | k + 1, 0, v, .inr c => by
    refine (cubicalDifferential_slice_zero k (v 0) (cubicalIndexEquiv k 1 (Fin.tail v, c))).trans ?_
    change sliceZeroMap k (v 0) ((cubicalResolution k).differential 0 (latticeCell k 1 (Fin.tail v) c)) =
      (((cubeFaces k 0 c).map fun f => (shapeZero k f.1, f.2.1.succ, f.2.2)).map
        (latticeFace (k + 1) 0 v)).sum
    rw [latticeCell_boundary, map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum
      (congrArg (fun f => (cubeFaces k 0 c).map f) (funext (sliceZeroMap_face k v)))
  | k + 1, n + 1, v, .inl c => by
    rw [latticeCell_boundary_axis_succ, latticeCell_boundary]
    change _ = (((shapeSlice k n c, 0, 1) ::
      (cubeFaces k n c).map (fun f => (shapeAxis k n f.1, f.2.1.succ, -f.2.2))).map
        (latticeFace (k + 1) (n + 1) v)).sum
    rw [sub_eq_add_neg, ← LinearMap.neg_apply, map_list_sum, List.map_cons, List.sum_cons,
      List.map_map, List.map_map]
    exact congrArg₂ (· + ·) rfl (congrArg List.sum
      (congrArg (fun f => (cubeFaces k n c).map f) (funext (axisMap_face k n v))))
  | k + 1, n + 1, v, .inr c => by
    refine (cubicalDifferential_slice_succ k n (v 0) (cubicalIndexEquiv k (n + 2) (Fin.tail v, c))).trans ?_
    change sliceMap k n (v 0) ((cubicalResolution k).differential (n + 1)
      (latticeCell k (n + 2) (Fin.tail v) c)) =
      (((cubeFaces k (n + 1) c).map fun f => (shapeSlice k n f.1, f.2.1.succ, f.2.2)).map
        (latticeFace (k + 1) (n + 1) v)).sum
    rw [latticeCell_boundary, map_list_sum, List.map_map, List.map_map]
    exact congrArg List.sum
      (congrArg (fun f => (cubeFaces k (n + 1) c).map f) (funext (sliceMap_face k n v)))
end OMA.Mo288986

namespace OMA.Mo288986

open CategoryTheory Finsupp

noncomputable def cubicalGroupColumn {G I : Type} [Group G]
    (k n : ℕ) (axes : Fin k → G) (i : I) (c : CubeShape k (n + 1)) :
    I × CubeShape k n →₀ MonoidAlgebra ℤ G :=
  ((cubeFaces k n c).map fun (b, a, z) =>
    Finsupp.single (i, b) (MonoidAlgebra.single (axes a) z) -
      Finsupp.single (i, b) (MonoidAlgebra.single 1 z)).sum

noncomputable def cubicalGroupDifferential {G I : Type} [Group G]
    (k n : ℕ) (axes : Fin k → G) :
    (I × CubeShape k (n + 1) →₀ MonoidAlgebra ℤ G) →ₗ[ℤ]
      I × CubeShape k n →₀ MonoidAlgebra ℤ G :=
  (Rep.freeLift ℤ G (Rep.free ℤ G (I × CubeShape k n))
    (fun (i, c) => cubicalGroupColumn k n axes i c)).hom.toLinearMap

private theorem coeff_single_zsmul {G I : Type} [Group G]
    (i : I) (g : G) (z : ℤ) :
    Finsupp.single i (MonoidAlgebra.single g z) =
      z • Finsupp.single i (MonoidAlgebra.single g (1 : ℤ)) := by
  simp only [Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem cosetBlockEquiv_mul_axis {G Q I : Type} [Group G] [Group Q]
    (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k n : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (i : I) (b : CubeShape k n) (g : G) (v : Fin k → ℤ) (z : ℤ) :
    cosetBlockEquiv π s hs k n e (Finsupp.single (i, b)
      (MonoidAlgebra.single (g * (e (Multiplicative.ofAdd v) : G)) z)) =
    Finsupp.single (i, π g) (z • cubicalCell k n
      (cubicalIndexEquiv k n ((e.symm (cosetCoordinates π s hs g).2).toAdd + v, b))) := by
  let a := e (Multiplicative.ofAdd v)
  have ha : π (a : G) = 1 := a.property
  rw [coeff_single_zsmul, map_smul, cosetBlockEquiv_single, latticeCellEquiv_single]
  rw [cosetCoordinates_mul_kernel π s hs g a]
  have hp : π (g * (a : G)) = π g := by simp [ha]
  rw [hp, map_mul, e.symm_apply_apply, Finsupp.smul_single]
  rfl

set_option maxHeartbeats 600000 in
theorem cosetBlockEquiv_cubicalGroupDifferential {G Q I : Type} [Group G] [Group Q]
    (π : G →* Q) (s : Q → G) (hs : Function.RightInverse s π)
    (k n : ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker) :
    let axes (a : Fin k) := (e (Multiplicative.ofAdd (Pi.single a 1)) : G)
    (cosetBlockEquiv (I := I) π s hs k n e).toLinearMap.comp (cubicalGroupDifferential k n axes) =
      (Finsupp.mapRange.linearMap ((cubicalResolution k).differential n)).comp
        (cosetBlockEquiv π s hs k (n + 1) e).toLinearMap := by
  dsimp only
  apply Finsupp.lhom_ext'
  rintro ⟨i, c⟩
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    LinearEquiv.coe_coe]
  rw [coeff_single_zsmul]
  simp only [map_smul]
  congr 1
  rw [cosetBlockEquiv_single, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single (hf := (cubicalResolution k).differential n |>.map_zero), latticeCellEquiv_single]
  rw [show (cubicalResolution k).differential n
      (cubicalBasisEquiv k (n + 1) (Finsupp.single
        (cubicalIndexEquiv k (n + 1) ((e.symm (cosetCoordinates π s hs g).2).toAdd, c)) 1)) =
      _ from latticeCell_boundary k n _ c]
  change cosetBlockEquiv π s hs k n e
    (Representation.freeLift (Representation.free ℤ G (I × CubeShape k n))
      (fun (i, c) => cubicalGroupColumn k n (fun a =>
        (e (Multiplicative.ofAdd (Pi.single a 1)) : G)) i c)
      (Finsupp.single (i, c) (MonoidAlgebra.single g 1))) = _
  rw [Representation.freeLift_single_single, one_smul]
  unfold cubicalGroupColumn
  let v := (e.symm (cosetCoordinates π s hs g).2).toAdd
  have hzero (b : CubeShape k n) (u : ℤ) :
      cosetBlockEquiv π s hs k n e (Finsupp.single (i, b) (MonoidAlgebra.single g u)) =
        Finsupp.single (i, π g) (u • cubicalCell k n (cubicalIndexEquiv k n (v, b))) := by
    simpa only [v, add_zero, ofAdd_zero, map_one, Subgroup.coe_one, mul_one]
      using cosetBlockEquiv_mul_axis π s hs k n e i b g 0 u
  let S : (cubicalResolution k).term n →ₗ[ℤ] (I × Q) →₀ (cubicalResolution k).term n :=
    Finsupp.lsingle (i, π g)
  refine Eq.trans ?_ (Finsupp.lsingle_apply (R := ℤ) _ _)
  change _ = S _
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (cubeFaces k n c).map f)
  funext f
  obtain ⟨b, a, u⟩ := f
  simp only [Function.comp_apply, map_sub, free_action_single, mul_one, cosetBlockEquiv_mul_axis,
    hzero, S, Finsupp.lsingle_apply]
  rw [← Finsupp.single_sub, ← smul_sub]
  rfl
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open scoped BigOperators

private def shapeIndexEquiv (k n : ℕ) : Fin (cubeShapeRank k n) ≃ CubeShape k n where
  toFun i := (cubeShapeOrder k n)[i.val]'i.isLt
  invFun c := ⟨(cubeShapeOrder k n).idxOf c, List.idxOf_lt_length_iff.mpr (mem_cubeShapeOrder k n c)⟩
  left_inv i := Fin.ext ((nodup_cubeShapeOrder k n).idxOf_getElem i.val i.isLt)
  right_inv _ := List.getElem_idxOf _

abbrev ExtensionRank (k : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  ∑ q : Fin (n + 1), r (n - q.val) * cubeShapeRank k q.val

abbrev ExtensionIndex (k : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  Σ q : Fin (n + 1), Fin (r (n - q.val)) × CubeShape k q.val

def extensionIndexEquiv (k : ℕ) (r : ℕ → ℕ) (n : ℕ) :
    Fin (ExtensionRank k r n) ≃ ExtensionIndex k r n :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun q => finProdFinEquiv.symm.trans
    ((Equiv.refl _).prodCongr (shapeIndexEquiv k q.val)))

def quotientDegree (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (i : Fin (ExtensionRank k r n)) : ℕ :=
  n - (extensionIndexEquiv k r n i).1.val

theorem quotientDegree_le (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (i : Fin (ExtensionRank k r n)) :
    quotientDegree k r n i ≤ n := Nat.sub_le _ _

private theorem extensionIndex_q_eq (k : ℕ) (r : ℕ → ℕ) (p q : ℕ)
    (i : Fin (ExtensionRank k r (p + q))) (hi : quotientDegree k r (p + q) i = p) :
    (extensionIndexEquiv k r (p + q) i).1 = (⟨q, by omega⟩ : Fin (p + q + 1)) := by
  have hit := (extensionIndexEquiv k r (p + q) i).1.isLt
  unfold quotientDegree at hi
  apply Fin.ext
  change (extensionIndexEquiv k r (p + q) i).1.val = q
  omega

def extensionBlockEquiv (k : ℕ) (r : ℕ → ℕ) (p q : ℕ) :
    RowBlock (quotientDegree k r (p + q)) p ≃ Fin (r p) × CubeShape k q := by
  let e := extensionIndexEquiv k r (p + q)
  let d : Fin (p + q + 1) := ⟨q, by omega⟩
  let R (t : Fin (p + q + 1)) := Fin (r (p + q - t.val)) × CubeShape k t.val
  let e₀ : RowBlock (quotientDegree k r (p + q)) p ≃ {j : Σ t, R t // j.1 = d} :=
    { toFun := fun i => ⟨e i.val, extensionIndex_q_eq k r p q i.val i.property⟩
      invFun := fun j => ⟨e.symm j.val, by
        change p + q - (e (e.symm j.val)).1.val = p
        rw [e.apply_symm_apply, j.property]
        exact Nat.add_sub_cancel p q⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.val)
      right_inv := fun j => Subtype.ext (e.apply_symm_apply j.val) }
  let e₁ : {j : Σ t, R t // j.1 = d} ≃ R d :=
    { toFun := fun j => j.property ▸ j.val.2
      invFun := fun j => ⟨⟨d, j⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨t, x⟩, ht⟩
        dsimp only at ht
        subst t
        rfl
      right_inv := fun _ => rfl }
  let e₂ : R d ≃ Fin (r p) × CubeShape k q :=
    (finCongr (congrArg r (Nat.add_sub_cancel p q))).prodCongr (Equiv.refl _)
  exact e₀.trans (e₁.trans e₂)

theorem extensionBlockEquiv_symm_val (k : ℕ) (r : ℕ → ℕ) (p q : ℕ)
    (a : Fin (r p)) (b : CubeShape k q) :
    ((extensionBlockEquiv k r p q).symm (a, b)).val =
      (extensionIndexEquiv k r (p + q)).symm
        ⟨⟨q, by omega⟩, (a.cast (congrArg r (Nat.add_sub_cancel p q)).symm, b)⟩ := rfl

theorem rowInclude_single {I A : Type*} [AddCommGroup A] (p : I → ℕ) (j : ℕ)
    (i : RowBlock p j) (a : A) :
    rowInclude (R := ℤ) p j (Finsupp.single i a) = Finsupp.single i.val a :=
  Finsupp.mapDomain_single

theorem rowRestrict_single {I A : Type*} [AddCommGroup A] (p : I → ℕ) (j : ℕ) (i : I) (a : A) :
    rowRestrict (R := ℤ) p j (Finsupp.single i a) =
      if h : p i = j then Finsupp.single ⟨i, h⟩ a else 0 := by
  classical
  by_cases h : p i = j
  · rw [dif_pos h]
    ext t
    simp only [rowRestrict_apply]
    by_cases he : t.val = i
    · have hte : t = ⟨i, h⟩ := Subtype.ext he
      simp [hte]
    · rw [Finsupp.single_eq_of_ne he, Finsupp.single_eq_of_ne (fun he' => he (congrArg Subtype.val he'))]
  · rw [dif_neg h]
    ext t
    rw [rowRestrict_apply, Finsupp.zero_apply, Finsupp.single_eq_of_ne]
    exact fun ht => h (ht ▸ t.property)
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

private theorem exact_of_linear_ladder {A B C A' B' C' : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    (eA : A ≃ₗ[ℤ] A') (eB : B ≃ₗ[ℤ] B') (eC : C ≃ₗ[ℤ] C')
    (d : A →ₗ[ℤ] B) (f : B →ₗ[ℤ] C) (d' : A' →ₗ[ℤ] B') (f' : B' →ₗ[ℤ] C')
    (hd : eB.toLinearMap.comp d = d'.comp eA.toLinearMap)
    (hf : eC.toLinearMap.comp f = f'.comp eB.toLinearMap)
    (h : Function.Exact d' f') : Function.Exact d f := by
  intro x
  have hd' (y : A) : eB (d y) = d' (eA y) := LinearMap.congr_fun hd y
  have hf' (y : B) : eC (f y) = f' (eB y) := LinearMap.congr_fun hf y
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h (eB x)).mp (by rw [← hf' x, hx, map_zero])
    refine ⟨eA.symm y, eB.injective ?_⟩
    rw [hd', eA.apply_symm_apply, hy]
  · rintro ⟨y, rfl⟩
    apply eC.injective
    have hxy := (h (d' (eA y))).mpr ⟨eA y, rfl⟩
    rw [hf', hd', hxy, map_zero]

section Extension

variable {G Q : Type} [Group G] [Group Q]
variable (π : G →* Q) (k : ℕ) (r : ℕ → ℕ)

abbrev ExtensionTerm (G : Type) [Group G] (k : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  Fin (ExtensionRank k r n) →₀ MonoidAlgebra ℤ G

abbrev ExtensionBlock (G : Type) [Group G] (k : ℕ) (r : ℕ → ℕ) (p q : ℕ) :=
  RowBlock (quotientDegree k r (p + q)) p →₀ MonoidAlgebra ℤ G

noncomputable def blockLattice (s : Q → G) (hs : Function.RightInverse s π)
    (e : Multiplicative (Fin k → ℤ) ≃* π.ker) (p q : ℕ) :
    ExtensionBlock G k r p q ≃ₗ[ℤ] (Fin (r p) × Q) →₀ (cubicalResolution k).term q :=
  (Finsupp.domLCongr (extensionBlockEquiv k r p q)).trans (cosetBlockEquiv π s hs k q e)

noncomputable def extensionBlockDifferential (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (p q : ℕ) : ExtensionBlock G k r p (q + 1) →ₗ[ℤ] ExtensionBlock G k r p q :=
  let E₀ : ExtensionBlock G k r p q ≃ₗ[ℤ] _ := Finsupp.domLCongr (extensionBlockEquiv k r p q)
  let E₁ : ExtensionBlock G k r p (q + 1) ≃ₗ[ℤ] _ := Finsupp.domLCongr (extensionBlockEquiv k r p (q + 1))
  E₀.symm.toLinearMap.comp ((cubicalGroupDifferential k q (fun a =>
    (e (Multiplicative.ofAdd (Pi.single a 1)) : G))).comp E₁.toLinearMap)

theorem blockLattice_differential (s : Q → G) (hs : Function.RightInverse s π)
    (e : Multiplicative (Fin k → ℤ) ≃* π.ker) (p q : ℕ) :
    (blockLattice π k r s hs e p q).toLinearMap.comp (extensionBlockDifferential π k r e p q) =
      (Finsupp.mapRange.linearMap ((cubicalResolution k).differential q)).comp
        (blockLattice π k r s hs e p (q + 1)).toLinearMap := by
  apply LinearMap.ext
  intro x
  simp only [blockLattice, extensionBlockDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (cosetBlockEquiv_cubicalGroupDifferential π s hs k q e)
    (Finsupp.domLCongr (extensionBlockEquiv k r p (q + 1)) x)

theorem exact_extensionBlock (hπ : Function.Surjective π)
    (e : Multiplicative (Fin k → ℤ) ≃* π.ker) (p q : ℕ) :
    Function.Exact (extensionBlockDifferential π k r e p (q + 1))
      (extensionBlockDifferential π k r e p q) := by
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  exact exact_of_linear_ladder (blockLattice π k r s hs e p (q + 2))
    (blockLattice π k r s hs e p (q + 1)) (blockLattice π k r s hs e p q) _ _ _ _
    (blockLattice_differential π k r s hs e p (q + 1))
    (blockLattice_differential π k r s hs e p q)
    (exact_finsupp_mapRange _ _ ((cubicalResolution k).exact_differential q))

noncomputable def quotientRingRows (I : Type) (Q : Type) [Group Q] :
    (I × Q →₀ ℤ) ≃ₗ[ℤ] I →₀ MonoidAlgebra ℤ Q :=
  (Finsupp.curryLinearEquiv ℤ).trans
    (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℤ).symm)

theorem quotientRingRows_single (I : Type) (Q : Type) [Group Q] (i : I) (q : Q) (a : ℤ) :
    quotientRingRows I Q (Finsupp.single (i, q) a) = Finsupp.single i (MonoidAlgebra.single q a) := by
  rw [quotientRingRows, LinearEquiv.trans_apply, Finsupp.curryLinearEquiv_apply, Finsupp.curry_single]
  exact (Finsupp.mapRange_single (hf := (MonoidAlgebra.coeffLinearEquiv ℤ).symm.map_zero)).trans
    (congrArg (Finsupp.single i) ((MonoidAlgebra.coeffLinearEquiv ℤ).symm_apply_eq.mpr
      (MonoidAlgebra.coeff_single q a).symm))

noncomputable def extensionBlockProjection (p : ℕ) :
    ExtensionBlock G k r p 0 →ₗ[ℤ] Fin (r p) →₀ MonoidAlgebra ℤ Q :=
  (quotientRingRows _ _).toLinearMap.comp
    ((cosetBlockProjection π k).comp (Finsupp.domLCongr (extensionBlockEquiv k r p 0)).toLinearMap)

theorem exact_extensionBlockProjection (hπ : Function.Surjective π)
    (e : Multiplicative (Fin k → ℤ) ≃* π.ker) (p : ℕ) :
    Function.Exact (extensionBlockDifferential π k r e p 0) (extensionBlockProjection π k r p) := by
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  refine exact_of_linear_ladder (blockLattice π k r s hs e p 1) (blockLattice π k r s hs e p 0)
    (quotientRingRows _ _).symm _ _ _ _
    (blockLattice_differential π k r s hs e p 0) ?_
    (exact_finsupp_mapRange _ _ (cubicalResolution k).exact_augmentation)
  apply LinearMap.ext
  intro x
  simp only [extensionBlockProjection, blockLattice, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [cosetBlockProjection_eq_aug π s hs k e, LinearMap.comp_apply, LinearEquiv.coe_coe]

noncomputable def extensionProjection (n : ℕ) :
    ExtensionTerm G k r n →ₗ[ℤ] Fin (r n) →₀ MonoidAlgebra ℤ Q :=
  (extensionBlockProjection π k r n).comp (rowRestrict (quotientDegree k r n) n)

theorem extensionProjection_single (n : ℕ) (i : Fin (ExtensionRank k r n)) (g : G) (a : ℤ) :
    extensionProjection π k r n (Finsupp.single i (MonoidAlgebra.single g a)) =
      if h : quotientDegree k r n i = n then
        Finsupp.single (extensionBlockEquiv k r n 0 ⟨i, h⟩).1 (MonoidAlgebra.single (π g) a)
      else 0 := by
  rw [extensionProjection, LinearMap.comp_apply, rowRestrict_single]
  split
  · simp only [extensionBlockProjection, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_single]
    obtain ⟨i', c⟩ := extensionBlockEquiv k r n 0 ⟨i, ‹_›⟩
    rw [cosetBlockProjection_single, quotientRingRows_single]
  · exact map_zero _

private def emptyShape (k : ℕ) : CubeShape k 0 :=
  match k with
  | 0 => PUnit.unit
  | k + 1 => emptyShape k

theorem extensionProjection_surjective (hπ : Function.Surjective π) (n : ℕ) :
    Function.Surjective (extensionProjection π k r n) := by
  obtain ⟨s, hs⟩ := hπ.hasRightInverse
  let E := extensionBlockEquiv k r n 0
  let S : (Fin (r n) →₀ MonoidAlgebra ℤ Q) →ₗ[ℤ] ExtensionTerm G k r n :=
    Finsupp.lsum ℤ fun i => (Finsupp.lsingle (E.symm (i, emptyShape k)).val).comp
      (MonoidAlgebra.mapDomainLinearMap ℤ ℤ s)
  have h : (extensionProjection π k r n).comp S = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro i
    apply MonoidAlgebra.lhom_ext'
    intro q
    apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
      MonoidAlgebra.lsingle_apply, S]
    have hp : quotientDegree k r n (E.symm (i, emptyShape k)).val = n :=
      (E.symm (i, emptyShape k)).property
    rw [Finsupp.lsum_single, LinearMap.comp_apply, MonoidAlgebra.mapDomainLinearMap_single,
      Finsupp.lsingle_apply, extensionProjection_single, dif_pos hp, hs q]
    have hE : E ⟨(E.symm (i, emptyShape k)).val, hp⟩ = (i, emptyShape k) :=
      E.apply_symm_apply (i, emptyShape k)
    rw [show extensionBlockEquiv k r n 0 = E from rfl, hE]
  intro x
  exact ⟨S x, LinearMap.congr_fun h x⟩

end Extension
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp CategoryTheory

def cubeFaceTerms (k n : ℕ) (c : CubeShape k (n + 1)) :
    List (CubeShape k n × Option (Fin k) × ℤ) :=
  (cubeFaces k n c).flatMap fun (b, a, z) => [(b, some a, z), (b, none, -z)]

private def verticalRowsFromIndex (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : ExtensionIndex k r (n + 1)) :
    List (Fin (ExtensionRank k r n) × Option (Fin k) × ℤ) :=
  match h : i.1.val with
  | 0 => []
  | q + 1 =>
    let a : Fin (r (n - q)) := i.2.1.cast (congrArg r (by rw [h]; omega))
    let c : CubeShape k (q + 1) := cast (congrArg (CubeShape k) h) i.2.2
    (cubeFaceTerms k q c).map fun (b, a', z) =>
      let j : Fin (n + 1) := ⟨q, by have := i.1.isLt; omega⟩
      ((extensionIndexEquiv k r n).symm ⟨j, a, b⟩, a', z)

def extensionVerticalRows (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : Fin (ExtensionRank k r (n + 1))) :
    List (Fin (ExtensionRank k r n) × Option (Fin k) × ℤ) :=
  verticalRowsFromIndex k r n (extensionIndexEquiv k r (n + 1) i)

theorem extensionVerticalRows_at_block (k : ℕ) (r : ℕ → ℕ) (p q : ℕ)
    (a : Fin (r p)) (c : CubeShape k (q + 1)) :
    extensionVerticalRows k r (p + q) ((extensionBlockEquiv k r p (q + 1)).symm (a, c)).val =
      (cubeFaceTerms k q c).map fun (b, ax, z) =>
        (((extensionBlockEquiv k r p q).symm (a, b)).val, ax, z) := by
  rw [extensionVerticalRows, extensionBlockEquiv_symm_val]
  change verticalRowsFromIndex k r (p + q)
    ((extensionIndexEquiv k r (p + (q + 1))) ((extensionIndexEquiv k r (p + (q + 1))).symm
      ⟨⟨q + 1, by omega⟩, (a.cast (congrArg r (Nat.add_sub_cancel p (q + 1))).symm, c)⟩)) = _
  rw [Equiv.apply_symm_apply]
  simp only [verticalRowsFromIndex, Fin.val_mk, Fin.cast_cast, cast_eq]
  apply congrArg (fun f => (cubeFaceTerms k q c).map f)
  funext t
  obtain ⟨b, ax, z⟩ := t
  rw [extensionBlockEquiv_symm_val]

theorem extensionVerticalRows_preserve_degree (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : Fin (ExtensionRank k r (n + 1))) {t : Fin (ExtensionRank k r n) × Option (Fin k) × ℤ}
    (ht : t ∈ extensionVerticalRows k r n i) :
    quotientDegree k r n t.1 = quotientDegree k r (n + 1) i := by
  unfold extensionVerticalRows at ht
  unfold quotientDegree
  generalize he : extensionIndexEquiv k r (n + 1) i = j at ht ⊢
  unfold verticalRowsFromIndex at ht
  split at ht
  · contradiction
  · rename_i q hq
    obtain ⟨⟨b, ax, z⟩, _, rfl⟩ := List.mem_map.mp ht
    simp only [Equiv.apply_symm_apply, Fin.val_mk, hq, Nat.succ_sub_succ_eq_sub]

noncomputable def extensionVerticalColumn {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (axes : Fin k → G) (i : Fin (ExtensionRank k r (n + 1))) : ExtensionTerm G k r n :=
  ((extensionVerticalRows k r n i).map fun (j, a, z) =>
    Finsupp.single j (MonoidAlgebra.single (a.elim 1 axes) z)).sum

private theorem sum_over_flatMap {I A : Type*} [AddMonoid A] (l : List I) (f : I → List A) :
    (l.flatMap f).sum = (l.map fun i => (f i).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem extensionVerticalColumn_at_block {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ) (p q : ℕ)
    (axes : Fin k → G) (a : Fin (r p)) (c : CubeShape k (q + 1)) :
    let E := extensionBlockEquiv k r p q
    extensionVerticalColumn k r (p + q) axes ((extensionBlockEquiv k r p (q + 1)).symm (a, c)).val =
      rowInclude (R := ℤ) (quotientDegree k r (p + q)) p
        ((Finsupp.domLCongr (R := ℤ) E).symm (cubicalGroupColumn k q axes a c)) := by
  dsimp only
  rw [extensionVerticalColumn, extensionVerticalRows_at_block]
  unfold cubeFaceTerms cubicalGroupColumn
  rw [List.map_map, List.map_flatMap, sum_over_flatMap]
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (cubeFaces k q c).map f)
  funext t
  obtain ⟨b, i, z⟩ := t
  simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Option.elim, sub_eq_add_neg, map_add, map_neg, Finsupp.domLCongr_symm,
    Finsupp.domLCongr_single, rowInclude_single, MonoidAlgebra.single_neg, Finsupp.single_neg]

theorem extensionVerticalColumn_mem_filtration {G : Type} [Group G]
    (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (axes : Fin k → G) (i : Fin (ExtensionRank k r (n + 1))) :
    extensionVerticalColumn k r n axes i ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i + 1) := by
  unfold extensionVerticalColumn
  let t := extensionVerticalRows k r n i
  let D (t : Fin (ExtensionRank k r n) × Option (Fin k) × ℤ) : ExtensionTerm G k r n :=
    Finsupp.single t.1 (MonoidAlgebra.single (t.2.1.elim 1 axes) t.2.2)
  change (t.map D).sum ∈ _
  have h (u) (hu : u ∈ t) : D u ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i + 1) :=
    Finsupp.single_mem_supported ℤ _
      (show quotientDegree k r n u.1 < _ from (extensionVerticalRows_preserve_degree k r n i hu) ▸
        Nat.lt_succ_self _)
  have hs (ts : List (Fin (ExtensionRank k r n) × Option (Fin k) × ℤ))
      (hm : ∀ u ∈ ts, D u ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
        (quotientDegree k r (n + 1) i + 1)) :
      (ts.map D).sum ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
        (quotientDegree k r (n + 1) i + 1) := by
    induction ts with
    | nil => exact Submodule.zero_mem _
    | cons u us ih =>
      exact Submodule.add_mem _ (hm u List.mem_cons_self)
        (ih fun v hv => hm v (List.mem_cons_of_mem _ hv))
  exact hs t h

private theorem list_sum_eq_zero_of_mem {A : Type*} [AddMonoid A] (l : List A)
    (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem extensionProjection_verticalColumn {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (axes : Fin k → G)
    (ha : ∀ ax, π (axes ax) = 1) (i : Fin (ExtensionRank k r (n + 1))) :
    extensionProjection π k r n (extensionVerticalColumn k r n axes i) = 0 := by
  unfold extensionVerticalColumn extensionVerticalRows verticalRowsFromIndex
  split
  · exact map_zero _
  · simp only [cubeFaceTerms, List.map_map, List.map_flatMap, sum_over_flatMap]
    simp only [map_list_sum, List.map_map]
    apply list_sum_eq_zero_of_mem
    intro x hx
    obtain ⟨⟨b, ax, z⟩, _, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Option.elim, map_add, extensionProjection_single, ha, map_one]
    split
    · rw [MonoidAlgebra.single_neg, Finsupp.single_neg, add_neg_cancel]
    · exact zero_add _

theorem augmentRows_extensionVerticalColumn {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ)
    (n : ℕ) (axes : Fin k → G) (i : Fin (ExtensionRank k r (n + 1))) :
    augmentRows (extensionVerticalColumn k r n axes i) = 0 := by
  have hs (j : Fin (ExtensionRank k r n)) (g : G) (a : ℤ) :
      augmentRows (Finsupp.single j (MonoidAlgebra.single g a)) = Finsupp.single j a :=
    (Finsupp.mapRange_single (hf := sumGroupRing.map_zero)).trans
      (congrArg (Finsupp.single j) (sumGroupRing_single g a))
  unfold extensionVerticalColumn extensionVerticalRows verticalRowsFromIndex
  split
  · exact map_zero _
  · simp only [cubeFaceTerms, List.map_map, List.map_flatMap, sum_over_flatMap]
    simp only [map_list_sum, List.map_map]
    apply list_sum_eq_zero_of_mem
    intro x hx
    obtain ⟨⟨b, ax, z⟩, _, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Option.elim, map_add, hs, Finsupp.single_neg, add_neg_cancel]

theorem augmentRows_domLCongr {G I J : Type} [Group G] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (x : I →₀ MonoidAlgebra ℤ G) :
    augmentRows (Finsupp.domLCongr (R := ℤ) e x) =
      Finsupp.domLCongr (R := ℤ) e (augmentRows x) := by
  have h : (augmentRows (G := G) (I := J)).comp (Finsupp.domLCongr (R := ℤ) e).toLinearMap =
      (Finsupp.domLCongr (R := ℤ) e).toLinearMap.comp (augmentRows (G := G) (I := I)) := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_single]
    change (Finsupp.mapRange.linearMap sumGroupRing) (Finsupp.single (e i) a) =
      Finsupp.domLCongr (R := ℤ) e ((Finsupp.mapRange.linearMap sumGroupRing) (Finsupp.single i a))
    rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, Finsupp.mapRange_single, Finsupp.domLCongr_single]
  exact LinearMap.congr_fun h x
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

section ExtensionAssembly

variable {G Q : Type} [Group G] [Group Q]
variable (π : G →* Q) (k : ℕ) (r : ℕ → ℕ)
variable (e : Multiplicative (Fin k → ℤ) ≃* π.ker)

abbrev QuotientTerm (Q : Type) [Group Q] (r : ℕ → ℕ) (n : ℕ) :=
  Fin (r n) →₀ MonoidAlgebra ℤ Q

private theorem extensionProjection_comp_rowInclude (n : ℕ) :
    (extensionProjection π k r n).comp (rowInclude (quotientDegree k r n) n) =
      extensionBlockProjection π k r n := by
  apply LinearMap.ext
  intro x
  exact congrArg (extensionBlockProjection π k r n) (rowRestrict_rowInclude (quotientDegree k r n) n x)

theorem exact_at_succ_of_extension (hπ : Function.Surjective π)
    (d : ∀ n : ℕ, ExtensionTerm G k r (n + 1) →ₗ[ℤ] ExtensionTerm G k r n)
    (qd : ∀ n : ℕ, QuotientTerm Q r (n + 1) →ₗ[ℤ] QuotientTerm Q r n)
    (n : ℕ)
    (hsq : (d n).comp (d (n + 1)) = 0)
    (hq : Function.Exact (qd (n + 1)) (qd n))
    (hcomm : ∀ j ≤ n + 1, (extensionProjection π k r j).comp (d j) =
      (qd j).comp (extensionProjection π k r (j + 1)))
    (hfil : ∀ j ≤ n + 1, ∀ b, ∀ x ∈ rowFiltration (R := ℤ) (quotientDegree k r (j + 1)) b,
      d j x ∈ rowFiltration (R := ℤ) (quotientDegree k r j) b)
    (hblock : ∀ p q, p + q ≤ n + 1 →
      rowBlockMap (quotientDegree k r (p + (q + 1))) (quotientDegree k r (p + q)) (d (p + q)) p =
        extensionBlockDifferential π k r e p q) :
    Function.Exact (d (n + 1)) (d n) := by
  refine exact_of_row_blocks (quotientDegree k r (n + 2)) (quotientDegree k r (n + 1))
    (quotientDegree k r n) (n + 1) (quotientDegree_le k r (n + 1))
    (d (n + 1)) (d n) hsq (qd (n + 1)) (qd n) hq
    (extensionProjection π k r (n + 2)) (extensionProjection π k r (n + 1))
    (extensionProjection π k r n) (extensionProjection_surjective π k r hπ (n + 2))
    (hcomm (n + 1) le_rfl) (hcomm n (Nat.le_succ n)) ?_ ?_ (hfil _ le_rfl)
    (hfil _ (Nat.le_succ n)) ?_ ?_
  · intro x hx
    simp only [extensionProjection, LinearMap.comp_apply, rowRestrict_eq_zero_of_mem _ _ hx, map_zero]
  · intro x
    simp only [extensionProjection, LinearMap.comp_apply, rowRestrict_rowInclude]
  · intro p hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hp)
    change Function.Exact (rowBlockMap (quotientDegree k r (p + (q + 2)))
      (quotientDegree k r (p + (q + 1))) (d (p + (q + 1))) p)
      (rowBlockMap (quotientDegree k r (p + (q + 1))) (quotientDegree k r (p + q)) (d (p + q)) p)
    rw [hblock p (q + 1) le_rfl, hblock p q (Nat.le_succ _)]
    exact exact_extensionBlock π k r hπ e p q
  · rw [extensionProjection_comp_rowInclude]
    rw [show rowBlockMap (quotientDegree k r (n + 2)) (quotientDegree k r (n + 1)) (d (n + 1)) (n + 1) =
      extensionBlockDifferential π k r e (n + 1) 0 from hblock (n + 1) 0 le_rfl]
    exact exact_extensionBlockProjection π k r hπ e (n + 1)

theorem exact_at_zero_of_extension (hπ : Function.Surjective π)
    (d : ExtensionTerm G k r 1 →ₗ[ℤ] ExtensionTerm G k r 0)
    (qd : QuotientTerm Q r 1 →ₗ[ℤ] QuotientTerm Q r 0)
    (qε : QuotientTerm Q r 0 →ₗ[ℤ] ℤ)
    (hq : Function.Exact qd qε)
    (hcomm : (extensionProjection π k r 0).comp d = qd.comp (extensionProjection π k r 1))
    (hblock : rowBlockMap (quotientDegree k r 1) (quotientDegree k r 0) d 0 =
      extensionBlockDifferential π k r e 0 0) :
    Function.Exact d (qε.comp (extensionProjection π k r 0)) := by
  intro x
  constructor
  · intro hx
    obtain ⟨v, hv⟩ := (hq (extensionProjection π k r 0 x)).mp hx
    obtain ⟨y, hy⟩ := extensionProjection_surjective π k r hπ 1 v
    let t := x - d y
    have ht : extensionProjection π k r 0 t = 0 := by
      change extensionProjection π k r 0 (x - d y) = 0
      rw [map_sub]
      have hh := LinearMap.congr_fun hcomm y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hy, hv] at hh
      rw [hh, sub_self]
    have ht' : extensionBlockProjection π k r 0 (rowRestrict (R := ℤ) (quotientDegree k r 0) 0 t) = 0 := ht
    obtain ⟨w, hw⟩ := (exact_extensionBlockProjection π k r hπ e 0
      (rowRestrict (quotientDegree k r 0) 0 t)).mp ht'
    rw [← hblock, rowBlockMap, LinearMap.comp_apply, LinearMap.comp_apply] at hw
    refine ⟨y + rowInclude (R := ℤ) (quotientDegree k r 1) 0 w, ?_⟩
    rw [map_add]
    have hw' : d (rowInclude (R := ℤ) (quotientDegree k r 1) 0 w) = t := by
      apply Finsupp.ext
      intro i
      have hi : quotientDegree k r 0 i = 0 := Nat.eq_zero_of_le_zero (quotientDegree_le k r 0 i)
      exact congrArg (fun z : ExtensionBlock G k r 0 0 => z ⟨i, hi⟩) hw
    rw [hw']
    dsimp only [t]
    abel
  · rintro ⟨y, rfl⟩
    have hh := LinearMap.congr_fun hcomm y
    change qε ((extensionProjection π k r 0).comp d y) = 0
    rw [hh, LinearMap.comp_apply]
    exact (hq _).mpr ⟨_, rfl⟩

end ExtensionAssembly
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986
open OMA.P_mo_90076.Part4

private def packedDigit (width : ℕ) (data i : ℕ) : ℕ :=
  (data >>> (width * i)) &&& ((1 <<< width) - 1)

private def pairEntry (data i : ℕ) : ℕ × ℕ × ℕ :=
  let w := packedDigit 27 (data >>> 9) i
  (w &&& 511, (w >>> 9) &&& 511, w >>> 18)

private def pairCount (data : ℕ) : ℕ := data &&& 511

private def pairSearch (data key : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let t := pairEntry data mid
      if key = t.1 then some t.2
      else if key < t.1 then pairSearch data key fuel lo mid
      else pairSearch data key fuel (mid + 1) hi
    else none

private theorem pairSearch_sound (data key fuel lo hi : ℕ) (value : ℕ × ℕ)
    (h : pairSearch data key fuel lo hi = some value) :
    ∃ i, lo ≤ i ∧ i < hi ∧ pairEntry data i = (key, value) := by
  induction fuel generalizing lo hi with
  | zero => simp [pairSearch] at h
  | succ fuel ih =>
    unfold pairSearch at h
    split at h
    next hlt =>
      let mid := (lo + hi) / 2
      let t := pairEntry data mid
      change (if key = t.1 then some t.2 else if key < t.1 then
        pairSearch data key fuel lo mid else pairSearch data key fuel (mid + 1) hi) = _ at h
      have hmid : lo ≤ mid ∧ mid < hi := by dsimp [mid]; omega
      split at h
      next heq =>
        exact ⟨mid, hmid.1, hmid.2, Prod.ext heq.symm (Option.some.inj h)⟩
      next _ =>
        split at h
        · obtain ⟨i, hi₀, hi₁, ht⟩ := ih lo mid h
          exact ⟨i, hi₀, hi₁.trans hmid.2, ht⟩
        · obtain ⟨i, hi₀, hi₁, ht⟩ := ih (mid + 1) hi h
          exact ⟨i, by omega, hi₁, ht⟩
    next _ => cases h

private def tableBlock (d : ℕ) (bs : List (List ℕ)) (i : ℕ) : ℕ :=
  (((bs[i / 16]?).getD [])[i % 16]?).getD d

private theorem tableBlock_default (d : ℕ) (bs : List (List ℕ)) (i : ℕ)
    (h : 16 * bs.length ≤ i) : tableBlock d bs i = d := by
  have hi : bs.length ≤ i / 16 := by omega
  simp [tableBlock, List.getElem?_eq_none hi]

def packedPairRep (rows : List (List ℕ)) (pair : ℕ × ℕ) : ℕ × ℕ :=
  let data := tableBlock 0 rows pair.1
  (pairSearch data pair.2 10 0 (pairCount data)).getD pair

def checkPairRepRow (test : ℕ → ℕ → ℕ → ℕ → Bool) (rows : List (List ℕ)) (i : ℕ) : Bool :=
  let data := tableBlock 0 rows i
  (List.range (pairCount data)).all fun j =>
    let (b, a', b') := pairEntry data j
    test i b a' b'

theorem packedPairRep_sound {G : Type} [Group G] (word : ℕ → G) (rows : List (List ℕ))
    (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (ht : ∀ i j a b, test i j a b = true → word i * word j = word a * word b)
    (h : ∀ i < 16 * rows.length, checkPairRepRow test rows i = true) (i j : ℕ) :
    word i * word j = word (packedPairRep rows (i, j)).1 * word (packedPairRep rows (i, j)).2 := by
  unfold packedPairRep
  let data := tableBlock 0 rows i
  change _ = word ((pairSearch data j 10 0 (pairCount data)).getD (i, j)).1 *
    word ((pairSearch data j 10 0 (pairCount data)).getD (i, j)).2
  cases he : pairSearch data j 10 0 (pairCount data) with
  | none => rfl
  | some value =>
    obtain ⟨t, _, ht₁, ht₂⟩ := pairSearch_sound data j 10 0 (pairCount data) value he
    have hi : i < 16 * rows.length := by
      by_contra hn
      have hz : data = 0 := by exact tableBlock_default 0 rows i (by omega)
      rw [hz] at ht₁
      exact Nat.not_lt_zero _ ht₁
    have hr := List.all_eq_true.mp (h i hi) t (List.mem_range.mpr ht₁)
    change (let (b, a', b') := pairEntry data t; test i b a' b') = true at hr
    rw [ht₂] at hr
    exact ht i j value.1 value.2 hr

def unpackCoeffTable (data : ℕ) : CoeffTable := binaryCoeffTable data

private def packedCoeffAt (bits : List (List ℕ)) (i : ℕ) : CoeffTable :=
  unpackCoeffTable (tableBlock 17 bits i)

private def pcWordAt (words : Array PcWord) (i : ℕ) : PcWord := words[i]?.getD []

def checkWordCoefficients (words : Array PcWord) (bits : List (List ℕ)) (i : ℕ) : Bool :=
  (evalPcTableFast (pcWordAt words i)).val == packedCoeffAt bits i

private theorem packedOne : unpackCoeffTable 17 = tableOne := by decide +kernel

theorem checkedWordCoefficients (words : Array PcWord) (bits : List (List ℕ))
    (he : words.size ≤ 16 * bits.length)
    (hword : ∀ i < 16 * bits.length, checkWordCoefficients words bits i = true) (i : ℕ) :
    (evalPcTable (pcWordAt words i)).val = packedCoeffAt bits i := by
  by_cases hi : i < 16 * bits.length
  · rw [evalPcTable_eq_fast]
    exact beq_iff_eq.mp (hword i hi)
  · have hi' : words.size ≤ i := by omega
    rw [pcWordAt, packedCoeffAt, Array.getElem?_eq_none hi', tableBlock_default 17 bits i (by omega), packedOne]
    rfl

def checkWordProduct (bits : List (List ℕ)) (n i j a b : ℕ) : Bool :=
  ((tableMul (packedCoeffAt bits i) (packedCoeffAt bits j)).take n) ==
    ((tableMul (packedCoeffAt bits a) (packedCoeffAt bits b)).take n)

private def packedSignedDigit (data i : ℕ) : ℤ :=
  let width := (data &&& 7) + 1
  let x := ((data >>> 3) >>> (width * i)) &&& ((1 <<< width) - 1)
  if x % 2 = 0 then (x / 2 : ℕ) else -(Int.ofNat (x / 2 + 1))

private theorem tableAt_unpackCoeffTable (data i : ℕ) :
    tableAt (unpackCoeffTable data) i = if i < 40 then packedSignedDigit data i else 0 := by
  change (((List.range 40).map (packedSignedDigit data))[i]?).getD 0 = _
  by_cases h : i < 40
  · rw [if_pos h, List.getElem?_map, List.getElem?_eq_getElem (by simpa using h)]
    simp only [List.getElem_range, Option.map_some, Option.getD_some]
  · rw [if_neg h, List.getElem?_map, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
    rfl

private def packedTableAt (data i : ℕ) : ℤ :=
  if i < 40 then packedSignedDigit data i else 0

private theorem packedTableAt_eq (bits : List (List ℕ)) (i j : ℕ) :
    packedTableAt (tableBlock 17 bits i) j = tableAt (packedCoeffAt bits i) j := by
  rw [packedCoeffAt, tableAt_unpackCoeffTable]
  rfl

def checkWordProductFast (bits : List (List ℕ)) (n i j a b : ℕ) : Bool :=
  let coeff (i j : ℕ) (s : List (ℕ × ℕ)) :=
    (s.map fun (p, q) => packedTableAt (tableBlock 17 bits i) p *
      packedTableAt (tableBlock 17 bits j) q).sum
  ((wordSplitTable.take n).map (coeff i j)) == ((wordSplitTable.take n).map (coeff a b))

theorem checkWordProductFast_eq (bits : List (List ℕ)) (n i j a b : ℕ) :
    checkWordProductFast bits n i j a b = checkWordProduct bits n i j a b := by
  simp only [checkWordProductFast, checkWordProduct, tableMul, List.map_take, packedTableAt_eq]

-- Each block is the list of coefficients of words of one length, in lexicographic order.
-- The stride spaces the digits so integer multiplication implements concatenation.
private def digitCode (c : ℕ → ℤ) (start len stride : ℕ) : ℤ :=
  (List.range' start len).foldr (fun i acc => c i + Int.ofNat (1 <<< (18 * stride)) * acc) 0

private def productCode (x y : ℕ → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let x₀ := x 0
  let y₀ := y 0
  let y₁ := digitCode y 1 3 1
  let y₂ := digitCode y 4 9 1
  (x₀ * y₀,
   x₀ * y₁ + digitCode x 1 3 1 * y₀,
   x₀ * y₂ + digitCode x 1 3 3 * y₁ + digitCode x 4 9 1 * y₀,
   x₀ * digitCode y 13 27 1 + digitCode x 1 3 9 * y₂ +
     digitCode x 4 9 3 * y₁ + digitCode x 13 27 1 * y₀)

private def checkPackedProduct (bits : List (List ℕ)) (i j a b : ℕ) : Bool :=
  let c (k : ℕ) := packedTableAt (tableBlock 17 bits (k % 512))
  productCode (c i) (c j) == productCode (c a) (c b)

private def productCoeffs (x y : ℕ → ℤ) : List ℤ :=
  wordSplitTable.map fun s => (s.map fun (p, q) => x p * y q).sum

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem productCode_eq (x y : ℕ → ℤ) :
    productCode x y =
      (let v (i : ℕ) := ((productCoeffs x y)[i]?).getD 0
       (v 0, digitCode v 1 3 1, digitCode v 4 9 1, digitCode v 13 27 1)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    simp only [productCode, digitCode, productCoeffs, wordSplitTable,
      List.range'_succ, List.range'_zero, List.foldr_cons, List.foldr_nil,
      List.map_cons, List.map_nil, List.getElem?_cons, Option.getD_some,
      List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
      Nat.reduceEqDiff, Nat.reduceShiftLeft, if_true, if_false]
    ring

private theorem packedTableAt_bound (data i : ℕ) : (packedTableAt data i).natAbs ≤ 128 := by
  unfold packedTableAt packedSignedDigit
  split
  · have hw : (data &&& 7) + 1 ≤ 8 := by have := Nat.and_le_right (n := data) (m := 7); omega
    have hm : (1 <<< ((data &&& 7) + 1)) ≤ 256 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_le_pow_right (by decide) hw
    have hx := Nat.and_le_right (n := (data >>> 3) >>> (((data &&& 7) + 1) * i))
      (m := (1 <<< ((data &&& 7) + 1)) - 1)
    dsimp only
    split <;> simp only [Int.natAbs_ofNat', Int.natAbs_natCast, Int.natAbs_neg] <;> omega
  · decide

private theorem sumAbs_le {bound : ℕ} (xs : List ℤ) (h : ∀ x ∈ xs, x.natAbs ≤ bound) :
    xs.sum.natAbs ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have hx := h x List.mem_cons_self
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    exact (Int.natAbs_add_le _ _).trans (by omega)

private theorem productCoeffs_bound (x y i : ℕ) :
    (((productCoeffs (packedTableAt x) (packedTableAt y))[i]?).getD 0).natAbs ≤ 65536 := by
  unfold productCoeffs
  rw [List.getElem?_map]
  cases h : wordSplitTable[i]? with
  | none => simp
  | some s =>
    change ((s.map fun (p, q) => packedTableAt x p * packedTableAt y q).sum).natAbs ≤ 65536
    have hmem := List.mem_of_getElem? h
    have hlen := List.all_eq_true.mp
      (show wordSplitTable.all (fun a => decide (a.length ≤ 4)) = true by decide +kernel) s hmem
    have hlen : s.length ≤ 4 := of_decide_eq_true hlen
    have hsum := sumAbs_le (bound := 16384)
      (s.map fun (p, q) => packedTableAt x p * packedTableAt y q) (by
        intro z hz
        obtain ⟨⟨p, q⟩, _, rfl⟩ := List.mem_map.mp hz
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (packedTableAt_bound x p) (packedTableAt_bound y q))
    rw [List.length_map] at hsum
    exact hsum.trans (by omega)

private theorem digitCode_inj {f g : ℕ → ℤ}
    (hf : ∀ i, (f i).natAbs ≤ 65536) (hg : ∀ i, (g i).natAbs ≤ 65536)
    (start len : ℕ) (h : digitCode f start len 1 = digitCode g start len 1) :
    ∀ i, start ≤ i → i < start + len → f i = g i := by
  induction len generalizing start with
  | zero => intro i hl hr; omega
  | succ n ih =>
    change f start + (262144 : ℤ) * digitCode f (start + 1) n 1 =
      g start + (262144 : ℤ) * digitCode g (start + 1) n 1 at h
    have hhead : f start = g start := by
      have := hf start
      have := hg start
      omega
    intro i hl hr
    by_cases hi : i = start
    · simpa only [hi] using hhead
    · exact ih (start + 1) (by omega) i (by omega) (by omega)

private theorem checkPackedProduct_sound (bits : List (List ℕ)) (i j a b : ℕ)
    (h : checkPackedProduct bits i j a b = true) :
    checkWordProductFast bits 40 (i % 512) (j % 512) (a % 512) (b % 512) = true := by
  unfold checkPackedProduct at h
  let c (k : ℕ) := packedTableAt (tableBlock 17 bits (k % 512))
  change (productCode (c i) (c j) == productCode (c a) (c b)) = true at h
  have he := beq_iff_eq.mp h
  rw [productCode_eq, productCode_eq] at he
  let u := productCoeffs (c i) (c j)
  let v := productCoeffs (c a) (c b)
  let f (k : ℕ) := u[k]?.getD 0
  let g (k : ℕ) := v[k]?.getD 0
  change (f 0, digitCode f 1 3 1, digitCode f 4 9 1, digitCode f 13 27 1) =
    (g 0, digitCode g 1 3 1, digitCode g 4 9 1, digitCode g 13 27 1) at he
  have hf := productCoeffs_bound (tableBlock 17 bits (i % 512)) (tableBlock 17 bits (j % 512))
  have hg := productCoeffs_bound (tableBlock 17 bits (a % 512)) (tableBlock 17 bits (b % 512))
  have h₀ := congrArg Prod.fst he
  have h₁ := digitCode_inj (f := f) (g := g) hf hg 1 3 (congrArg (fun t => t.2.1) he)
  have h₂ := digitCode_inj (f := f) (g := g) hf hg 4 9 (congrArg (fun t => t.2.2.1) he)
  have h₃ := digitCode_inj (f := f) (g := g) hf hg 13 27 (congrArg (fun t => t.2.2.2) he)
  change (u == v) = true
  apply beq_iff_eq.mpr
  apply List.ext_getElem
  · simp [u, v, productCoeffs]
  · intro k hku hkv
    have hlen : wordSplitTable.length = 40 := rfl
    have hk : k < 40 := by simpa only [u, productCoeffs, List.length_map, hlen] using hku
    have hfg : f k = g k := by
      by_cases hzero : k = 0
      · simpa only [hzero] using h₀
      by_cases hone : k < 4
      · exact h₁ k (by omega) hone
      by_cases htwo : k < 13
      · exact h₂ k (by omega) htwo
      exact h₃ k (by omega) hk
    simpa only [f, g, List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hkv, Option.getD_some] using hfg

private theorem truncCoeff_prefix_ext {u v : Trunc3}
    (h : (truncCoeffs u).take 13 = (truncCoeffs v).take 13) :
    TruncAlg.restrict (show 2 ≤ 3 by decide) u =
      TruncAlg.restrict (show 2 ≤ 3 by decide) v := by
  apply TruncAlg.ext
  intro w
  let w' : {w : List (Fin 3) // w.length ≤ 3} := ⟨w.val, w.property.trans (by decide)⟩
  have hw : w' ∈ boundedWords.take 13 := by
    obtain ⟨l, hl⟩ := w
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · change (⟨[], by decide⟩ : {w : List (Fin 3) // w.length ≤ 3}) ∈ _
      decide +kernel
    · change (⟨[a], by simp⟩ : {w : List (Fin 3) // w.length ≤ 3}) ∈ _
      fin_cases a <;> decide +kernel
    · change (⟨[a, b], by simp⟩ : {w : List (Fin 3) // w.length ≤ 3}) ∈ _
      fin_cases a <;> fin_cases b <;> decide +kernel
    · simp at hl
  simp only [truncCoeffs, ← List.map_take] at h
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hw
  have hd := congrArg (fun l : List ℤ => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, he, Option.map_some,
    Option.some.injEq] at hd
  exact hd

theorem evalPcWord_product_eq_of_prefix {u v u' v' : PcWord} {a b a' b' : CoeffTable}
    (ha : (evalPcTable u).val = a) (hb : (evalPcTable v).val = b)
    (ha' : (evalPcTable u').val = a') (hb' : (evalPcTable v').val = b')
    (h : (tableMul a b).take 13 = (tableMul a' b').take 13) :
    evalPcWord 2 u * evalPcWord 2 v = evalPcWord 2 u' * evalPcWord 2 v' := by
  have he := truncCoeff_prefix_ext (u := (freeNilpotentMagnus 3 3 (evalPcWord 3 u * evalPcWord 3 v)).val)
    (v := (freeNilpotentMagnus 3 3 (evalPcWord 3 u' * evalPcWord 3 v')).val) (by
      change (unitTable (freeNilpotentMagnus 3 3 (evalPcWord 3 u * evalPcWord 3 v))).val.take 13 =
        (unitTable (freeNilpotentMagnus 3 3 (evalPcWord 3 u' * evalPcWord 3 v'))).val.take 13
      simp only [map_mul, unitTable_mul, unitTable_evalPcWord, unitTableMul,
        ha, hb, ha', hb', h])
  let π := freeNilpotentProjection 3 (show 2 ≤ 3 by decide)
  have he' : freeNilpotentMagnus 3 2 (π (evalPcWord 3 u * evalPcWord 3 v)) =
      freeNilpotentMagnus 3 2 (π (evalPcWord 3 u' * evalPcWord 3 v')) := by
    apply Units.ext
    simp only [π, freeNilpotentMagnus_projection, Units.coe_map]
    exact he
  exact (by simpa only [π, map_mul, evalPcWord_project] using magnusInjective32 he')

theorem checkWordProduct_sound₂ (words : Array PcWord) (bits : List (List ℕ))
    (hw : ∀ i, (evalPcTable (pcWordAt words i)).val = packedCoeffAt bits i)
    (i j a b : ℕ) (h : checkWordProduct bits 13 i j a b = true) :
    evalPcWord 2 (pcWordAt words i) * evalPcWord 2 (pcWordAt words j) =
      evalPcWord 2 (pcWordAt words a) * evalPcWord 2 (pcWordAt words b) :=
  evalPcWord_product_eq_of_prefix (hw i) (hw j) (hw a) (hw b) (beq_iff_eq.mp h)

private theorem tableMul_length (a b : CoeffTable) : (tableMul a b).length = 40 := by
  unfold tableMul
  rw [List.length_map]
  rfl

theorem checkWordProduct_sound₃ (words : Array PcWord) (bits : List (List ℕ))
    (hw : ∀ i, (evalPcTable (pcWordAt words i)).val = packedCoeffAt bits i)
    (i j a b : ℕ) (h : checkWordProduct bits 40 i j a b = true) :
    evalPcWord 3 (pcWordAt words i) * evalPcWord 3 (pcWordAt words j) =
      evalPcWord 3 (pcWordAt words a) * evalPcWord 3 (pcWordAt words b) := by
  apply evalPcWord_product_eq_of_table (hw i) (hw j) (hw a) (hw b)
  have ht := beq_iff_eq.mp h
  change ((tableMul (packedCoeffAt bits i) (packedCoeffAt bits j)).take 40) =
    ((tableMul (packedCoeffAt bits a) (packedCoeffAt bits b)).take 40) at ht
  simpa only [List.take_of_length_le (tableMul_length _ _).le] using ht
end OMA.Mo288986

namespace OMA.Mo288986

open CategoryTheory

private def radixPartition {I : Type*} (key : I → ℕ) : ℕ → List I → List I
  | 0, terms => terms
  | _, [] => []
  | _, [t] => [t]
  | bits + 1, a :: b :: terms =>
    let (left, right) := (a :: b :: terms).partition (fun t => (key t).testBit bits)
    radixPartition key bits left ++ radixPartition key bits right

private theorem radixPartition_perm {I : Type*} (key : I → ℕ) (bits : ℕ) (terms : List I) :
    (radixPartition key bits terms).Perm terms := by
  induction bits generalizing terms with
  | zero => exact List.Perm.refl _
  | succ bits ih =>
    rcases terms with _ | ⟨a, _ | ⟨b, ts⟩⟩
    · exact List.Perm.nil
    · exact List.Perm.refl _
    · simp only [radixPartition, List.partition_eq_filter_filter]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def radixConsolidate {I : Type*} [DecidableEq I] (key : I → ℕ) (ts : List (I × ℤ)) :
    List (I × ℤ) :=
  combineSparse (radixPartition (key ∘ Prod.fst) 30 ts)

theorem sum_radixConsolidate {I A : Type*} [DecidableEq I] [AddCommGroup A] (key : I → ℕ)
    (v : I → A) (ts : List (I × ℤ)) :
    ((radixConsolidate key ts).map fun t => t.2 • v t.1).sum =
      (ts.map fun t => t.2 • v t.1).sum := by
  rw [radixConsolidate, sum_combineSparse]
  exact ((radixPartition_perm _ _ _).map _).sum_eq
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp CategoryTheory

noncomputable def liftColumns {G I J : Type} [Group G]
    (c : I → J →₀ MonoidAlgebra ℤ G) :
    (I →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] J →₀ MonoidAlgebra ℤ G :=
  (Rep.freeLift ℤ G (Rep.free ℤ G J) c).hom.toLinearMap

theorem liftColumns_single {G I J : Type} [Group G] (c : I → J →₀ MonoidAlgebra ℤ G)
    (i : I) (g : G) (a : ℤ) :
    liftColumns c (Finsupp.single i (MonoidAlgebra.single g a)) =
      a • Representation.free ℤ G J g (c i) :=
  Representation.freeLift_single_single (σ := Representation.free ℤ G J) i g a c

private theorem free_apply_at {G J : Type} [Group G] (g : G) (x : J →₀ MonoidAlgebra ℤ G) (j : J) :
    (Representation.free ℤ G J g x) j = Representation.leftRegular ℤ G g (x j) := by
  have h : Representation.free ℤ G J g =
      Finsupp.mapRange.linearMap (α := J) (Representation.leftRegular ℤ G g) := by
    apply Finsupp.lhom_ext
    intro i a
    rw [Representation.finsupp_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  rw [h, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]

theorem free_mem_rowFiltration {G J : Type} [Group G] (q : J → ℕ) (b : ℕ)
    (g : G) (x : J →₀ MonoidAlgebra ℤ G) (hx : x ∈ rowFiltration (R := ℤ) q b) :
    Representation.free ℤ G J g x ∈ rowFiltration (R := ℤ) q b := by
  rw [mem_rowFiltration_iff] at hx ⊢
  intro j hj
  rw [free_apply_at, hx j hj, map_zero]

theorem rowRestrict_free_action {G J : Type} [Group G] (q : J → ℕ) (b : ℕ)
    (g : G) (x : J →₀ MonoidAlgebra ℤ G) :
    rowRestrict (R := ℤ) q b (Representation.free ℤ G J g x) =
      Representation.free ℤ G (RowBlock q b) g (rowRestrict (R := ℤ) q b x) := by
  apply Finsupp.ext
  intro j
  rw [rowRestrict_apply, free_apply_at, free_apply_at, rowRestrict_apply]

theorem liftColumns_preserve_rowFiltration {G I J : Type} [Group G]
    (p : I → ℕ) (q : J → ℕ) (c : I → J →₀ MonoidAlgebra ℤ G)
    (h : ∀ i, c i ∈ rowFiltration (R := ℤ) q (p i + 1))
    (b : ℕ) (x : I →₀ MonoidAlgebra ℤ G) (hx : x ∈ rowFiltration (R := ℤ) p b) :
    liftColumns c x ∈ rowFiltration (R := ℤ) q b := by
  refine map_rowFiltration_of_columns p q (liftColumns c) ?_ b hx
  intro i a
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change liftColumns c (Finsupp.single i (MonoidAlgebra.single g 1)) ∈ _
    rw [liftColumns_single, one_smul]
    exact free_mem_rowFiltration q _ g _ (h i)
  | add a₁ a₂ h₁ h₂ =>
    rw [Finsupp.single_add, map_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul a a' ha =>
    rw [← Finsupp.smul_single, map_smul]
    exact Submodule.smul_mem _ a ha

theorem decodeColumn_mem_rowFiltration {G J : Type} [Group G]
    (q : J → ℕ) (b : ℕ) (row : ℕ → J) (word : ℕ → G) (terms : List SparseTerm)
    (h : ∀ t ∈ terms, q (row t.1) < b) :
    decodeColumn row word terms ∈ rowFiltration (R := ℤ) q b := by
  induction terms with
  | nil => exact Submodule.zero_mem _
  | cons t ts ih =>
    change Finsupp.single (row t.1) (MonoidAlgebra.single (word t.2.1) t.2.2) +
      decodeColumn row word ts ∈ _
    exact Submodule.add_mem _ (Finsupp.single_mem_supported ℤ _ (h t (List.mem_cons_self)))
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem liftColumns_comp_eq_zero {G I J K : Type} [Group G]
    (c : I → J →₀ MonoidAlgebra ℤ G) (a : J → K →₀ MonoidAlgebra ℤ G)
    (h : ∀ i, liftColumns a (c i) = 0) : (liftColumns a).comp (liftColumns c) = 0 := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    liftColumns_single, LinearMap.zero_apply, map_smul]
  have he : liftColumns a (Representation.free ℤ G J g (c i)) =
      Representation.free ℤ G K g (liftColumns a (c i)) :=
    LinearMap.congr_fun ((Rep.freeLift ℤ G (Rep.free ℤ G K) a).hom.isIntertwining' g) (c i)
  rw [he, h, map_zero, smul_zero]

private theorem extensionProjection_free_action {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (g : G) (x : ExtensionTerm G k r n) :
    extensionProjection π k r n (Representation.free ℤ G _ g x) =
      Representation.free ℤ Q _ (π g) (extensionProjection π k r n x) := by
  let a := extensionProjection π k r n
  have he : a.comp (Representation.free ℤ G _ g) =
      (Representation.free ℤ Q _ (π g)).comp a := by
    apply Finsupp.lhom_ext'
    intro i
    apply MonoidAlgebra.lhom_ext'
    intro t
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
      free_action_single, a, extensionProjection_single, map_mul]
    split
    · rw [free_action_single]
    · rw [map_zero]
  exact LinearMap.congr_fun he x

theorem extensionProjection_liftColumns {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (c : Fin (ExtensionRank k r (n + 1)) → ExtensionTerm G k r n)
    (cq : Fin (r (n + 1)) → Fin (r n) →₀ MonoidAlgebra ℤ Q)
    (h : ∀ i, extensionProjection π k r n (c i) =
      if h : quotientDegree k r (n + 1) i = n + 1 then
        cq (extensionBlockEquiv k r (n + 1) 0 ⟨i, h⟩).1
      else 0) :
    (extensionProjection π k r n).comp (liftColumns c) =
      (liftColumns cq).comp (extensionProjection π k r (n + 1)) := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    liftColumns_single, map_smul, extensionProjection_free_action, extensionProjection_single, h]
  split
  · rw [liftColumns_single]
  · rw [map_zero, smul_zero, map_zero]

theorem rowBlockMap_liftColumns {G I J : Type} [Group G]
    (p : I → ℕ) (q : J → ℕ) (c : I → J →₀ MonoidAlgebra ℤ G) (b : ℕ) :
    rowBlockMap p q (liftColumns c) b =
      liftColumns (fun i : RowBlock p b => rowRestrict (R := ℤ) q b (c i.val)) := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [rowBlockMap, LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    liftColumns_single, rowInclude_single, map_smul, rowRestrict_free_action]

private theorem domLCongr_free_action {G I J : Type} [Group G] (e : I ≃ J) (g : G)
    (x : I →₀ MonoidAlgebra ℤ G) :
    Finsupp.domLCongr (R := ℤ) e (Representation.free ℤ G I g x) =
      Representation.free ℤ G J g (Finsupp.domLCongr (R := ℤ) e x) := by
  have h : (Finsupp.domLCongr (R := ℤ) e).toLinearMap.comp (Representation.free ℤ G I g) =
      (Representation.free ℤ G J g).comp (Finsupp.domLCongr (R := ℤ) e).toLinearMap := by
    apply Finsupp.lhom_ext
    intro i a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.finsupp_single,
      Finsupp.domLCongr_single]
  exact LinearMap.congr_fun h x

private theorem reindex_liftColumns {G I J I' J' : Type} [Group G]
    (eI : I ≃ I') (eJ : J ≃ J') (c : I' → J' →₀ MonoidAlgebra ℤ G) :
    (Finsupp.domLCongr (R := ℤ) eJ.symm).toLinearMap.comp
      ((liftColumns c).comp (Finsupp.domLCongr (R := ℤ) eI).toLinearMap) =
        liftColumns (fun i => Finsupp.domLCongr (R := ℤ) eJ.symm (c (eI i))) := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    liftColumns_single, LinearEquiv.coe_coe, Finsupp.domLCongr_single, map_smul,
    domLCongr_free_action]

theorem extensionBlockDifferential_liftColumns {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (p q : ℕ) :
    let axes (a : Fin k) := (e (Multiplicative.ofAdd (Pi.single a 1)) : G)
    let E₀ := extensionBlockEquiv k r p q
    let E₁ := extensionBlockEquiv k r p (q + 1)
    extensionBlockDifferential π k r e p q =
      liftColumns (fun i => (Finsupp.domLCongr (R := ℤ) E₀).symm
        (cubicalGroupColumn k q axes (E₁ i).1 (E₁ i).2)) := by
  dsimp only
  exact reindex_liftColumns (extensionBlockEquiv k r p (q + 1)) (extensionBlockEquiv k r p q)
    (fun t => cubicalGroupColumn k q (fun a => (e (Multiplicative.ofAdd (Pi.single a 1)) : G)) t.1 t.2)

theorem rowBlockMap_of_verticalColumns {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (p q : ℕ) (correction : Fin (ExtensionRank k r (p + (q + 1))) → ExtensionTerm G k r (p + q))
    (hc : ∀ i, correction i ∈ rowFiltration (R := ℤ) (quotientDegree k r (p + q))
      (quotientDegree k r (p + (q + 1)) i)) :
    let axes (a : Fin k) := (e (Multiplicative.ofAdd (Pi.single a 1)) : G)
    rowBlockMap (quotientDegree k r (p + (q + 1))) (quotientDegree k r (p + q))
      (liftColumns (fun i => extensionVerticalColumn k r (p + q) axes i + correction i)) p =
        extensionBlockDifferential π k r e p q := by
  dsimp only
  rw [rowBlockMap_liftColumns, extensionBlockDifferential_liftColumns]
  apply congrArg liftColumns
  funext i
  have hi := hc i.val
  rw [i.property] at hi
  rw [map_add, rowRestrict_eq_zero_of_mem _ _ hi, add_zero]
  obtain ⟨⟨a, c⟩, rfl⟩ := (extensionBlockEquiv k r p (q + 1)).symm.surjective i
  rw [(extensionBlockEquiv k r p (q + 1)).apply_symm_apply, extensionVerticalColumn_at_block,
    rowRestrict_rowInclude]
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986

theorem kernel21Generator_val_index (j : Fin 3) :
    (kernel21Generator j : FreeNilpotent 3 2) =
      freeNilpotentN3Generator 2 ⟨j.val + 3, by omega⟩ := by
  fin_cases j <;> rfl

theorem kernel32Generator_val_index (j : Fin 8) :
    (kernel32Generator j : FreeNilpotent 3 3) =
      freeNilpotentN3Generator 3 ⟨j.val + 6, by omega⟩ := by
  fin_cases j <;> rfl

theorem n3Generator_eq_one_class_two (i : Fin 14) (h : 6 ≤ i.val) :
    freeNilpotentN3Generator 2 i = 1 := by
  let j : Fin 8 := ⟨i.val - 6, by omega⟩
  have he : (⟨j.val + 6, by omega⟩ : Fin 14) = i := Fin.ext (by dsimp [j]; omega)
  have hh := (kernel32Generator j).property
  change freeNilpotentProjection 3 (Nat.le_succ 2) (kernel32Generator j : FreeNilpotent 3 3) = 1 at hh
  rw [kernel32Generator_val_index, he, freeNilpotentProjection_n3Generator] at hh
  exact hh

theorem n3Generator_eq_one_class_one (i : Fin 14) (h : 3 ≤ i.val) :
    freeNilpotentN3Generator 1 i = 1 := by
  by_cases hl : i.val < 6
  · let j : Fin 3 := ⟨i.val - 3, by omega⟩
    have he : (⟨j.val + 3, by omega⟩ : Fin 14) = i := Fin.ext (by dsimp [j]; omega)
    have hh := (kernel21Generator j).property
    change freeNilpotentProjection 3 (Nat.le_succ 1) (kernel21Generator j : FreeNilpotent 3 2) = 1 at hh
    rw [kernel21Generator_val_index, he, freeNilpotentProjection_n3Generator] at hh
    exact hh
  · have hh := congrArg (freeNilpotentProjection 3 (Nat.le_succ 1))
      (n3Generator_eq_one_class_two i (Nat.le_of_not_gt hl))
    simpa only [freeNilpotentProjection_n3Generator, map_one] using hh

def cutPcWord (limit : ℕ) (w : PcWord) : PcWord :=
  w.filter fun t => t.1.val < limit

private theorem evalPcWord_cut (n limit : ℕ)
    (h : ∀ i : Fin 14, limit ≤ i.val → freeNilpotentN3Generator n i = 1) (w : PcWord) :
    evalPcWord n (cutPcWord limit w) = evalPcWord n w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨i, z⟩ := t
    by_cases hi : i.val < limit
    · have hcons : cutPcWord limit ((i, z) :: w) = (i, z) :: cutPcWord limit w := by
        simp [cutPcWord, hi]
      rw [hcons]
      simp only [evalPcWord, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
    · have hcons : cutPcWord limit ((i, z) :: w) = cutPcWord limit w := by
        simp [cutPcWord, hi]
      rw [hcons, ih]
      simp [evalPcWord, h i (Nat.le_of_not_gt hi)]

theorem evalPcWord_cut_to_two (w : PcWord) :
    evalPcWord 2 (cutPcWord 6 w) = freeNilpotentProjection 3 (Nat.le_succ 2) (evalPcWord 3 w) :=
  (evalPcWord_cut 2 6 n3Generator_eq_one_class_two w).trans
    (evalPcWord_project (Nat.le_succ 2) w).symm

theorem evalPcWord_cut_to_one (w : PcWord) :
    evalPcWord 1 (cutPcWord 3 w) = freeNilpotentProjection 3 (Nat.le_succ 1) (evalPcWord 2 w) :=
  (evalPcWord_cut 1 3 n3Generator_eq_one_class_one w).trans
    (evalPcWord_project (Nat.le_succ 1) w).symm
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

def quotientColumnTerms (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (row : ℕ → Fin (ExtensionRank k r n)) (word : ℕ → PcWord) (cut : PcWord → PcWord)
    (terms : List SparseTerm) : List ((Fin (r n) × PcWord) × ℤ) :=
  terms.filterMap fun (i, j, z) =>
    if h : quotientDegree k r n (row i) = n then
      some (((extensionBlockEquiv k r n 0 ⟨row i, h⟩).1, cut (word j)), z)
    else none

noncomputable def decodeWordTerms {Q I : Type} [Group Q] (eval : PcWord → Q)
    (terms : List ((I × PcWord) × ℤ)) : I →₀ MonoidAlgebra ℤ Q :=
  (terms.map fun t => t.2 • Finsupp.single t.1.1 (MonoidAlgebra.single (eval t.1.2) 1)).sum

theorem extensionProjection_decodeColumn {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (row : ℕ → Fin (ExtensionRank k r n))
    (word : ℕ → PcWord) (eval : PcWord → G) (evalQ : PcWord → Q) (cut : PcWord → PcWord)
    (hcut : ∀ w, π (eval w) = evalQ (cut w)) (terms : List SparseTerm) :
    extensionProjection π k r n (decodeColumn row (eval ∘ word) terms) =
      decodeWordTerms evalQ (quotientColumnTerms k r n row word cut terms) := by
  induction terms with
  | nil => exact map_zero _
  | cons t ts ih =>
    obtain ⟨i, j, z⟩ := t
    change extensionProjection π k r n (Finsupp.single (row i) (MonoidAlgebra.single (eval (word j)) z) +
      decodeColumn row (eval ∘ word) ts) = _
    rw [map_add, ih, extensionProjection_single, hcut]
    simp only [quotientColumnTerms, List.filterMap_cons]
    split
    · simp [decodeWordTerms, Finsupp.smul_single, MonoidAlgebra.smul_single]
    · exact zero_add _

theorem decodeWordTerms_add_eq_zero {Q I : Type} [Group Q] [DecidableEq I]
    (eval : PcWord → Q) (ts us : List ((I × PcWord) × ℤ)) (key : I × PcWord → ℕ)
    (h : radixConsolidate key (ts ++ us) = []) :
    decodeWordTerms eval ts = -decodeWordTerms eval us := by
  have hsum := sum_radixConsolidate key (fun (i, w) =>
    (Finsupp.single i (MonoidAlgebra.single (eval w) 1) : I →₀ MonoidAlgebra ℤ Q)) (ts ++ us)
  rw [h, List.map_nil, List.sum_nil, List.map_append, List.sum_append] at hsum
  exact eq_neg_of_add_eq_zero_left hsum.symm

theorem extensionProjection_eq_zero_of_mem_filtration {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n b : ℕ) (x : ExtensionTerm G k r n)
    (h : x ∈ rowFiltration (R := ℤ) (quotientDegree k r n) b) (hb : b ≤ n) :
    extensionProjection π k r n x = 0 := by
  have h' : x ∈ rowFiltration (R := ℤ) (quotientDegree k r n) n :=
    Finsupp.supported_mono (fun _ hx => Nat.lt_of_lt_of_le hx hb) h
  rw [extensionProjection, LinearMap.comp_apply, rowRestrict_eq_zero_of_mem _ _ h', map_zero]
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

private abbrev N31 := FreeNilpotent 3 1
private abbrev baseπ : N31 →* PUnit.{1} := 1
private def baseSection (_ : PUnit.{1}) : N31 := 1
private def unitPair : PUnit.{1} × PUnit.{1} := (PUnit.unit, PUnit.unit)

private theorem baseSection_right : Function.RightInverse baseSection baseπ := fun _ => rfl

private def baseKernel : N31 ≃* baseπ.ker where
  toFun g := ⟨g, rfl⟩
  invFun g := g.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private noncomputable def baseLattice : Multiplicative (Fin 3 → ℤ) ≃* baseπ.ker :=
  (freeNilpotentOneEquiv 3).symm.trans baseKernel

noncomputable def baseAxes (i : Fin 3) : N31 :=
  baseLattice (Multiplicative.ofAdd (Pi.single i 1))

theorem baseAxes_generator (i : Fin 3) :
    baseAxes i = freeNilpotentN3Generator 1 (i.castLE (by decide)) := by
  have h : baseAxes i = freeNilpotentMk 3 1 (FreeGroup.of i) :=
    (freeNilpotentOneEquiv 3).symm_apply_eq.mpr (freeNilpotentOneEquiv_generator 3 i).symm
  exact h.trans (by fin_cases i <;> rfl)

abbrev BaseTerm (n : ℕ) := PUnit.{1} × CubeShape 3 n →₀ MonoidAlgebra ℤ N31

noncomputable def baseDifferential (n : ℕ) : BaseTerm (n + 1) →ₗ[ℤ] BaseTerm n :=
  cubicalGroupDifferential 3 n baseAxes

private noncomputable def baseCosets (n : ℕ) :
    BaseTerm n ≃ₗ[ℤ] (PUnit.{1} × PUnit.{1}) →₀ (cubicalResolution 3).term n :=
  cosetBlockEquiv baseπ baseSection baseSection_right 3 n baseLattice

noncomputable def baseAugmentation : BaseTerm 0 →ₗ[ℤ] ℤ :=
  (Finsupp.uniqueLinearEquiv ℤ ℤ unitPair).toLinearMap.comp (cosetBlockProjection baseπ 3)

private theorem baseCosets_differential (n : ℕ) :
    (baseCosets n).toLinearMap.comp (baseDifferential n) =
      (Finsupp.mapRange.linearMap ((cubicalResolution 3).differential n)).comp (baseCosets (n + 1)).toLinearMap :=
  cosetBlockEquiv_cubicalGroupDifferential baseπ baseSection baseSection_right 3 n baseLattice

private theorem baseCosets_augmentation :
    baseAugmentation =
      (Finsupp.uniqueLinearEquiv ℤ ℤ unitPair).toLinearMap.comp
        ((Finsupp.mapRange.linearMap (cubicalResolution 3).augmentation).comp (baseCosets 0).toLinearMap) :=
  congrArg ((Finsupp.uniqueLinearEquiv ℤ ℤ unitPair).toLinearMap.comp)
    (cosetBlockProjection_eq_aug baseπ baseSection baseSection_right 3 baseLattice)

theorem exact_baseDifferential (n : ℕ) :
    Function.Exact (baseDifferential (n + 1)) (baseDifferential n) := by
  have hd := congrArg LinearMap.toAddMonoidHom (baseCosets_differential (n + 1)).symm
  have hf := congrArg LinearMap.toAddMonoidHom (baseCosets_differential n).symm
  let d := Finsupp.mapRange.linearMap (α := PUnit.{1} × PUnit.{1}) ((cubicalResolution 3).differential (n + 1))
  let f := Finsupp.mapRange.linearMap (α := PUnit.{1} × PUnit.{1}) ((cubicalResolution 3).differential n)
  exact (Function.Exact.iff_of_ladder_addEquiv (baseCosets (n + 2)).toAddEquiv
    (baseCosets (n + 1)).toAddEquiv (baseCosets n).toAddEquiv
    (f₁₂ := (baseDifferential (n + 1)).toAddMonoidHom) (f₂₃ := (baseDifferential n).toAddMonoidHom)
    (g₁₂ := d.toAddMonoidHom) (g₂₃ := f.toAddMonoidHom) hd hf).mp
    (exact_finsupp_mapRange _ _ ((cubicalResolution 3).exact_differential n))

theorem exact_baseAugmentation : Function.Exact (baseDifferential 0) baseAugmentation := by
  let e := (Finsupp.uniqueLinearEquiv ℤ ℤ unitPair).symm
  have h : e.toLinearMap.comp baseAugmentation =
      (Finsupp.mapRange.linearMap (cubicalResolution 3).augmentation).comp (baseCosets 0).toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [baseCosets_augmentation]
    exact e.apply_symm_apply _
  let d := Finsupp.mapRange.linearMap (α := PUnit.{1} × PUnit.{1}) ((cubicalResolution 3).differential 0)
  let f := Finsupp.mapRange.linearMap (α := PUnit.{1} × PUnit.{1}) (cubicalResolution 3).augmentation
  exact (Function.Exact.iff_of_ladder_addEquiv (baseCosets 1).toAddEquiv
    (baseCosets 0).toAddEquiv e.toAddEquiv
    (f₁₂ := (baseDifferential 0).toAddMonoidHom) (f₂₃ := baseAugmentation.toAddMonoidHom)
    (g₁₂ := d.toAddMonoidHom) (g₂₃ := f.toAddMonoidHom)
    (congrArg LinearMap.toAddMonoidHom (baseCosets_differential 0).symm)
    (congrArg LinearMap.toAddMonoidHom h.symm)).mp
    (exact_finsupp_mapRange _ _ (cubicalResolution 3).exact_augmentation)

noncomputable def baseNumbering (n : ℕ) : Fin (cubeShapeRank 3 n) ≃ PUnit.{1} × CubeShape 3 n where
  toFun i := (PUnit.unit, cubeShapeFinEquiv 3 n i)
  invFun x := (cubeShapeFinEquiv 3 n).symm x.2
  left_inv := (cubeShapeFinEquiv 3 n).symm_apply_apply
  right_inv x := Prod.ext (Subsingleton.elim _ _) ((cubeShapeFinEquiv 3 n).apply_symm_apply x.2)

private noncomputable def numberBaseRows (n : ℕ) :
    (Fin (cubeShapeRank 3 n) →₀ MonoidAlgebra ℤ N31) ≃ₗ[ℤ] BaseTerm n :=
  Finsupp.domLCongr (baseNumbering n)

noncomputable def numberedBaseDifferential (n : ℕ) :
    (Fin (cubeShapeRank 3 (n + 1)) →₀ MonoidAlgebra ℤ N31) →ₗ[ℤ]
      Fin (cubeShapeRank 3 n) →₀ MonoidAlgebra ℤ N31 :=
  (numberBaseRows n).symm.toLinearMap.comp ((baseDifferential n).comp (numberBaseRows (n + 1)).toLinearMap)

noncomputable def numberedBaseAugmentation :
    (Fin (cubeShapeRank 3 0) →₀ MonoidAlgebra ℤ N31) →ₗ[ℤ] ℤ :=
  baseAugmentation.comp (numberBaseRows 0).toLinearMap

theorem exact_numberedBaseDifferential (n : ℕ) :
    Function.Exact (numberedBaseDifferential (n + 1)) (numberedBaseDifferential n) := by
  intro x
  let e (i : ℕ) := numberBaseRows i
  change (e n).symm (baseDifferential n (e (n + 1) x)) = 0 ↔
    ∃ y, (e (n + 1)).symm (baseDifferential (n + 1) (e (n + 2) y)) = x
  constructor
  · intro hx
    have hz := (e n).symm.injective (hx.trans (e n).symm.map_zero.symm)
    obtain ⟨y, hy⟩ := (exact_baseDifferential n _).mp hz
    exact ⟨(e (n + 2)).symm y, by rw [LinearEquiv.apply_symm_apply, hy, LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨y, rfl⟩
    rw [LinearEquiv.apply_symm_apply, (exact_baseDifferential n _).mpr ⟨_, rfl⟩, map_zero]

theorem exact_numberedBaseAugmentation :
    Function.Exact (numberedBaseDifferential 0) numberedBaseAugmentation := by
  intro x
  let e (i : ℕ) := numberBaseRows i
  change baseAugmentation (e 0 x) = 0 ↔ ∃ y, (e 0).symm (baseDifferential 0 (e 1 y)) = x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (exact_baseAugmentation _).mp hx
    exact ⟨(e 1).symm y, by rw [LinearEquiv.apply_symm_apply, hy, LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨y, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    exact (exact_baseAugmentation _).mpr ⟨_, rfl⟩
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp

private theorem cubeShapeRank_zero (k : ℕ) : cubeShapeRank k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem extensionBlockEquiv_top_val (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (a : Fin (r n)) (c : CubeShape k 0) :
    (((extensionBlockEquiv k r n 0).symm (a, c)).val).val = a.val := by
  rw [extensionBlockEquiv_symm_val]
  rw [extensionIndexEquiv, Equiv.symm_trans, Equiv.trans_apply, Equiv.symm_symm, finSigmaFinEquiv_apply]
  have aux (b : Fin (cubeShapeRank k 0)) : b.val = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (b.isLt.trans_eq (cubeShapeRank_zero k)))
  change (∑ i : Fin 0, _) + (_ + cubeShapeRank k 0 * a.val) = a.val
  rw [aux]
  simp [cubeShapeRank_zero]

theorem quotientDegree_eq_top_iff (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : Fin (ExtensionRank k r n)) :
    quotientDegree k r n i = n ↔ i.val < r n := by
  constructor
  · intro h
    let j := extensionBlockEquiv k r n 0 ⟨i, h⟩
    have hj : (extensionBlockEquiv k r n 0).symm j = ⟨i, h⟩ :=
      (extensionBlockEquiv k r n 0).symm_apply_apply _
    have hv := extensionBlockEquiv_top_val k r n j.1 j.2
    rw [Prod.mk.eta, hj] at hv
    exact hv ▸ j.1.isLt
  · intro hi
    let e := extensionBlockEquiv k r n 0
    let j := e.symm (⟨i.val, hi⟩, emptyShape k)
    have hji : j.val = i := Fin.ext (extensionBlockEquiv_top_val k r n ⟨i.val, hi⟩ _)
    exact hji ▸ j.property

theorem extensionBlockEquiv_top_fst (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (i : Fin (ExtensionRank k r n)) (h : quotientDegree k r n i = n) :
    (extensionBlockEquiv k r n 0 ⟨i, h⟩).1.val = i.val := by
  let e := extensionBlockEquiv k r n 0
  let j := e ⟨i, h⟩
  have hv := extensionBlockEquiv_top_val k r n j.1 j.2
  rw [Prod.mk.eta, show (extensionBlockEquiv k r n 0).symm j = ⟨i, h⟩ from e.symm_apply_apply _] at hv
  exact hv.symm

theorem lmapDomain_decodeWordTerms {G I J : Type} [Group G] (f : I → J)
    (eval : PcWord → G) (ts : List ((I × PcWord) × ℤ)) :
    Finsupp.lmapDomain (MonoidAlgebra ℤ G) ℤ f (decodeWordTerms eval ts) =
      decodeWordTerms eval (ts.map fun ((i, w), z) => ((f i, w), z)) := by
  simp only [decodeWordTerms, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun g => ts.map g)
  funext t
  rcases t with ⟨⟨i, w⟩, z⟩
  simp [Finsupp.lmapDomain_apply]

theorem decodeWordTerms_column {G I : Type} [Group G] (row : ℕ → I)
    (words : ℕ → PcWord) (eval : PcWord → G) (ts : List SparseTerm) :
    decodeColumn row (eval ∘ words) ts =
      decodeWordTerms eval (ts.map fun (i, w, z) => ((row i, words w), z)) := by
  unfold decodeColumn decodeWordTerms
  rw [List.map_map]
  apply congrArg List.sum
  apply congrArg (fun g => ts.map g)
  funext t
  rcases t with ⟨i, w, z⟩
  simp [Function.comp_def, Finsupp.smul_single, MonoidAlgebra.smul_single]
  rfl

def projectRawTerms (r : ℕ) (row : ℕ → ℕ) (word : ℕ → PcWord) (cut : PcWord → PcWord)
    (ts : List SparseTerm) : List ((ℕ × PcWord) × ℤ) :=
  ts.filterMap fun (i, w, z) => if row i < r then some ((row i, cut (word w)), z) else none

theorem projectRawTerms_eq (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (row : ℕ → Fin (ExtensionRank k r n)) (word : ℕ → PcWord) (cut : PcWord → PcWord)
    (ts : List SparseTerm) :
    (quotientColumnTerms k r n row word cut ts).map (fun ((i, w), z) => ((i.val, w), z)) =
      projectRawTerms (r n) (fun i => (row i).val) word cut ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i, j, z⟩ := t
    simp only [quotientColumnTerms, projectRawTerms, List.filterMap_cons]
    by_cases h : quotientDegree k r n (row i) = n
    · rw [dif_pos h, if_pos ((quotientDegree_eq_top_iff k r n _).mp h), List.map_cons,
        extensionBlockEquiv_top_fst]
      exact congrArg (List.cons ((row i |>.val, cut (word j)), z)) ih
    · rw [dif_neg h, if_neg (fun h' => h ((quotientDegree_eq_top_iff k r n _).mpr h'))]
      exact ih

theorem extensionProjection_decode_eq_neg_of_raw {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (n : ℕ) (row : ℕ → Fin (ExtensionRank k r n))
    (words : ℕ → PcWord) (eval : PcWord → G) (evalQ : PcWord → Q) (cut : PcWord → PcWord)
    (hcut : ∀ w, π (eval w) = evalQ (cut w)) (ts : List SparseTerm)
    (qs : List ((Fin (r n) × PcWord) × ℤ)) (key : ℕ × PcWord → ℕ)
    (h : radixConsolidate key (projectRawTerms (r n) (fun i => (row i).val) words cut ts ++
      qs.map (fun ((i, w), z) => ((i.val, w), z))) = []) :
    extensionProjection π k r n (decodeColumn row (eval ∘ words) ts) =
      -decodeWordTerms evalQ qs := by
  rw [extensionProjection_decodeColumn π k r n row words eval evalQ cut hcut]
  apply Finsupp.mapDomain_injective Fin.val_injective
  change Finsupp.lmapDomain (MonoidAlgebra ℤ Q) ℤ Fin.val _ =
    Finsupp.lmapDomain (MonoidAlgebra ℤ Q) ℤ Fin.val _
  rw [map_neg, lmapDomain_decodeWordTerms, lmapDomain_decodeWordTerms, projectRawTerms_eq]
  exact decodeWordTerms_add_eq_zero evalQ _ _ key h
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

noncomputable def ringRowsAugmentation {G I : Type} [Group G] :
    (I →₀ MonoidAlgebra ℤ G) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun _ => sumGroupRing

theorem ringRowsAugmentation_single {G I : Type} [Group G] (i : I) (g : G) (z : ℤ) :
    ringRowsAugmentation (Finsupp.single i (MonoidAlgebra.single g z)) = z := by
  rw [ringRowsAugmentation, Finsupp.lsum_single, sumGroupRing_single]

theorem extensionProjection_aug {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) :
    ringRowsAugmentation.comp (extensionProjection π k r 0) = ringRowsAugmentation := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  have hi : quotientDegree k r 0 i = 0 :=
    Nat.eq_zero_of_le_zero (quotientDegree_le k r 0 i)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply,
    extensionProjection_single, dif_pos hi, ringRowsAugmentation_single]

private theorem exact_neg_left {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (h : Function.Exact d e) :
    Function.Exact (-d) e := by
  intro b
  rw [h b]
  constructor <;> rintro ⟨a, ha⟩ <;> exact ⟨-a, by simpa only [LinearMap.neg_apply, map_neg, neg_neg] using ha⟩

theorem exact_neg_both {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (d : A →ₗ[ℤ] B) (e : B →ₗ[ℤ] C) (h : Function.Exact d e) :
    Function.Exact (-d) (-e) := by
  intro b
  rw [LinearMap.neg_apply, neg_eq_zero]
  exact exact_neg_left d e h b

section Extension

variable {G Q : Type} [Group G] [Group Q]
variable (π : G →* Q) (k : ℕ) (r : ℕ → ℕ)
variable (e : Multiplicative (Fin k → ℤ) ≃* π.ker)

abbrev CorrectionColumns (G : Type) [Group G] (k : ℕ) (r : ℕ → ℕ) :=
  ∀ n, Fin (ExtensionRank k r (n + 1)) → ExtensionTerm G k r n

noncomputable def verticalCorrectionColumns (c : CorrectionColumns G k r)
    (n : ℕ) (i : Fin (ExtensionRank k r (n + 1))) : ExtensionTerm G k r n :=
  extensionVerticalColumn k r n (fun a => (e (Multiplicative.ofAdd (Pi.single a 1)) : G)) i + c n i

noncomputable def verticalCorrectionDifferential (c : CorrectionColumns G k r) (n : ℕ) :
    ExtensionTerm G k r (n + 1) →ₗ[ℤ] ExtensionTerm G k r n :=
  liftColumns (verticalCorrectionColumns π k r e c n)

variable (c : CorrectionColumns G k r)
variable (cq : ∀ n, Fin (r (n + 1)) → QuotientTerm Q r n)

theorem verticalCorrection_comm (n : ℕ)
    (hc : ∀ i, c n i ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i))
    (hp : ∀ i (h : quotientDegree k r (n + 1) i = n + 1),
      extensionProjection π k r n (c n i) =
        -cq n (extensionBlockEquiv k r (n + 1) 0 ⟨i, h⟩).1) :
    (extensionProjection π k r n).comp (verticalCorrectionDifferential π k r e c n) =
      (-liftColumns (cq n)).comp (extensionProjection π k r (n + 1)) := by
  have eqNeg : liftColumns (fun i => -cq n i) = -liftColumns (cq n) := by
    apply Finsupp.lhom_ext'
    intro i
    apply MonoidAlgebra.lhom_ext'
    intro g
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply, LinearMap.neg_apply,
      liftColumns_single, map_neg, smul_neg]
  rw [← eqNeg]
  apply extensionProjection_liftColumns π k r n
  intro i
  rw [verticalCorrectionColumns, map_add, extensionProjection_verticalColumn _ _ _ _ _ (fun a => (e _).property),
    zero_add]
  split
  · exact hp _ _
  · exact extensionProjection_eq_zero_of_mem_filtration π k r n _ _ (hc i)
      (Nat.le_of_lt_succ (lt_of_le_of_ne (quotientDegree_le k r _ _) (by assumption)))

theorem verticalCorrection_fil (n b : ℕ)
    (hc : ∀ i, c n i ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i)) :
    ∀ x ∈ rowFiltration (R := ℤ) (quotientDegree k r (n + 1)) b,
      verticalCorrectionDifferential π k r e c n x ∈
        rowFiltration (R := ℤ) (quotientDegree k r n) b := by
  apply liftColumns_preserve_rowFiltration
  intro i
  apply Submodule.add_mem
  · exact extensionVerticalColumn_mem_filtration k r n _ i
  · exact Finsupp.supported_mono (fun _ hj => Nat.lt_succ_of_lt hj) (hc i)

theorem exact_verticalCorrection_zero (hπ : Function.Surjective π)
    (hq : Function.Exact (liftColumns (cq 0)) ringRowsAugmentation)
    (hc : ∀ i, c 0 i ∈ rowFiltration (R := ℤ) (quotientDegree k r 0)
      (quotientDegree k r 1 i))
    (hp : ∀ i (h : quotientDegree k r 1 i = 1),
      extensionProjection π k r 0 (c 0 i) =
        -cq 0 (extensionBlockEquiv k r 1 0 ⟨i, h⟩).1) :
    Function.Exact (verticalCorrectionDifferential π k r e c 0) ringRowsAugmentation := by
  rw [← extensionProjection_aug π k r]
  exact exact_at_zero_of_extension π k r e hπ _ _ ringRowsAugmentation
    (exact_neg_left _ _ hq) (verticalCorrection_comm π k r e c cq 0 hc hp)
    (rowBlockMap_of_verticalColumns π k r e 0 0 (c 0) hc)

theorem exact_verticalCorrection_succ (hπ : Function.Surjective π) (n : ℕ)
    (hsq : (verticalCorrectionDifferential π k r e c n).comp
      (verticalCorrectionDifferential π k r e c (n + 1)) = 0)
    (hq : Function.Exact (liftColumns (cq (n + 1))) (liftColumns (cq n)))
    (hc : ∀ m ≤ n + 1, ∀ i, c m i ∈ rowFiltration (R := ℤ) (quotientDegree k r m)
      (quotientDegree k r (m + 1) i))
    (hp : ∀ m ≤ n + 1, ∀ i (h : quotientDegree k r (m + 1) i = m + 1),
      extensionProjection π k r m (c m i) =
        -cq m (extensionBlockEquiv k r (m + 1) 0 ⟨i, h⟩).1) :
    Function.Exact (verticalCorrectionDifferential π k r e c (n + 1))
      (verticalCorrectionDifferential π k r e c n) :=
  exact_at_succ_of_extension π k r e hπ _ (fun m => -liftColumns (cq m)) n hsq
    (exact_neg_both _ _ hq)
    (fun m hm => verticalCorrection_comm π k r e c cq m (hc m hm) (hp m hm))
    (fun m hm b => verticalCorrection_fil π k r e c m b (hc m hm))
    (fun p q hm => rowBlockMap_of_verticalColumns π k r e p q (c (p + q)) (hc _ hm))

end Extension
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

private def baseShapeRow (n : ℕ) (b : CubeShape 3 n) : Fin (cubeShapeRank 3 n) :=
  ⟨(cubeShapeOrder 3 n).idxOf b, List.idxOf_lt_length_iff.mpr (mem_cubeShapeOrder 3 n b)⟩

private theorem baseShapeRow_eq (n : ℕ) (b : CubeShape 3 n) :
    baseShapeRow n b = (baseNumbering n).symm (PUnit.unit, b) := by
  apply (cubeShapeFinEquiv 3 n).injective
  change (cubeShapeOrder 3 n)[(cubeShapeOrder 3 n).idxOf b]'_ =
    cubeShapeFinEquiv 3 n ((cubeShapeFinEquiv 3 n).symm b)
  rw [Equiv.apply_symm_apply]
  exact List.getElem_idxOf _

def numberedBaseWordTerms (n : ℕ) (i : Fin (cubeShapeRank 3 (n + 1))) :
    List ((Fin (cubeShapeRank 3 n) × PcWord) × ℤ) :=
  let shape := (cubeShapeOrder 3 (n + 1))[i.val]'i.isLt
  (cubeFaceTerms 3 n shape).map fun (b, a, z) =>
    ((baseShapeRow n b, a.elim [] (fun t => [(t.castLE (by decide), 1)])), z)

private theorem eval_base_axis (a : Fin 3) :
    evalPcWord 1 [(a.castLE (by decide), 1)] = baseAxes a := by
  rw [baseAxes_generator]
  simp [evalPcWord]

theorem numberedBaseDifferential_eq_liftColumns (n : ℕ) :
    numberedBaseDifferential n =
      liftColumns (fun i => decodeWordTerms (evalPcWord 1) (numberedBaseWordTerms n i)) := by
  have hd : numberedBaseDifferential n =
      liftColumns (fun i => (numberBaseRows n).symm
        (cubicalGroupColumn 3 n baseAxes PUnit.unit ((baseNumbering (n + 1) i).2))) := by
    exact reindex_liftColumns
      (baseNumbering (n + 1)) (baseNumbering n)
      (fun t => cubicalGroupColumn 3 n baseAxes t.1 t.2)
  rw [hd]
  apply congrArg liftColumns
  funext i
  unfold cubicalGroupColumn numberedBaseWordTerms decodeWordTerms cubeFaceTerms
  simp only [map_list_sum, List.map_map, List.map_flatMap]
  rw [sum_over_flatMap]
  apply congrArg List.sum
  apply congrArg (fun f => (cubeFaces 3 n ((baseNumbering (n + 1) i).2)).map f)
  funext t
  rcases t with ⟨b, a, z⟩
  simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Option.elim, eval_base_axis, show evalPcWord 1 [] = 1 from rfl,
    Finsupp.domLCongr_symm, baseShapeRow_eq,
    Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    sub_eq_add_neg, MonoidAlgebra.single_neg, Finsupp.single_neg, numberBaseRows, map_add,
    map_neg, Finsupp.domLCongr_single]

theorem numberedBaseAugmentation_eq : numberedBaseAugmentation =
    (ringRowsAugmentation : (Fin (cubeShapeRank 3 0) →₀ MonoidAlgebra ℤ (FreeNilpotent 3 1)) →ₗ[ℤ] ℤ) := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change numberedBaseAugmentation (Finsupp.single i (MonoidAlgebra.single g z)) =
    ringRowsAugmentation (Finsupp.single i (MonoidAlgebra.single g z))
  rw [ringRowsAugmentation_single]
  unfold numberedBaseAugmentation baseAugmentation
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, numberBaseRows, Finsupp.domLCongr_single]
  rcases baseNumbering 0 i with ⟨a, b⟩
  rw [cosetBlockProjection_single]
  change (Finsupp.single (a, baseπ g) z) unitPair = z
  rw [Subsingleton.elim (a, baseπ g) unitPair, Finsupp.single_eq_same]
end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

def numberedRow {m : ℕ} (h : 0 < m) (i : ℕ) : Fin m :=
  ⟨i % m, Nat.mod_lt _ h⟩

theorem numberedRow_val {m : ℕ} (h : 0 < m) (i : Fin m) : numberedRow h i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem decodeColumn_append {G I : Type} [Group G] (row : ℕ → I) (word : ℕ → G)
    (ts us : List SparseTerm) :
    decodeColumn row word (ts ++ us) = decodeColumn row word ts + decodeColumn row word us := by
  rw [decodeColumn, List.map_append, List.sum_append]
  rfl

def sparseVerticalData (k : ℕ) (r : ℕ → ℕ) (axes : Fin k → ℕ) (n i : ℕ) : List SparseTerm :=
  if h : i < ExtensionRank k r (n + 1) then
    (extensionVerticalRows k r n ⟨i, h⟩).map fun (j, ax, z) => (j.val, ax.elim 0 axes, z)
  else []

theorem decode_sparseVerticalData {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (axisCodes : Fin k → ℕ) (word : ℕ → G) (h0 : word 0 = 1)
    (h : 0 < ExtensionRank k r n) (i : Fin (ExtensionRank k r (n + 1))) :
    decodeColumn (numberedRow h) word (sparseVerticalData k r axisCodes n i.val) =
      extensionVerticalColumn k r n (word ∘ axisCodes) i := by
  rw [sparseVerticalData, dif_pos i.isLt]
  unfold decodeColumn extensionVerticalColumn
  rw [List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (extensionVerticalRows k r n i).map f)
  funext t
  rcases t with ⟨j, a, z⟩
  change Finsupp.single (numberedRow h j.val) (MonoidAlgebra.single (word (a.elim 0 axisCodes)) z) =
    Finsupp.single j (MonoidAlgebra.single (a.elim 1 (word ∘ axisCodes)) z)
  rw [numberedRow_val]
  cases a with
  | none => exact congrArg (fun g => Finsupp.single j (MonoidAlgebra.single g z)) h0
  | some _ => rfl

noncomputable def decodeCorrectionData {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ)
    (word : ℕ → G) (data : ℕ → ℕ → List SparseTerm) : CorrectionColumns G k r :=
  fun n i => if h : 0 < ExtensionRank k r n then
    decodeColumn (numberedRow h) word (data n i.val)
  else 0

def checkCorrectionSupport (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (data : ℕ → ℕ → List SparseTerm) (j : ℕ) : Bool :=
  if hi : j < ExtensionRank k r (n + 1) then
    if hr : 0 < ExtensionRank k r n then
      (data n j).all fun t =>
        decide (quotientDegree k r n (numberedRow hr t.1) < quotientDegree k r (n + 1) ⟨j, hi⟩)
    else true
  else true

theorem checkedCorrectionSupport {G : Type} [Group G] (k : ℕ) (r : ℕ → ℕ) (n : ℕ)
    (word : ℕ → G) (data : ℕ → ℕ → List SparseTerm)
    (h : ∀ i : Fin (ExtensionRank k r (n + 1)), checkCorrectionSupport k r n data i.val = true)
    (i : Fin (ExtensionRank k r (n + 1))) :
    decodeCorrectionData k r word data n i ∈ rowFiltration (R := ℤ) (quotientDegree k r n)
      (quotientDegree k r (n + 1) i) := by
  unfold decodeCorrectionData
  split
  · rename_i hr
    apply decodeColumn_mem_rowFiltration
    have hi := h i
    rw [checkCorrectionSupport, dif_pos i.isLt, dif_pos hr] at hi
    intro t ht
    exact of_decide_eq_true (List.all_eq_true.mp hi t ht)
  · exact Submodule.zero_mem _

theorem verticalCorrectionColumns_eq_decode {G Q : Type} [Group G] [Group Q]
    (π : G →* Q) (k : ℕ) (r : ℕ → ℕ) (e : Multiplicative (Fin k → ℤ) ≃* π.ker)
    (axes : Fin k → ℕ) (word : ℕ → G) (h0 : word 0 = 1)
    (ha : ∀ a, word (axes a) = (e (Multiplicative.ofAdd (Pi.single a 1)) : G))
    (data : ℕ → ℕ → List SparseTerm) (n : ℕ) (hr : 0 < ExtensionRank k r n)
    (i : Fin (ExtensionRank k r (n + 1))) :
    verticalCorrectionColumns π k r e (decodeCorrectionData k r word data) n i =
      decodeColumn (numberedRow hr) word (sparseVerticalData k r axes n i.val ++ data n i.val) := by
  rw [verticalCorrectionColumns, decodeCorrectionData, dif_pos hr, decodeColumn_append,
    decode_sparseVerticalData k r n axes word h0 hr i]
  have he : word ∘ axes = fun a => (e (Multiplicative.ofAdd (Pi.single a 1)) : G) := funext ha
  rw [he]
end OMA.Mo288986

namespace OMA.Mo288986

private def normalizedPair (m a b : ℕ) : ℕ × ℕ :=
  let i := a % 512
  let j := b % 512
  if j < i && (j ≤ m || i ≤ m) then (j, i) else (i, j)

private theorem normalizedPair_value {G : Type} [Group G] (word : ℕ → G)
    (hword : ∀ i, word (i % 512) = word i) (m : ℕ)
    (hm : ∀ i ≤ m, ∀ g, word i * g = g * word i) (a b : ℕ) :
    word (normalizedPair m a b).1 * word (normalizedPair m a b).2 = word a * word b := by
  dsimp only [normalizedPair]
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.2 with hj | hi
    · rw [hm _ hj, hword, hword]
    · rw [← hm _ hi, hword, hword]
  · simp only [hword]

private def codeProduct (r : ℕ) (p : ℕ × ℕ) : ℕ :=
  (r * 512 + p.1 % 512) * 512 + p.2 % 512

private def uncodeProduct (p : ℕ) : ℕ × ℕ × ℕ :=
  (p / 262144, p / 512 % 512, p % 512)

private theorem uncodeProduct_codeProduct (r : ℕ) (p : ℕ × ℕ) :
    uncodeProduct (codeProduct r p) = (r, p.1 % 512, p.2 % 512) := by
  apply Prod.ext
  · change (((r * 512 + p.1 % 512) * 512 + p.2 % 512) / 262144) = r
    omega
  · apply Prod.ext
    · change (((r * 512 + p.1 % 512) * 512 + p.2 % 512) / 512) % 512 = p.1 % 512
      omega
    · change ((r * 512 + p.1 % 512) * 512 + p.2 % 512) % 512 = p.2 % 512
      omega

private def encodedRuns {I : Type} (lower : I → List SparseTerm) (row : ℕ → I)
    (upper : List SparseTerm) (m : ℕ) : List (ℕ × List (ℕ × ℤ)) :=
  upper.map fun u =>
    (260, (lower (row u.1)).map fun s =>
      (codeProduct s.1 (normalizedPair m u.2.1 s.2.1), u.2.2 * s.2.2))

private theorem encodedRuns_flatten {I : Type} (lower : I → List SparseTerm) (row : ℕ → I)
    (upper : List SparseTerm) (m : ℕ) :
    (encodedRuns lower row upper m).flatMap Prod.snd =
      (expandSparseColumn lower row upper).map (fun (t, z) =>
        (codeProduct t.1 (normalizedPair m t.2.1 t.2.2), z)) := by
  simp [encodedRuns, expandSparseColumn, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def]

private def encodedRepresentative (reps : ℕ × ℕ → ℕ × ℕ) (p : ℕ) : ℕ :=
  let t := uncodeProduct p
  codeProduct t.1 (reps t.2)

def compactProductRemainder {I : Type} (lower : I → List SparseTerm) (row : ℕ → I)
    (upper : List SparseTerm) (m : ℕ) (reps : ℕ × ℕ → ℕ × ℕ) : List (ℕ × ℤ) :=
  let raw := (encodedRuns lower row upper m).flatMap Prod.snd
  radixConsolidate id (raw.map fun (p, z) => (encodedRepresentative reps p, z))

private noncomputable def compactProductValue {G J : Type} [Group G] (row : ℕ → J)
    (word : ℕ → G) (p : ℕ) : J →₀ MonoidAlgebra ℤ G :=
  let (r, a, b) := uncodeProduct p
  Finsupp.single (row r) (MonoidAlgebra.single (word a * word b) 1)

theorem freeLift_eq_zero_of_compactRemainder {G I J : Type} [Group G]
    (lower : I → List SparseTerm) (row₁ : ℕ → I) (row₂ : ℕ → J) (word : ℕ → G)
    (hword : ∀ i, word (i % 512) = word i)
    (upper : List SparseTerm) (m : ℕ) (hm : ∀ i ≤ m, ∀ g, word i * g = g * word i)
    (reps : ℕ × ℕ → ℕ × ℕ)
    (hprod : ∀ a b, word a * word b = word (reps (a, b)).1 * word (reps (a, b)).2)
    (hcheck : compactProductRemainder lower row₁ upper m reps = []) :
    liftColumns (fun i => decodeColumn row₂ word (lower i)) (decodeColumn row₁ word upper) = 0 := by
  change (Rep.freeLift ℤ G (Rep.free ℤ G J) (fun i => decodeColumn row₂ word (lower i))).hom _ = _
  rw [freeLift_eq_product_sum]
  let value := compactProductValue row₂ word
  have hv (r : ℕ) (a b : ℕ) :
      value (codeProduct r (normalizedPair m a b)) =
        Finsupp.single (row₂ r) (MonoidAlgebra.single (word a * word b) 1) := by
    simp only [value, compactProductValue, uncodeProduct_codeProduct, hword,
      normalizedPair_value word hword m hm]
  have hc (p : ℕ) : value (encodedRepresentative reps p) = value p := by
    simp only [value, compactProductValue, encodedRepresentative, uncodeProduct_codeProduct, hword]
    obtain ⟨r, a, b⟩ := uncodeProduct p
    simp only [hprod a b]
  let raw := (encodedRuns lower row₁ upper m).flatMap Prod.snd
  have hs := sum_radixConsolidate id value (raw.map fun (p, z) => (encodedRepresentative reps p, z))
  change radixConsolidate id (raw.map fun (p, z) => (encodedRepresentative reps p, z)) = [] at hcheck
  rw [hcheck] at hs
  simp only [List.map_nil, List.sum_nil, List.map_map, Function.comp_def, hc] at hs
  unfold raw at hs
  rw [encodedRuns_flatten, List.map_map] at hs
  simpa only [Function.comp_def, hv, productTermValue] using hs.symm
private abbrev keyRadix : ℕ := 536870912

private def packKeys : List ℕ → ℕ
  | [] => 1
  | x :: xs => x + keyRadix * packKeys xs

private def keyDigits : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + keyRadix * keyDigits xs

private theorem packKeys_pos (xs : List ℕ) : 0 < packKeys xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => simp only [packKeys, keyRadix]; omega

private theorem packKeys_cons_gt (x : ℕ) (xs : List ℕ) : 1 < packKeys (x :: xs) := by
  have := packKeys_pos xs
  simp only [packKeys, keyRadix]
  omega

private theorem keyDigits_lt (xs : List ℕ) (hx : ∀ x ∈ xs, x < keyRadix) :
    keyDigits xs < keyRadix ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have h := ih (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    have hx' := hx x List.mem_cons_self
    simp only [keyDigits, List.length_cons, pow_succ]
    simp only [keyRadix] at *
    omega

private theorem packKeys_append (xs ys : List ℕ) :
    packKeys (xs ++ ys) = keyDigits xs + keyRadix ^ xs.length * packKeys ys := by
  induction xs with
  | nil => simp [keyDigits]
  | cons x xs ih =>
    simp only [List.cons_append, packKeys, keyDigits, List.length_cons, pow_succ, ih]
    ring

private theorem packKeys_lt (xs : List ℕ) (hx : ∀ x ∈ xs, x < keyRadix) :
    packKeys xs < keyRadix ^ xs.length * 2 := by
  have hh := packKeys_append xs []
  have hm := keyDigits_lt xs hx
  simpa [packKeys, Nat.mul_two] using (show
    packKeys (xs ++ []) < keyRadix ^ xs.length + keyRadix ^ xs.length by
    rw [hh]
    change keyDigits xs + keyRadix ^ xs.length * 1 < _
    omega)

private theorem packKeys_index_of_high {xs : List ℕ}
    (hx : ∀ x ∈ xs, x < keyRadix) (k : ℕ) (hi : 1 < packKeys xs / keyRadix ^ k) :
    k < xs.length := by
  by_contra! h
  have hk := Nat.pow_le_pow_right (show 0 < keyRadix by decide) h
  have hz := packKeys_lt xs hx
  have hh : packKeys xs < keyRadix ^ k * 2 := by omega
  exact (not_lt_of_ge (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hh))) hi

private theorem packKeys_head (x : ℕ) (xs : List ℕ) (hx : x < keyRadix) :
    (packKeys (x :: xs)) % keyRadix = x := by
  simp only [packKeys, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

private theorem packKeys_tail (x : ℕ) (xs : List ℕ) (hx : x < keyRadix) :
    (packKeys (x :: xs)) / keyRadix = packKeys xs := by
  rw [packKeys, Nat.add_comm, Nat.mul_add_div (by decide : 0 < keyRadix), Nat.div_eq_of_lt hx, add_zero]

private theorem packKeys_pop {xs : List ℕ} (hx : ∀ x ∈ xs, x < keyRadix)
    (k : ℕ) (hk : k < xs.length) :
    let block := keyRadix ^ k
    let high := packKeys xs / block
    high % keyRadix = xs[k] ∧
      high / keyRadix * block + packKeys xs % block = packKeys (xs.eraseIdx k) := by
  let a := xs.take k
  let b := xs.drop (k + 1)
  have ha : a.length = k := by simp [a, Nat.min_eq_left (Nat.le_of_lt hk)]
  have he : a ++ xs[k] :: b = xs := by
    rw [← List.drop_eq_getElem_cons hk]
    exact List.take_append_drop k xs
  have he' : xs.eraseIdx k = a ++ b := List.eraseIdx_eq_take_drop_succ xs k
  have hm := keyDigits_lt a (fun x ht => hx x (List.mem_of_mem_take ht))
  rw [ha] at hm
  have hh := packKeys_append a (xs[k] :: b)
  rw [ha, he] at hh
  have hd : 0 < keyRadix ^ k := pow_pos (by decide) _
  have hhi : packKeys xs / keyRadix ^ k = packKeys (xs[k] :: b) := by
    rw [hh, Nat.add_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hm, add_zero]
  have hlo : packKeys xs % keyRadix ^ k = keyDigits a := by
    rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
  have hkey := hx xs[k] (List.getElem_mem _)
  dsimp only
  rw [hhi, packKeys_head _ _ hkey, packKeys_tail _ _ hkey, hlo, he', packKeys_append, ha, Nat.mul_comm, Nat.add_comm]
  exact ⟨rfl, rfl⟩

private def checkPackedPairs (compare : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, ps, ns, _, _ => ps == 1 && ns == 1
  | fuel + 1, ps, ns, count, ranks =>
    if Nat.ble ps 1 then ns == 1 else
      let shift := 29 * (ranks % count)
      let hi := ns >>> shift
      if Nat.ble 2 hi then
        let mask := (1 <<< 29) - 1
        if compare (ps &&& mask) (hi &&& mask) then
          let rest := ((hi >>> 29) <<< shift) + (ns &&& ((1 <<< shift) - 1))
          checkPackedPairs compare fuel (ps >>> 29) rest (count - 1) (ranks / count)
        else false
      else false

private theorem checkPackedPairs_succ (compare : ℕ → ℕ → Bool) (fuel ps ns count ranks : ℕ) :
    checkPackedPairs compare (fuel + 1) ps ns count ranks =
      if ps ≤ 1 then ns == 1 else
        let block := keyRadix ^ (ranks % count)
        let hi := ns / block
        if 1 < hi then
          if compare (ps % keyRadix) (hi % keyRadix) then
            checkPackedPairs compare fuel (ps / keyRadix)
              ((hi / keyRadix) * block + ns % block) (count - 1) (ranks / count)
          else false
        else false := by
  simp only [checkPackedPairs, Nat.ble_eq, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    one_mul, Nat.and_two_pow_sub_one_eq_mod]
  simp only [pow_mul]
  rfl

private theorem checkPackedPairs_sound {A : Type*} [AddCommGroup A] (value : ℕ → A)
    (compare : ℕ → ℕ → Bool) (hcomp : ∀ a b, compare a b = true → value a = value b)
    (fuel : ℕ) (ps ns : List ℕ) (hp : ∀ x ∈ ps, x < keyRadix)
    (hn : ∀ x ∈ ns, x < keyRadix) (count ranks : ℕ)
    (hcheck : checkPackedPairs compare fuel (packKeys ps) (packKeys ns) count ranks = true) :
    (ps.map value).sum = (ns.map value).sum := by
  induction fuel generalizing ps ns count ranks with
  | zero =>
    cases ps with
    | nil =>
      cases ns with
      | nil => rfl
      | cons q qs =>
        have hh := packKeys_cons_gt q qs
        simp only [checkPackedPairs, packKeys, beq_self_eq_true, Bool.true_and, beq_iff_eq] at hcheck hh
        omega
    | cons p ps =>
      have hh := packKeys_cons_gt p ps
      simp only [checkPackedPairs, Bool.and_eq_true, beq_iff_eq] at hcheck
      omega
  | succ n ih =>
    cases ps with
    | nil =>
      cases ns with
      | nil => rfl
      | cons q qs =>
        have hh := packKeys_cons_gt q qs
        have he : packKeys (q :: qs) ≠ 1 := by omega
        simp [checkPackedPairs_succ, show packKeys ([] : List ℕ) ≤ 1 by decide, he] at hcheck
    | cons p ps =>
      have hhead := hp p List.mem_cons_self
      have htail : ∀ x ∈ ps, x < keyRadix := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      simp only [checkPackedPairs_succ, if_neg (not_le_of_gt (packKeys_cons_gt p ps)),
        packKeys_head _ _ hhead, packKeys_tail _ _ hhead] at hcheck
      let k := ranks % count
      let block := keyRadix ^ k
      let hi := packKeys ns / block
      change (if 1 < hi then
          if compare p (hi % keyRadix) then
            checkPackedPairs compare n (packKeys ps)
              (hi / keyRadix * block + packKeys ns % block) (count - 1) (ranks / count)
          else false
        else false) = true at hcheck
      split at hcheck
      next hhi =>
        have hk := packKeys_index_of_high hn k hhi
        have hc := packKeys_pop hn k hk
        change hi % keyRadix = ns[k] ∧
          hi / keyRadix * block + packKeys ns % block = packKeys (ns.eraseIdx k) at hc
        rw [hc.1, hc.2] at hcheck
        split at hcheck
        next hm =>
          have hm' : value p = value ns[k] := hcomp _ _ hm
          have hz := ih ps (ns.eraseIdx k) htail (fun x hx => hn x (List.mem_of_mem_eraseIdx hx)) _ _ hcheck
          rw [← ((List.getElem_cons_eraseIdx_perm hk).map value).sum_eq]
          simp only [List.map_cons, List.sum_cons, hm', hz]
        next _ => cases hcheck
      next _ => cases hcheck

private def keyOnes : List ℕ → ℕ
  | [] => 0
  | _ :: xs => keyOnes xs * keyRadix + 1

private def packedColumnKeys (rank : ℕ) : List SparseTerm → (ℕ × ℕ) × (ℕ × ℕ)
  | [] => ((0,0),(0,0))
  | (r,b,w) :: ts =>
    let (ps,ns) := packedColumnKeys rank ts
    let k := (r % rank) * 262144 + b % 512
    if w == 1 then ((ps.1 * keyRadix + k, ps.2 * keyRadix + 1), ns)
    else (ps, (ns.1 * keyRadix + k, ns.2 * keyRadix + 1))

private def shiftProductKeys (w : ℕ) (terms : ℕ × ℕ) (acc : ℕ) : ℕ :=
  acc * ((keyRadix - 1) * terms.2 + 1) + terms.1 + w * terms.2

private theorem shiftProductKeys_eq (w : ℕ) (xs ys : List ℕ) :
    shiftProductKeys w (keyDigits xs, keyOnes xs) (packKeys ys) =
      packKeys (xs.map (· + w) ++ ys) := by
  induction xs with
  | nil => simp [shiftProductKeys, keyDigits, keyOnes]
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append, packKeys, ← ih]
    simp only [shiftProductKeys, keyDigits, keyOnes, keyRadix]
    ring

private def sparseColumnUnitSigns (ts : List SparseTerm) : Bool :=
  ts.all fun t => t.2.2 == 1 || t.2.2 == -1

private def sparseColumnSignedKeys (rank : ℕ) : List SparseTerm → List ℕ × List ℕ
  | [] => ([],[])
  | (r,b,w) :: ts =>
    let (ps,ns) := sparseColumnSignedKeys rank ts
    let k := (r % rank) * 262144 + b % 512
    if w == 1 then (k :: ps, ns) else (ps, k :: ns)

private theorem packedColumnKeys_eq (rank : ℕ) (ts : List SparseTerm) :
    packedColumnKeys rank ts =
      let (ps,ns) := sparseColumnSignedKeys rank ts
      ((keyDigits ps,keyOnes ps),(keyDigits ns,keyOnes ns)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨r,b,z⟩ := t
    rw [packedColumnKeys, sparseColumnSignedKeys, ih]
    rcases he : sparseColumnSignedKeys rank ts with ⟨ps,ns⟩
    by_cases hz : (z == 1) = true <;>
      simp only [hz, Bool.false_eq_true, if_true, if_false, keyDigits, keyOnes, Nat.add_comm, Nat.mul_comm]

private theorem sparseColumnSignedKeys_sound {A : Type*} [AddCommGroup A] (rank : ℕ)
    (value : ℕ → A) (ts : List SparseTerm) (hs : sparseColumnUnitSigns ts = true) :
    let (ps,ns) := sparseColumnSignedKeys rank ts
    (ts.map (fun (r,b,w) => w • value ((r % rank) * 262144 + b % 512))).sum =
      (ps.map value).sum - (ns.map value).sum := by
  induction ts with
  | nil => simp [sparseColumnSignedKeys]
  | cons t ts ih =>
    obtain ⟨r,b,z⟩ := t
    have hs' := Bool.and_eq_true_iff.mp hs
    have hz : z = 1 ∨ z = -1 := by simpa only [Bool.or_eq_true, beq_iff_eq] using hs'.1
    have hi := ih hs'.2
    rw [sparseColumnSignedKeys]
    rcases he : sparseColumnSignedKeys rank ts with ⟨ps,ns⟩
    simp only [he] at hi ⊢
    simp only [List.map_cons, List.sum_cons, hi]
    rcases hz with rfl | rfl
    · simp [add_sub_assoc]
    · simp only [show ((-1 : ℤ) == 1) = false by decide, Bool.false_eq_true, if_false,
        List.map_cons, List.sum_cons, neg_one_zsmul]
      abel

private theorem sparseColumnSignedKeys_bound (rank : ℕ) (hr : 0 < rank)
    (hmax : rank ≤ 2048) (ts : List SparseTerm) (a : ℕ) :
    let (ps,ns) := sparseColumnSignedKeys rank ts
    (∀ x ∈ ps, x + a % 512 * 512 < keyRadix) ∧
    (∀ x ∈ ns, x + a % 512 * 512 < keyRadix) := by
  induction ts with
  | nil => simp [sparseColumnSignedKeys]
  | cons t ts ih =>
    obtain ⟨r,b,z⟩ := t
    have hk : r % rank * 262144 + b % 512 + a % 512 * 512 < keyRadix := by
      have h := (Nat.mod_lt r hr).trans_le hmax
      have ha := Nat.mod_lt a (by decide : 0 < 512)
      have hb := Nat.mod_lt b (by decide : 0 < 512)
      simp only [keyRadix]
      omega
    rw [sparseColumnSignedKeys]
    rcases he : sparseColumnSignedKeys rank ts with ⟨ps,ns⟩
    simp only [he] at ih ⊢
    split
    · exact ⟨List.forall_mem_cons.mpr ⟨hk, ih.1⟩, ih.2⟩
    · exact ⟨ih.1, List.forall_mem_cons.mpr ⟨hk, ih.2⟩⟩

private def packColumnProducts {I : Type} (lower : I → List SparseTerm) (row : ℕ → I)
    (rank : ℕ) (upper : List SparseTerm) : ℕ × ℕ :=
  upper.foldr (fun (r,a,z) (ps,ns) =>
    let (loPos,loNeg) := packedColumnKeys rank (lower (row r))
    let w := a % 512 * 512
    bif z == 1 then (shiftProductKeys w loPos ps, shiftProductKeys w loNeg ns)
    else (shiftProductKeys w loNeg ps, shiftProductKeys w loPos ns)) (1,1)

private def packedProductKey (rank row a b : ℕ) : ℕ :=
  row % rank * 262144 + b % 512 + a % 512 * 512

private theorem packColumnProducts_sound {A : Type*} [AddCommGroup A] {I : Type}
    (value : ℕ → A) (lower : I → List SparseTerm) (row : ℕ → I)
    (rank : ℕ) (hr : 0 < rank) (hmax : rank ≤ 2048)
    (hlower : ∀ i, sparseColumnUnitSigns (lower i) = true)
    (upper : List SparseTerm) (hupper : sparseColumnUnitSigns upper = true) :
    ∃ ps ns, packColumnProducts lower row rank upper = (packKeys ps, packKeys ns) ∧
      (∀ k ∈ ps, k < keyRadix) ∧ (∀ k ∈ ns, k < keyRadix) ∧
      ((expandSparseColumn lower row upper).map (fun ((r,a,b),z) =>
        z • value (packedProductKey rank r a b))).sum =
        (ps.map value).sum - (ns.map value).sum := by
  induction upper with
  | nil => exact ⟨[],[],rfl,by simp,by simp,by simp [expandSparseColumn]⟩
  | cons t upper ih =>
    obtain ⟨r,a,z⟩ := t
    have hu := Bool.and_eq_true_iff.mp hupper
    have hz : z = 1 ∨ z = -1 := by simpa only [Bool.or_eq_true, beq_iff_eq] using hu.1
    obtain ⟨ps,ns,hpack,hps,hns,hs⟩ := ih hu.2
    let shift (x : ℕ) := x + a % 512 * 512
    let terms := lower (row r)
    have hpol := packedColumnKeys_eq rank terms
    have hlo := sparseColumnSignedKeys_sound rank (value ∘ shift) terms (hlower _)
    have hb := sparseColumnSignedKeys_bound rank hr hmax terms a
    rcases he : sparseColumnSignedKeys rank terms with ⟨pp,np⟩
    simp only [he] at hpol hlo hb
    have happ {left right : List ℕ} (hleft : ∀ k ∈ left, shift k < keyRadix)
        (hright : ∀ k ∈ right, k < keyRadix) : ∀ k ∈ left.map shift ++ right, k < keyRadix := by
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
        exact hleft _ hj
      · exact hright _ hk
    have hc (z : ℤ) :
        ((expandSparseColumn lower row ((r,a,z) :: upper)).map
          (fun ((r,a,b),z) => z • value (packedProductKey rank r a b))).sum =
          z • (((pp.map (value ∘ shift)).sum) - ((np.map (value ∘ shift)).sum)) +
          ((ps.map value).sum - (ns.map value).sum) := by
      rw [expandSparseColumn, List.flatMap_cons, List.map_append, List.sum_append]
      rw [show ((upper.flatMap fun t => (lower (row t.1)).map fun s =>
          ((s.1,t.2.1,s.2.1), t.2.2*s.2.2)).map _).sum = _ from hs]
      rw [← hlo, List.smul_sum]
      simp only [List.map_map]
      apply congrArg (· + ((ps.map value).sum - (ns.map value).sum))
      congr 1
      apply List.map_congr_left
      intro t _
      obtain ⟨u,b,w⟩ := t
      exact mul_smul z w (value (packedProductKey rank u a b))
    rcases hz with rfl | rfl
    · refine ⟨pp.map shift ++ ps, np.map shift ++ ns, ?_, happ hb.1 hps, happ hb.2 hns, ?_⟩
      · unfold packColumnProducts at hpack ⊢
        rw [List.foldr_cons, hpack]
        change (let (loPos,loNeg) := packedColumnKeys rank terms
          (shiftProductKeys (a % 512 * 512) loPos (packKeys ps),
            shiftProductKeys (a % 512 * 512) loNeg (packKeys ns))) = _
        rw [hpol]
        exact Prod.ext (shiftProductKeys_eq _ pp ps) (shiftProductKeys_eq _ np ns)
      · rw [hc]
        simp only [one_zsmul, List.map_append, List.sum_append, List.map_map]
        abel
    · refine ⟨np.map shift ++ ps, pp.map shift ++ ns, ?_, happ hb.2 hps, happ hb.1 hns, ?_⟩
      · unfold packColumnProducts at hpack ⊢
        rw [List.foldr_cons, hpack]
        change (let (loPos,loNeg) := packedColumnKeys rank terms
          (shiftProductKeys (a % 512 * 512) loNeg (packKeys ps),
            shiftProductKeys (a % 512 * 512) loPos (packKeys ns))) = _
        rw [hpol]
        exact Prod.ext (shiftProductKeys_eq _ np ps) (shiftProductKeys_eq _ pp ns)
      · rw [hc]
        simp only [neg_one_zsmul, List.map_append, List.sum_append, List.map_map]
        abel

-- Each index stores the 16-bit operand mask and the first slot per block.
private def indexedPairSlot (index b : ℕ) : Option ℕ :=
  let block := (index >>> (24 * (b / 16))) &&& 16777215
  let digit := 1 <<< (b &&& 15)
  if block &&& digit == 0 then none else
    let bits := block &&& (digit - 1)
    let pairs := bits - ((bits >>> 1) &&& 21845)
    let nibbles := (pairs &&& 13107) + ((pairs >>> 2) &&& 13107)
    let bytes := (nibbles + (nibbles >>> 4)) &&& 3855
    some ((block >>> 16) + (((bytes * 257) >>> 8) &&& 31))

private def indexedPairRep (rows : List (List ℕ)) (pair : ℕ × ℕ) : ℕ × ℕ :=
  let data := tableBlock 0 rows pair.1
  let count := pairCount data
  let index := data >>> (9 + 27 * count)
  if index == 0 then packedPairRep rows pair else
    match indexedPairSlot index pair.2 with
    | none => pair
    | Option.some i =>
      if Nat.ble (i + 1) count then
        let (key, value) := pairEntry data i
        if key == pair.2 then value else pair
      else pair

private theorem indexedPairRep_sound {G : Type} [Group G] (word : ℕ → G)
    (rows : List (List ℕ)) (test : ℕ → ℕ → ℕ → ℕ → Bool)
    (ht : ∀ i j a b, test i j a b = true → word i * word j = word a * word b)
    (h : ∀ i < 16 * rows.length, checkPairRepRow test rows i = true) (a b : ℕ) :
    word a * word b = word (indexedPairRep rows (a,b)).1 * word (indexedPairRep rows (a,b)).2 := by
  let data := tableBlock 0 rows a
  let count := pairCount data
  let index := data >>> (9 + 27 * count)
  let value (ab : ℕ × ℕ) := word ab.1 * word ab.2
  change value (a,b) = value (if index == 0 then packedPairRep rows (a,b) else _)
  split
  · exact packedPairRep_sound word rows test ht h a b
  cases hs : indexedPairSlot index b with
  | none => rfl
  | some i =>
    let entry := pairEntry data i
    change value (a,b) = value (if Nat.ble (i+1) count then
      (if entry.1 == b then entry.2 else (a,b)) else (a,b))
    split
    · rename_i hi
      split
      · rename_i hb
        have hil : i < count := Nat.le_of_ble_eq_true hi
        have ha : a < 16 * rows.length := by
          by_contra hle
          have hz : data = 0 := tableBlock_default 0 rows a (by omega)
          have hc : count = 0 := by simp [count, hz, pairCount]
          omega
        have hc := List.all_eq_true.mp (h a ha) i (List.mem_range.mpr hil)
        change test a entry.1 entry.2.1 entry.2.2 = true at hc
        rw [beq_iff_eq.mp hb] at hc
        exact ht a b _ _ hc
      · rfl
    · rfl

private def normalizedRepresentative (m : ℕ) (reps : ℕ × ℕ → ℕ × ℕ) (a b : ℕ) : ℕ × ℕ :=
  if Nat.ble b a && (Nat.ble a m || Nat.ble b m) then reps (b,a) else reps (a,b)

private def compareProductKeys (m : ℕ) (reps : ℕ × ℕ → ℕ × ℕ) (p q : ℕ) : Bool :=
  if p == q then true else
    let d := p ^^^ q
    if Nat.ble 262144 d then false else
      let a := (p >>> 9) &&& 511
      let b := p &&& 511
      if d == (a ^^^ b) * 513 && (Nat.ble a m || Nat.ble b m) then true
      else normalizedRepresentative m reps a b ==
        normalizedRepresentative m reps ((q >>> 9) &&& 511) (q &&& 511)

private theorem compareProductKeys_sound {G J : Type} [Group G] (row : ℕ → J)
    (word : ℕ → G) (m : ℕ) (hm : ∀ i ≤ m, ∀ g, word i * g = g * word i)
    (reps : ℕ × ℕ → ℕ × ℕ)
    (hprod : ∀ a b, word a * word b = word (reps (a,b)).1 * word (reps (a,b)).2)
    (p q : ℕ) (h : compareProductKeys m reps p q = true) :
    compactProductValue row word p = compactProductValue row word q := by
  by_cases he : p = q
  · rw [he]
  let d := p ^^^ q
  let a := p / 512 % 512
  let b := p % 512
  let x := q / 512 % 512
  let y := q % 512
  have hlow (v : ℕ) : v &&& 511 = v % 512 := Nat.and_two_pow_sub_one_eq_mod v 9
  have hhigh (v : ℕ) : v >>> 9 = v / 512 := Nat.shiftRight_eq_div_pow v 9
  simp only [compareProductKeys, beq_eq_false_iff_ne.mpr he, hlow, hhigh] at h
  change (if Nat.ble 262144 d then false else
    if d == (a ^^^ b) * 513 && (Nat.ble a m || Nat.ble b m) then true else
      normalizedRepresentative m reps a b == normalizedRepresentative m reps x y) = true at h
  split at h
  · cases h
  rename_i hd
  have hdlt : d < 262144 := by
    by_contra hn
    exact hd (Nat.ble_eq_true_of_le (by omega))
  have hr : p / 262144 = q / 262144 := by
    have hh := Nat.xor_div_two_pow (a := p) (b := q) (n := 18)
    change d / 262144 = p / 262144 ^^^ q / 262144 at hh
    rw [Nat.div_eq_of_lt hdlt] at hh
    exact not_ne_iff.mp (fun hn => Nat.xor_ne_zero_iff.mpr hn hh.symm)
  change Finsupp.single (row (p / 262144)) (MonoidAlgebra.single (word a * word b) (1 : ℤ)) =
    Finsupp.single (row (q / 262144)) (MonoidAlgebra.single (word x * word y) (1 : ℤ))
  rw [hr]
  apply congrArg (fun g => Finsupp.single (row (q / 262144)) (MonoidAlgebra.single g (1 : ℤ)))
  split at h
  next hswap =>
    have hs := Bool.and_eq_true_iff.mp hswap
    have hdiff : d = (a ^^^ b) * 513 := beq_iff_eq.mp hs.1
    have hab : a ^^^ b < 512 := Nat.xor_lt_two_pow (n := 9) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    have hl : d % 512 = b ^^^ y := Nat.xor_mod_two_pow (n := 9)
    have hh : d / 512 % 512 = a ^^^ x := by
      have he := congrArg (· % 512) (Nat.xor_div_two_pow (a := p) (b := q) (n := 9))
      change d / 512 % 512 = (p / 512 ^^^ q / 512) % 512 at he
      rw [he]
      exact Nat.xor_mod_two_pow (n := 9)
    have hl' : d % 512 = a ^^^ b := by omega
    have hh' : d / 512 % 512 = a ^^^ b := by omega
    have hy : y = a := by
      have he := congrArg (b ^^^ ·) (hl.symm.trans hl')
      simpa only [Nat.xor_xor_cancel_left, Nat.xor_comm a b] using he
    have hx : x = b := by
      have he := congrArg (a ^^^ ·) (hh.symm.trans hh')
      simpa only [Nat.xor_xor_cancel_left] using he
    rw [hx, hy]
    rcases Bool.or_eq_true_iff.mp hs.2 with h₁ | h₂
    · exact hm _ (Nat.le_of_ble_eq_true h₁) _
    · exact (hm _ (Nat.le_of_ble_eq_true h₂) _).symm
  next _ =>
    have he := beq_iff_eq.mp h
    have hv (u v : ℕ) : word (normalizedRepresentative m reps u v).1 *
        word (normalizedRepresentative m reps u v).2 = word u * word v := by
      unfold normalizedRepresentative
      split
      · rename_i hs
        rw [← hprod]
        rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2 with h₁ | h₂
        · exact (hm _ (Nat.le_of_ble_eq_true h₁) _).symm
        · exact hm _ (Nat.le_of_ble_eq_true h₂) _
      · rw [← hprod]
    rw [← hv a b, he, hv]

private def checkSparsePairs {I : Type} (lower : I → List SparseTerm) (row : ℕ → I)
    (rank : ℕ) (upper : List SparseTerm) (m : ℕ) (reps : ℕ × ℕ → ℕ × ℕ) (data : ℕ) : Bool :=
  let (ps, ns) := packColumnProducts lower row rank upper
  checkPackedPairs (compareProductKeys m reps) 1500 ps ns (data % 2048) (data / 2048)

private theorem freeLift_eq_zero_of_sparsePairs {G I J : Type} [Group G]
    (lower : I → List SparseTerm) (row₁ : ℕ → I) (row₂ : ℕ → J) (word : ℕ → G)
    (hword : ∀ i, word (i % 512) = word i)
    (rank : ℕ) (hr : 0 < rank) (hmax : rank ≤ 2048)
    (hrow : ∀ i, row₂ (i % rank) = row₂ i)
    (upper : List SparseTerm)
    (hlow : ∀ i, sparseColumnUnitSigns (lower i) = true) (hup : sparseColumnUnitSigns upper = true)
    (m : ℕ) (hm : ∀ i ≤ m, ∀ g, word i * g = g * word i)
    (reps : ℕ × ℕ → ℕ × ℕ)
    (hprod : ∀ a b, word a * word b = word (reps (a, b)).1 * word (reps (a, b)).2)
    (data : ℕ) (hcheck : checkSparsePairs lower row₁ rank upper m reps data = true) :
    liftColumns (fun i => decodeColumn row₂ word (lower i)) (decodeColumn row₁ word upper) = 0 := by
  change (Rep.freeLift ℤ G (Rep.free ℤ G J) (fun i => decodeColumn row₂ word (lower i))).hom _ = _
  rw [freeLift_eq_product_sum]
  let value := compactProductValue row₂ word
  have hv (r : ℕ) (a b : ℕ) :
      value (packedProductKey rank r a b) = productTermValue row₂ word (r,a,b) := by
    have he : packedProductKey rank r a b = codeProduct (r % rank) (a,b) := by
      simp only [packedProductKey, codeProduct]
      omega
    simp only [he, value, compactProductValue, uncodeProduct_codeProduct, hword, hrow, productTermValue]
  have hcomp := compareProductKeys_sound row₂ word m hm reps hprod
  obtain ⟨pos, neg, he, hp, hn, hs⟩ :=
    packColumnProducts_sound value lower row₁ rank hr hmax hlow upper hup
  unfold checkSparsePairs at hcheck
  rw [he] at hcheck
  have hz := checkPackedPairs_sound value _ hcomp 1500 pos neg hp hn _ _ hcheck
  rw [hz, sub_self] at hs
  simpa only [hv] using hs

end OMA.Mo288986

namespace OMA.Mo288986

open Finsupp
open OMA.S_mo_288986

def checkSparseSquare (rank : ℕ → ℕ) (complete : ℕ → ℕ → List SparseTerm) (m : ℕ)
    (reps : ℕ × ℕ → ℕ × ℕ) (n j : ℕ) : Bool :=
  (compactProductRemainder (complete n) (fun i => i % rank (n + 1))
    (complete (n + 1) j) m reps).isEmpty

theorem checkedSparseSquare {G : Type} [Group G] (rank : ℕ → ℕ)
    (complete : ℕ → ℕ → List SparseTerm) (word : ℕ → G)
    (hword : ∀ i, word (i % 512) = word i) (m : ℕ)
    (hm : ∀ i ≤ m, ∀ g, word i * g = g * word i)
    (reps : ℕ × ℕ → ℕ × ℕ)
    (hprod : ∀ a b, word a * word b = word (reps (a, b)).1 * word (reps (a, b)).2)
    (n : ℕ) (hr : 0 < rank n) (hr' : 0 < rank (n + 1))
    (lo : Fin (rank (n + 1)) → Fin (rank n) →₀ MonoidAlgebra ℤ G)
    (hi : Fin (rank (n + 2)) → Fin (rank (n + 1)) →₀ MonoidAlgebra ℤ G)
    (hlo : ∀ i, lo i = decodeColumn (numberedRow hr) word (complete n i.val))
    (hhi : ∀ i, hi i = decodeColumn (numberedRow hr') word (complete (n + 1) i.val))
    (hcheck : ∀ j < rank (n + 2), checkSparseSquare rank complete m reps n j = true) :
    (liftColumns lo).comp (liftColumns hi) = 0 := by
  apply liftColumns_comp_eq_zero
  intro i
  rw [hhi i, show lo = _ from funext hlo]
  apply freeLift_eq_zero_of_compactRemainder _ _ _ _ hword _ m hm reps hprod
  exact List.isEmpty_iff.mp (hcheck i.val i.isLt)
end OMA.Mo288986

namespace OMA.Mo288986

open OMA.S_mo_288986 Finsupp

private def takePacked (width : ℕ) (mask : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, packed => (0, packed)
  | fuel + 1, packed =>
    let digit := packed &&& mask
    let rest := packed >>> (width + 1)
    if packed &&& (mask + 1) = 0 then (digit, rest)
    else
      let (value, next) := takePacked width mask fuel rest
      (digit + (value <<< width), next)

private def unpackColumnAux : ℕ → ℕ → ℕ → List SparseTerm
  | 0, _, _ => []
  | count + 1, row, packed =>
    if packed ≤ 1 then [] else
      let (delta, rest) := takePacked 3 7 4 packed
      let (word, next) := takePacked 4 15 3 rest
      let nextRow := row + delta
      (nextRow, word / 2, if word % 2 = 0 then 1 else -1) ::
        unpackColumnAux count nextRow next

private def unpackColumn (data : ℕ) : List SparseTerm :=
  unpackColumnAux 250 0 data

private abbrev rank31 (n : ℕ) : ℕ := cubeShapeRank 3 n
private abbrev rank32 (n : ℕ) : ℕ := ExtensionRank 3 rank31 n
private abbrev rank33 (n : ℕ) : ℕ := ExtensionRank 8 rank32 n

private def packedColumnAt (blocks : List (List ℕ)) (j : ℕ) : ℕ :=
  (((blocks[j / 16]?).getD [])[j % 16]?).getD 0

private def sparseColumnAt (blocks : List (List ℕ)) (j : ℕ) : List SparseTerm :=
  unpackColumn (packedColumnAt blocks j)

private def readPcWord : ℕ → ℕ → PcWord
  | 0, _ => []
  | fuel + 1, bits =>
    if bits ≤ 1 then [] else
      let i := Fin.ofNat 14 (bits &&& 15)
      let mag : ℤ := Int.ofNat (((bits >>> 5) &&& 1) + 1)
      let z := bif (bits &&& 16) == 0 then mag else -mag
      (i, z) :: readPcWord fuel (bits >>> 6)

set_option maxHeartbeats 0 in
private def wordsN32 : Array PcWord :=
  (([
  1,69,68,67,66,65,4225,64,4224,4160,270400,17834048,
  ] : List ℕ).map (readPcWord 15)).toArray
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms1Blocks : List (List ℕ) := [
[
385024,352256,335872,1,1,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms2Blocks : List (List ℕ) := [
[
0x4322780054010,0x4302780090010,0x2c3580050011,376851,376852,376853,344083,344084,344085,327699,327700,327701,1,1,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms3Blocks : List (List ℕ) := [
[
0x21a886e21a9864418930de001500452000,98789318659,0x43257004d6004,0x43257004d6005,0x4313700592003,98790088708,0x4303700592005,0x2d45004d2006,0x2d45004d2007,0x15004d20018,6160412,6160413,6160414,5636124,5636125,5636126,],
[
5373980,5373981,5373982,1,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms4Blocks : List (List ℕ) := [
[
0x868c181351c0135800d0011,0x86e6192351c0135800d0012,0x10d083220c59c0135800d0013,0x17800d4011a,0x17800d4011b,0x43247800d4011c,0x1780190011a,0x4312780190011b,0x1780190011c,0x2c35800d0011d,0x15800d0011e,0x15800d0011f,6029611,5505323,5243179,]
]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def n32Terms5Blocks : List (List ℕ) := [
[
0xb0de0035004d2003,0x10c0de0035004d2004,0x10c8de0035004d2005,0x1700456001c,0x1700492001c,0x1500452001d,]
]

private def packedWords33 : List (List ℕ) := [
[1,77,76,75,74,73,72,71,70,69,68,67,66,4418,4354,282882],
[4290,23892162,282818,0x5b2450c2,278722,0x5b2440c2,18104514,97862828226,65,4417,4353,282881,4289,282817,278721,18104513],
[4225,282753,19943553,278657,19153025,18104449,0x4c144081,0x4a144081,0x49144081,81756700801,274561,0x5b243081,18624641,97863348353,18100353,0x4c143081],
[97862824065,0x4c6c9143081,0x47143081,81723142273,0x5b247143081,0x131b247143081,17838209,97862561921,0x49103081,0x5b289103081,0x5b247103081,78501654657,0x5ba47103081,0x45103081,81689325697,0x5b245103081],
[0x131b245103081,78468100225,0x4c245103081,0x16ca245103081,0x4c6ca245103081,0x16c91c5103081,0x4c6c91c5103081,0x491c5103081,0x13091c5103081,0x16e91c5103081,0x4c6e91c5103081,64,4416,4352,282880,4288],
[282816,278720,18104512,4224,282752,19681408,278656,18890880,18104448,0x4b144080,0x4a144080,0x48144080,80666181760,274560,0x5b243080,18362496],
[97863086208,18100352,0x4b143080,97862824064,0x49143080,0x46143080,80632623232,78485139584,17838208,97862561920,0x49103080,0x5b289103080,0x48103080,0x46103080,0x5b246103080,77411135616],
[0x16c9206103080,0x45103080,80615583872,79541842048,0x5b245103080,78468100224,0x4b245103080,0x16ca245103080,0x4a245103080,77394358400,0x4b205103080,75246874752,0x4b185103080,0x49185103080,0x48185103080,0x12c8185103080],
[0x1248185103080,4160,282688,19681344,278592,18890816,18104384,0x4b144040,0x49144040,0x48144040,80666181696,274496,18362432,18100288,0x4b143040,0x47143040],
[0x46143040,80632623168,17838144,0x48103040,0x47103040,0x46103040,77411135552,0x45103040,80615583808,78468100160,77394358336,0x4b205103040,76320616512,0x4b1c5103040,0x491c5103040,75246874688],
[0x4b185103040,0x48185103040,0x12c8185103040,270400,18096192,0x4c142040,0x4b142040,81790246976,26484800,17834048,0x49102040,0x48102040,78518427712,0x45102040,81689321536,80615579712],
[0x4c2c5102040,79541837888,0x4b285102040,78468096064,0x4c245102040,0x4b245102040,0x130b245102040,0x4a245102040,0x130a245102040,77394354240,0x4b205102040,0x130b205102040,0x4a205102040,0x12ca205102040,0x49205102040,0x12c9205102040],
[0x4c2c9205102040,0x65102040,81152450624,0x4c2e5102040,79004966976,0x49225102040,26222656,0x48902040,78526816320,0x45902040,80623968320,0x4c2c5902040,77402742848,0x4b205902040,0x130b205902040,0x49205902040],
[0x12c9205902040,0x4c2c9205902040,0x65902040,81160839232,0x4c2e5902040,79013355584,0x49225902040,0x12c9225902040,0x4c2c9225902040,17571904,97862295616,0x470c2040,0x5b2470c2040,0x460c2040,0x5b2460c2040,76337127488],
[0x16c91c60c2040,0x450c2040,81689059392,80615317568,0x4c2c50c2040,0x5b2450c2040,78467833920,0x4c2450c2040,76320350272,0x4c1c50c2040,0x4b1c50c2040,0x130b1c50c2040,0x16c91c50c2040,0x4c6c91c50c2040,0x491c50c2040,0x13091c50c2040],
[75246608448,0x4b1850c2040,0x130b1850c2040,0x16c91850c2040,0x491850c2040,0x13091850c2040,0x471850c2040,0x12c71850c2040,0x4c2c71850c2040,0x12471850c2040,0x4c2471850c2040,0x650c2040,81152188480,0x4c2e50c2040,76857221184,0x471a50c2040],
[0x440c2040,0x5b2440c2040,78451056704,0x16ca2440c2040,77377314880,0x16c92040c2040,0x492040c2040,0x5b2892040c2040,76303573056,0x16c91c40c2040,0x491c40c2040,0x5b2891c40c2040,0x16e91c40c2040,0x691c40c2040,0x5b2a91c40c2040,0x12481c40c2040],
[75229831232,0x16c91840c2040,0x491840c2040,0x5b2891840c2040,0x481840c2040,0x12481840c2040,0x16ca2481840c2040,0x471840c2040,0x5b2471840c2040,0x5ba471840c2040,0x16c92071840c2040,0x492071840c2040,0x16e92071840c2040,74156089408,0x4b1440c2040,0x130b1440c2040],
[0x4a1440c2040,0x12ca1440c2040,0x491440c2040,0x13091440c2040,0x12891440c2040,0x481440c2040,0x12481440c2040,0x4c2481440c2040,0x4a2481440c2040,0x130a2481440c2040,0x471440c2040,0x461440c2040,0x12c61440c2040,0x4c2c61440c2040,0x11c61440c2040,0x4b1c61440c2040],
[0x130b1c61440c2040,0x16c91c61440c2040,0x491c61440c2040,0x13091c61440c2040,0x19440c2040,0x4b9440c2040,0x130b9440c2040,0x479440c2040,0x469440c2040,0x12c69440c2040,0x4c2c69440c2040,0x491c69440c2040,0x13091c69440c2040,0x640c2040,0x5b2640c2040,77914185792],
[0x16c92240c2040,0x492240c2040,0x16e92240c2040,75766702144,0x481a40c2040,0x12481a40c2040,0x471a40c2040,0x5b2471a40c2040,0x16c92071a40c2040,0x492071a40c2040,0x16e92071a40c2040,74692960320,0x4b1640c2040,0x130b1640c2040,0x491640c2040,0x13091640c2040],
[0x12481640c2040,0x4c2481640c2040,0x4b2481640c2040,0x130b2481640c2040,0x1a481640c2040,0x4ca481640c2040,0x461640c2040,0x492061640c2040,0x16c91c61640c2040,0x5ba481c61640c2040,25960512,97870684224,0x468c2040,0x5b2468c2040,78492999744,0x7ba468c2040],
[0x5ba468c2040,0x16c91c68c2040,0x458c2040,80623706176,0x4c2c58c2040,0x5b2458c2040,78476222528,0x4c2458c2040,75254997056,0x4b1858c2040,0x130b1858c2040,0x16c91858c2040,0x491858c2040,0x13091858c2040,0x12c91858c2040,0x4c2c91858c2040],
[0x16e91858c2040,0x4c6e91858c2040,0x691858c2040,0x13291858c2040,0x12471858c2040,0x4c2471858c2040,0x448c2040,0x5b2448c2040,78459445312,0x16ca2448c2040,0x5ba448c2040,0x16c92048c2040,0x5b2892048c2040,75238219840,0x16c91848c2040,0x491848c2040],
[0x5b2891848c2040,0x1ee91848c2040,0x16e91848c2040,0x5b2481848c2040,0x12481848c2040,0x7ba481848c2040,0x5ba481848c2040,0x1ecaa481848c2040,0x16caa481848c2040,0x5b2471848c2040,74164478016,0x4b1448c2040,0x130b1448c2040,0x491448c2040,0x13091448c2040,0x461448c2040],
[0x12c61448c2040,0x4c2c61448c2040,0x12461448c2040,0x4c2461448c2040,0x648c2040,0x5b2648c2040,0x16c92248c2040,0x492248c2040,0x16e92248c2040,75775090752,0x16c91a48c2040,0x5b2481a48c2040,0x12481a48c2040,0x5ba481a48c2040],
]
private def wordAt33 (i : ℕ) : PcWord := readPcWord 15 (tableBlock 1 packedWords33 i)

private def wordsN33 : Array PcWord := Array.ofFn (n := 416) fun i => wordAt33 i

private theorem pcWordAt33 (i : ℕ) : pcWordAt wordsN33 i = wordAt33 i := by
  by_cases hi : i < 416
  · simp [pcWordAt, wordsN33, hi]
  · have hb : 16 * packedWords33.length ≤ i := by
      change 416 ≤ i
      omega
    simp [pcWordAt, wordsN33, hi, wordAt33, tableBlock_default _ _ _ hb, readPcWord]

-- Store repeated correction columns once, with row numbers relative to their first row.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def relativeCorrections33 : List (List (List ℕ)) := [
[[0xa6c010,0x8e0010,0x870010,0x86e000,0x86a000,0x866000,1]],
[[0x2184c9360088e2000,0x155c936009072000,0x1244c70008872000,0x14f8d3700186e000,0x14e913700206a000,0x14e1937002866000,0x11e107100106e000,0x11d147100186a000,0x11c9c71002066000,0x453214183900086e000,0x10f183900106a000,0x10e86039001866000,0x437000868010,0x437001064010,0x435000864010,0xa6e000],[0x8e2000,0x872000,0x86c010,0x868010,0x864010,1]],
[[0x114244284583ba10773180d74781a5843590869630c264ab112269b004471000870010,0x431b97863910c6e509f38f2349b800c7000986e000,0x218652830d88619284e9c7560c26a9b800c7000a06a000,0x218556c30b88615284e1c73180c26a9b800c7000a866000,0xaf84bd8eb204bf9af6509f0d8a4428b2ac69b80183800906e000,0xaba74af92ba509d0f07a329b80183800986a000,0x2aca5ab64ac942703c1d8c2ae69b80183800a066000,0x96c45a8d97445c916a703c20a44288e920838800c3800a06e000,0x24b9713224b9c0e8e1e8e920838800c3800a86a000,0x926784a8926703938765638800c3800b066000,0xaa4529fb2747a9b0046037000868010,0xaa0389f8da707e9b0046037001064010,0xa785a9daa709c9b0046435000864010,0x8f85e3cb0e87c38005437000868010,0x8f4543c8d8e49038005437001064010,0x8ec723aa8e49e38005835000864010],[0x8b482c1e8a4428b8787e1c004837000868010,0x8aea2a1c0a44288e074921c004837001064010,0x87c781ea874b01c004c35000864010,0x21b800434008866000,0x21848a137000c0e0010,0x1558a1370014070010,0x1240e071000c070010,0x536009c06c010,0x14f8bd36009c06c010,0x14eca53600a4068010,0x14ecb93600a4068010,0x53600a4068010,0x14e8e93600a4068010,0x14e4713600ac064010,0x14e4a53600ac064010,0x14e4b53600ac064010],[0x14e4e13600ac064010,0x14e4e93600ac064010,0x53600ac064010,0x14e0ed3600ac064010,0x11e4e070009406c010,0x470009406c010,0x11e0f470009406c010,0x11d4a870009c068010,0x11d4bc70009c068010,0x11d4ec70009c068010,0x470009c068010,0x11d0f870009c068010,0x11cc747000a4064010,0x11cca87000a4064010,0x11ccb87000a4064010,0x11cce47000a4064010],[0x11ccec7000a4064010,0x11ccf07000a4064010,0x47000a4064010,0x11c8f07000a4064010,0x4522144e838008c06c010,0x4522144fc38008c06c010,0x45221452c38008c06c010,0x11496038008c06c010,0x45241413838008c06c010,0x11413838008c06c010,0x45351413838008c06c010,0x10f4ac380094068010,0x10f4e0380094068010,0x10f4f0380094068010,0x10f4fc380094068010,0x4380094068010],[0x10f124380094068010,0x10ec7838009c064010,0x10ecac38009c064010,0x10ecbc38009c064010,0x10ece838009c064010,0x10ecf038009c064010,0x10ecf438009c064010,0x438009c064010,0x436008c06a000,0x4360094066000,0x434008c066000,0xa6c010,0x8e0010,0x870010,0x86e000,0x86a000],[0x866000,1]],
[[0x117fa02de8e03ba90a7b00ee4562ff085fda0bde00ef242f7403bb1077219172602de8645c800b7e216fa02de505bb10b7520f24322b48643be10ab600ef681dd0853d007733e0c6e70be92f4585b116a361e4483bf1077a10ee4629c4050910a5e014224294045081879100ee841df803b99077a10ee45e18e4431b8db224bf1af4365d117245a9ca7ce3ca0a642820697655c89044dc00638004c3900086e000,0x8b11614268284403592d0b143162022c48c57e086b4115f601ac8ac50d18a1e4142442844035d17873f00d6e81acc43991e06193b570e0972d142421ae04508806b610d64c1cc0438f0871c60d7021aec035b086b22f0c3621864795e25707899125ce53a71d5c3c50d646184d09044dc00638004c3900106a000,0x879d00d3081e5843c9087136b152e01a68454a80698414fc229f0453d16079d10f3e21e7403582079810f2c21e48b034e8869950e2e21c5443899706153b560ec933c0d3c21a7043ba8069820ee481b40435f086ba20d7681a78434e086982f0c2e21854795a25607895124ce53871cdc3a180d2e4184c95664dc00638004c39001866000,0x10caa3e1965432b08654780c6e3e1861432e8865b50cae21955e1522d1f4fc31c88637584fd93a291e18754a4d8026388006037000868010,0x10c763e18fc7831e0863a3f0c6e7e1850783298865150c7a218ede1502d1ece831c88637584fc6d381c1e06c734c4d8026388006037001064010,0x218758318a861e10c38d81864a030a24863510c666187c430ebc2785e3ba4861b10c3281858430a25a76a9c150e8a39a7861344d8026388006435000864010,0x16f11b02d6c91b836d85b516c561d146fcdbd26e8657c16e457b16c47d5c595492c5b4165395f2574a93f64e934532141c3d484d802c1c801437000868010,0x5933f66419756509924c5f097b467959d266c7595264d9586a54128565154e19025fcd7b1956c9591d4fc6d384814c8501c0ed215624d802c1c801437001064010,0x15c4657525c89706e574a15825e497755cc971784f17c3f3c57c95d384ed538590f143b594d802c1c801835000864010,0x4f428378cf2493e4cf513dc64f11374e8b622d4a8964e1f0785b4165a4bb22e08b452644973a1e58741e14c85070f5b49131c00261c801437000868010,0x13410bd283444d313450be12f0f8da13610d7135460bf12f44b622d534925c1e874565155e895124cb4791b1c864532140703b7a1c00261c801437001064010,0x126cc9f327049a6b2cc4b1227449b225cac927f1d8e03f6d2544933b1d54722a0f143b1891c00261c801835000864010,0x5544b54ce550294f476d3e64ed5381ce4dc00e1b800434008866000,0x47e681f4e47a2b1dc77c7861d54721cf1c40081b800434008866000,0x45e5171b85b4164b0575150e43f1df14c85070f543a1d80e40021b800434008866000,0x1142642840e83ba907723c0d7637c1a5c603598c0697380c2450ab94120709b8006070008c072000],[0x1142642840e83ba907723c0d763961a5c603598c0697380c2450ab94120709b8006070008c072000,0x1142642840e83ba907723c0d7639e1a5c603598c0697380c2450ab94120709b8006070008c072000,0x8a133c0eea5301a5c603598c0697380c2450ab94120709b8006070008c072000,0x1142682844e03baa07733c0d743b41a5c603598c0697380c2450ab94120709b8006070008c072000,0x45089e07733c0d743b41a5c603598c0697380c2450ab94120709b8006070008c072000,0x11424a2844bc3ba287733c0d743b41a5c603598c0697380c2450ab94120709b8006070008c072000,0x431c0d60f03309b004e071001c06c010,0x431bbc27c3969b004e071001c06c010,0x431b0ce863960c6ef09f170f233a9b004e071001c06c010,0x218606e030d08618784ecec743a0c24b09b004e0710024068010,0x2186072430d08618784ecec743f0c24b09b004e0710024068010,0x218686b0744b0c24b09b004e0710024068010,0x21865e13a7e0c24b09b004e0710024068010,0x2186073830da0619784e8e0754e0c24b09b004e0710024068010,0x2185072430b08614784e4ec722d0c24b09b004e071002c064010,0x2185076830b08614784e4ec723a0c24b09b004e071002c064010],[0x2185077c30b08614784e4ec723e0c24b09b004e071002c064010,0x218507a430b08614784e4ec72490c24b09b004e071002c064010,0x218507a430b08614784e4ec724b0c24b09b004e071002c064010,0x218586b0724c0c24b09b004e071002c064010,0x21855e1387f0c24b09b004e071002c064010,0x218507a030b88615784e0ec734c0c24b09b004e071002c064010,0xb224bf0ef0a64281d2ae709b005a039001406c010,0xaf84bdafb224bf0c2f6f09f2f0a64281faae709b005a039001406c010,0xaf84bdafb224bf0e2f6f09f2d0a642825aae709b005a039001406c010,0x2be34b2252bdbc27c9e29ac2ae709b005a039001406c010,0xaf88bd2eb228bf8faf6f09f268a6828a72ae709b005a039001406c010,0x2bd34afe3ebdbc27cb228a72ae709b005a039001406c010,0xafaabd2e320abf8faf6f09f260a4a28a72ae709b005a039001406c010,0xab8f8af12b8f09db7078b69b005a039001c068010,0xab831aaf12b8f09db7078d09b005a039001c068010,0x2af0f4078d89b005a039001c068010],[0xaba334af2abaf09d35878de9b005a039001c068010,0x2aebc2743b49b005a039001c068010,0xab8334afbabaf09d3487af29b005a039001c068010,0x2ac0c6ab44ac3c272dc1d0f2ac709b005a0390024064010,0x2ac0cf2b44ac3c272dc1d15aac709b005a0390024064010,0x2ac0d5ab44ac3c272dc1d17aac709b005a0390024064010,0x2ac0d6ab44ac3c272dc1d1d2ac709b005a0390024064010,0x2ac0d6ab44ac3c272dc1d1e2ac709b005a0390024064010,0xab43d01d1eaac709b005a0390024064010,0x2ac8d62b44acbc270dc1d1eaac709b005a0390024064010,0xab2f09c0d5aac709b005a0390024064010,0x96e45a1c97645c11683583c9c0a64282f1229038004e039002406c010,0x97645c0ef0a6428359229038004e039002406c010,0x96c45aa517645c316a3583c160a6428379229038004e039002406c010,0x25b26176365a8d60f05229be1229038004e039002406c010,0x96c85a2417685c8c96a3583c0f8a6828bd1229038004e039002406c010],[0x25a26172325a8d60f05628bd1229038004e039002406c010,0x96ea5a1f974a5c8c96a3583c0f0a4a28bd1229038004e039002406c010,0x24b2613024b0d60ea761e279229038004e039002c068010,0x24b2e93024b0d60ea761e2e1229038004e039002c068010,0x24b3513024b0d60ea761e341229038004e039002c068010,0x9303d01e359229038004e039002c068010,0x92e3583a0cf1229038004e039002c068010,0x24b3613264b8d60e8721eb69229038004e039002c068010,0x924b44a0924358399d87431438004e0390034064010,0x924d64a0924358399d87431e38004e0390034064010,0x924f04a0924358399d87433638004e0390034064010,0x924f44a0924358399d87433c38004e0390034064010,0x924f44a0924358399d87435038004e0390034064010,0x924f24a0924358399d87435238004e0390034064010,0x24a0f407435238004e0390034064010,0x2498d60e43b838004e0390034064010],[0xa763ba9b80062036008c06a000,0xaa4f09f96a763d49b80062036008c06a000,0xa7e51e9b80062036008c06a000,0xaa6f89f94a743dc9b80062036008c06a000,0xa723b09b800620360094066000,0xaa07e9faf2723ba9b800620360094066000,0xaa0969fad2723d29b800620360094066000,0xaa09c9fa7a723d89b800620360094066000,0xaa0b09fa6a723dc9b800620360094066000,0xa7e5769b800620360094066000,0xaa2b29fa62703de9b800620360094066000,0xa7a969d1ca723f89b80066034008c066000,0xa7ab89d1ca725129b80066034008c066000,0xa7251a9b80066034008c066000,0xa78d89d972725309b80066034008c066000,0xa78dc9d962725349b80066034008c066000],[0xa7657c9b80066034008c066000,0xa7ade9d95a705369b80066034008c066000,0x8faf23c1d0ea3bc388016036008c06a000,0x8ea3d6388016036008c06a000,0x8f831c3c970ea3de388016036008c06a000,0x8f253a388016036008c06a000,0x8fa3323c958e83f4388016036008c06a000,0x8f6903c358e63b23880160360094066000,0x8e63bc3880160360094066000,0x8f4ba3caf8e63d43880160360094066000,0x8f4d03cae0e63da3880160360094066000,0x8f4d43cad0e63de3880160360094066000,0x8f4d63cac8e63f03880160360094066000,0x8f25923880160360094066000,0x8f6d63cac8e43f03880160360094066000,0x8ee9e3a1c8e63fa38801a034008c066000],[0x8eed03a1c8e651438801a034008c066000,0x8eeda3a1c8e651c38801a034008c066000,0x8e653238801a034008c066000,0x8ecf23a978e653638801a034008c066000,0x8ecf43a970e653838801a034008c066000,0x8ea59438801a034008c066000,0x8eef43a970e453838801a034008c066000,0x8b682cbf8a64281d87a3be1c800a036008c06a000,0x8b682c8cc0a64281d87a3d81c800a036008c06a000,0x8b682c8ce8a64281d87a3f01c800a036008c06a000,0x8b6356299e87a3f61c800a036008c06a000,0x229a0a255c1c800a036008c06a000,0x8b2356289c8783fa1c800a036008c06a000,0x8b6a2c8cf0a4a289c8783fa1c800a036008c06a000,0x8aca2aa70a6428360763b41c800a0360094066000,0x8aca2aaf8a6428360763be1c800a0360094066000],[0x8aca2ab60a6428360763d61c800a0360094066000,0x8acf629b70763dc1c800a0360094066000,0x8aca2a370a6828b50763f01c800a0360094066000,0x8a8f628b48763f21c800a0360094066000,0x8ae82a370a4a28b48763f21c800a0360094066000,0x22928a25b41c800a0360094066000,0x87eb41e1c8763fc1c800e034008c066000,0x87ed61e1c8765161c800e034008c066000,0x87ef01e1c87651e1c800e034008c066000,0x87ef41e1c8765341c800e034008c066000,0x8765381c800e034008c066000,0x87cf61e9c07653a1c800e034008c066000,0x87a59a1c800e034008c066000,0x21b0046035000c064010,0x2184de136009e0e2000,0x155de13600bc072000],[0x12446b070009e072000,0x537000d606e000,0x14f867537000d606e000,0x14e9e137000f406a000,0x537000f406a000,0x14edf137000f406a000,0x14ec63537000f406a000,0x14e866937000f406a000,0x14e0fd370014e066000,0x14e12d370014e066000,0x14e139370014e066000,0x14e161370014e066000,0x5370014e066000,0x14e565370014e066000,0x14e171370014e066000,0x14e17d370014e066000],[0x14e1a5370014e066000,0x14e5a9370014e066000,0x14e1b1370014e066000,0x14e1b9370014e066000,0x14e5bd370014e066000,0x14e1e1370014e066000,0x14e5e5370014e066000,0x471003c06e000,0x11e46ac71003c06e000,0x11e06f071003c06e000,0x11d1e471000d606a000,0x11d1f471000d606a000,0x471000d606a000,0x11d462071000d606a000,0x11d063871000d606a000,0x11d466471000d606a000],[0x11d467871000d606a000,0x11d06a071000d606a000,0x11c92071000f4066000,0x11c93071000f4066000,0x11c93c71000f4066000,0x11c96471000f4066000,0x11c96871000f4066000,0x471000f4066000,0x11cd6871000f4066000,0x11c97471000f4066000,0x11c9a071000f4066000,0x11c9a871000f4066000,0x11c9ac71000f4066000,0x11cdac71000f4066000,0x11c9b471000f4066000,0x11c9bc71000f4066000],[0x11c9e071000f4066000,0x11cde071000f4066000,0x11c9e471000f4066000,0x11c9e871000f4066000,0x11cde871000f4066000,0x11cde471000f4066000,0x45321406b439001e06e000,0x45321406e439001e06e000,0x114c6f839001e06e000,0x45341446f039001e06e000,0x11446f039001e06e000,0x45251446f039001e06e000,0x453214072839001e06e000,0x114c73c39001e06e000,0x453414473439001e06e000,0x114473439001e06e000],[0x452514473439001e06e000,0x114c77039001e06e000,0x453414476839001e06e000,0x114476839001e06e000,0x452514476839001e06e000,0x114c7a039001e06e000,0x439001e06e000,0x11487a439001e06e000,0x114077039001e06e000,0x452514077039001e06e000,0x453414077039001e06e000,0x10f1e839003c06a000,0x10f1f839003c06a000,0x10f062439003c06a000,0x439003c06a000,0x10f462c39003c06a000],[0x10f063c39003c06a000,0x10f066839003c06a000,0x10f467039003c06a000,0x10f067c39003c06a000,0x10f46a439003c06a000,0x10f46ac39003c06a000,0x10f06ac39003c06a000,0x10e92439000d6066000,0x10e93439000d6066000,0x10e96039000d6066000,0x10e96839000d6066000,0x10e96c39000d6066000,0x439000d6066000,0x10e97839000d6066000,0x10e9a439000d6066000,0x10e9ac39000d6066000],[0x10e9b039000d6066000,0x10e9b839000d6066000,0x10e9e039000d6066000,0x10e9e439000d6066000,0x10e9e839000d6066000,0x10e9ec39000d6066000,0x437001e068010,0x437003c064010,0x435001e064010,0xa6e000,0x8e2000,0x872000,0x86c010,0x868010,0x864010,1]],
[[0x8e33017bc029c0685feb0e1501c26639d4070800a17117fe34397405fb00bdf01464c2fd4c5f900bdf0146e22fc4051a30a123143c22d44c50b08a151166c02844a053998a711146ac39e8c73b08e7831ce822850473980a1061ce0028e4c72e00a3311cbc028fcc72d00a3d1147423964051a00a304143a2286445088d0e16191c6402ff40569b8e1c01c34638c0070f00bfc016f623860c70a00e12217fe02fec053d30bf6317f082f7885ee80ab430ee822a74454d80a7a00ee6229ec685b900b11014e8c29c0050998b7110d64c2948c52e08b5f314ac2295445ae00a51614246287845a898a161142a22cd80508ac86551f0cb2a1958432a1437a8d896b668dc9b6e2da0b60507a141bc679248a78314e8229d8c53810a5f317f82296845fd80a58114a062f7803bc88a1c117ba0286003bb08a1010ee4c2cd0058a98b300162222cc8058998b1e015fa21ad4458e80afa00d6682c68458c08b164162422bf8457d38a780143662b4c053a00a1f114ec629c0050990a5f0142001aecc3be88a5a1156e0296003bd08a5030eea22870453d80a1800ee422841e431b8f861850cba2196d432b886554b7411be36f09bb195f45b815e85b01f574b0f933d44f7193c44dd3a2d88b52a25975522d1f4785a4160b453880a1210d70229780508806b610d6422940450817863910c6e58af12b8a5d917045a293224b9da7ec9d148f0c3a8f0a4428b8783e489a6c0131c40061c004837000868010,0x87921e17a201e6905dc08e570177402ed803ca08e550177002b6403c90f07b85173422b7c03fe0f079d10f3e01e6c43cea0add00f3022b6c03cb08ad900f24381ec843d80f8e5700f282395403c920e5211ca0238f805fe00b7b181c7a01ef803dd08e3b00f7801ee1071c007b711c6c01ed4471a007b170f3221e5c43c980774214f401dcc85e820bb9117b402eec45ec00bb900ffc3c2f4445eb80bd3117aa02f4403fb20bbe0176822ef005d908bb801760e2e7445cf88b9d00ff882e6045cb08b9470ff621fe443fba0698515f222bdc03898f07d910fb601f5c43eca0af500fa822bcc03e908af100fa0e1e7443cf8079b10f3a82b7403cc08adb00f2c22b6403c925863b1f0c7e3c18f0431d0cb247ecc032caca93263a68217a506889a6268a17c25e1f07f510fe681fc043ef08b92016f601f71c3ea087d21172202dfc03e810b7c016f041e6043cb08b7700f2442dd083c990ad70152c01a6c456a80a9400d3282b40053f88abe014fa22b4c055e00a7b7157422ae0455b0077d2156e01de8853f08a7c114f401dd4853d8077230f3821fd403cf087f300f3801ac503f80079910fbc01e5c43ee0079370fa821f4843e82079810f2c21e492031b9f86141e0ca621945431e8863b3c5f497a467d59c2668759426499593c3684d8435c4d5182fc4bd12d88b54d249ad502d1ec74575150b834f0869c10f2001dd4034c1077f00ee441dec43b98f863910c6e36c892fc6bd0cab44ac0f12a2499727e369c0e0f036398c8a44288e07452ab9a6c0131c40061c004837001064010,0x1152a01ae84558806d2114fa22d4c053d806bc116a201d70035d08a9900dbc22a54454b88a9500e3022a48036a88a9000da621d6c453f806d0114fa01af8453d806ba7a16b601b6045ac806d6216a601af045a8806ba116ae22d5445a880b102167e01bc0459e806de10dba21b6c4509006d71167401b44459c006bf1166c01aec4508006b34d0f3a01a60454e88a9f1153a01c684558807961156601e484558a0a951152e22a54038c20a7e00e2e229f0038a88a7a00e269e1afc435d906fb10df241dc0037b0875e00de821d700379086d510da641b40435f086ba10eb221d5c43aaae061d60c62a1878430e2c2e032ba12e64b8ad13664f993824d348a9600d3622a50034c8871010dfc2286c037e08a7f00dec229f4037a08a7b0143e01bc88368086be1142601ae88508006bb290ea421d40439f0873c10e7421ce0439f006b610e6c21cd04399086b210e663c1a74434c9071010dfc21bf0438b806f610e2a01bd04389806f220da021af8435d1f0619280c289218d443199861f10c3a7aae142b24bc12ecab912e0be59896244e893644b959243189e178ee701f1c86d110d7e21aec435c886ba00d6e21acc7c30d8861940c2c21850655e2570ac95124cf13b54e0a87451cca83d50e8e03099a6c0131c40061c004c35000864010,0x432fb067350ce0219786033cb067d50cf4219e06433b8867530ce22197d3432a8f865950cac21950bc31d0f863e1e0c7a218ec6830eb063150c3c218706434a8869330d22219fc6833b8867530ce22197c7a1544c1fde031b8f861850cba2196d432b8865540c2a3c194843282863c10c743d6a99caa0529ea58f8723d958ec3be18e4431ba427cc9daa70383cb0e8a398dc26e0011c002e1b800434008866000,0x5d347ecdd627549d32f76c1d957d49f327c41df27709da17509d2486f11b02d6c91b836d85b516c4643089b244ff93fa4fdabf04fb153300cb13ea4f98b2a4c993aa4e98dae232ba92e44b80dc2a83162fa8badce8a37e6de937432be0b722bd8b623eae142b24bc12ecab912e0b4a99caa0529e8ec8b482c160aca2a9c87c3d0af92ba349f3276a9c240a4428b878a1d8dc26e0020e00281b800434008866000,0x27f8a2e27d8a3a28d8e1fe28889fe28b8a3228bb5a6a299923a28d8a6228f89e83c8a8a2626f09fa27d89e47868a178506809a4268217e25e9f13664f993824d0cd8fc7e2fa8ba3b46d09b086b89aa305f897a25b116a3859096044e093444b15926be3e9c8f4563b9d0b482c160aca2a9c87c7124a89263a3c30eaa390c8a4428b878a1d8f40e20010e00241b800434008866000,0x8bfc016f6f62ff485fd2e8b92016f6322e4405bf90b7c016f0ba2b4c643be90ab700ef459c5b9168721e4083bf9077b3814e00284c852f80a10214a2701e4003ba9077f00ee441dec6b031c363204bfb717645c11683d03c1c0a44288d069668558a091484d8027038800e038008c06c010,0x22f7803bc90bdd00eec7c2e4805bd9c0b76216ea7c2b4ce03ba10a7a00ee63bcbe92f43361e4083bf8c07722a14e00284c852f80a10181420541e4003ba9077f00ee4301dc86b031baf3204bf8c2f4bc5d91703789f2f0a44288f869668558a091484d8027038800e038008c06c010,0x117fa02de9283ba10a7a00ee6922ff085fd8e8bde00ef242f7403bb307732b172402dec785c800b7e216fa02de4745bb10b7560f26562b4c783be10ab600ef63a1dd0853d007737e0c6cd0be92f49e5b116a941e4083bfb077a60ee43c29c0050990a5f01420c294185080f079000eea41dfc03b93077a60ee433c18e5831bad3204bf8e2f4b45d9170c5a8dd27c5c3c960a442895869668558a091484d8027038800e038008c06c010,0x10ee8962ff07c5ef007791b0ee67c2e4005bf0f8b761b0f267c1df07c3ba0c586365d5f564b64c0f20361de983b90d8a700142636294185080d879000eea361de983b90cf063960c6e9ec814af49e5d8d96a3749f170f252291c069668558a091484d8027038800e038008c06c010,0x117f802ded303ba20a7b00ee47e2ff105fd0d8bde00ef282f7003bb8c87731c172602de8a05c800b7e416f802de06c5bb20b74190f26382b48a03be20ab700ef4361dd1053d807721890c6cb6bea2f69a5b2168901e4103bf0c877a60ee43229c00509a0a5e0142232294185080c879000eea81df803b98c877a60ee433c18e5831ba6b208bf0faf49a5da172325a8dd27c5c3c8f8a482817069668558a091484d8027038800e038008c06c010,0x229ec03b9258bfa1f17b801ddc643b9a40b7c016f03e2dd0643c9a40ab700ef43e29ec03b90c486365f5ed64b44c0efc321de983b90e8a5e0142232294185080e877e00ee6321de983b90cf063960c6eb2bf0faf4b25c8c96a3749f170f2562817069668558a091484d8027038800e038008c06c010,0x117fa02de9303baa8a7b00ee47c2ff545fd0d0bdf00ef0a2f7003bb8c87731b172402deca05c880b7f516f802de0685bba8b74190f26362b4ca03bea8ab700ef4341dd5453d807721890c6cb4be2af6985ba9687e1e4543bf0c877a60ee43029c4050928a5e0142232294185080c079100ee8a1df803b98c877a60ee433c18e5831ba6322abf0faf4985d2972325a8dd27c5c3c8f0a6a2817069668558a091484d8027038800e038008c06c010,0x8b1061424828400359bc0b153162222c4cc57e886b5115f401acd7c50d98a1f4142642840035db5873e00d6c81ac84399bc06186f575b0964b142621ae44508006b710d66741cc4438f8871d3a0d7221ae8035b886b31ab0c3421861b95f2575b89812586b53b3b1d0ec3d1b0d667018492091484d8027038800e0380094068010,0x8b1061424828400359be8b153162222c4cc57e886b5115f401acd7c50d98a1f4142642840035db5873e00d6c81ac84399bc06186f575b0965c142621ae44508006b710d66741cc4438f8871d3a0d7221ae8035b886b31ab0c3421861b95f2575b89812586b53b3b1d0ec3d280d667018492091484d8027038800e0380094068010,0x45880c78b153162222c4db050d98a1f790e7c01ad8b609669142621ae44508006b73b0e6221c7cec35c886ba00d6e3581869bd5f782604961e81d0ec3d2c0d667018492091484d8027038800e0380094068010],[0x2284c62458a8c8afc10d68bc286c645093c86b31e8570734509886b950d645e1cc5438e1786b950d643581865ad5f5571ac981b94e9ac3d2f0d667018492091484d8027038800e0380094068010,0x8b10615f882be80359af0a1e6142482840035dbc0733780c30574284d0508806b640d64701c79038e1c06bb00d6c81ac86a030da061978571b0971b84e8e0756a0d667018492091484d8027038800e0380094068010,0x1142201ac8624589b06b5315f401acde0508006bb5f0e7c01ad9835918733780c30daaeb512cd81ae0c508806b640d645a1cc0c38f2071c2d0d7061aec035b206b21a80c3681865a55e7571a499325c6e13a381d4e43c390d667018492091484d8027038800e0380094068010,0x8b1141426a284403593e0b153162242c4d057e906b5315f401acd6850d98a1f61426a2840035daf873e00d6cc1ac8c399bc06186d575a8966a142441ae0c508806b640d645a1cc0c38f2071c2d0d7061aec035b206b21a80c3681865a55e7571a499325c6e13a381d4e43c390d667018492091484d8027038800e0380094068010,0x879c00d3281e5c43c988712189152c01a6c454a00699414fe229f4453db4079c10f3c21e700358a079910f2e21e4da034e0869850e2c21c5043893506146f565bc925a0d3e21a7443ba0069920ee6701b44435f886bb20d74701a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b1e0d2c501848a157684d8027038800e038009c064010,0x879c00d3281e5c43c98871218e152c01a6c454a00699414fe229f4453db4079c10f3c21e700358a079910f2e21e4da034e0869850e2c21c5043893506146f565bc926b0d3e21a7443ba0069920ee6701b44435f886bb20d74701a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b2b0d2c501848a157684d8027038800e038009c064010,0x879c00d3281e5c43c98871218e152c01a6c454a00699414fe229f4453db4079c10f3c21e700358a079910f2e21e4da034e0869850e2c21c5043893506146f565bc92780d3e21a7443ba0069920ee6701b44435f886bb20d74701a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b2f0d2c501848a157684d8027038800e038009c064010,0x21e70034c8cd0a9600d3622a50034cb7079c10f3c21e700358b7069c10d30f21851bd596f249e834f8869d10ee801a64e8368886bf10d76741a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b3a0d2c501848a157684d8027038800e038009c064010,0x879c00d3241e5843c90871318c152c01a6c454a00699414fc229f0453d34079c10f3c21e700358a079810f2c21e49a034e0869850e2e21c544389b506146f565bc927a0d3e21a7443ba0069940ee45c1b44435f886bb40d765c1a7c434e886991ab0c2c21851b95b2565b89412486b5393b1c8ec3b3c0d2c501848a157684d8027038800e038009c064010,0x43cb0cd0a7e114f8d41e7143cc087966a0d38a1c5c438a965124f21a7c434eb07722d0da221afd835d96869f10d3a3581859bd5b782504921e81c8ec3b3d0d2c501848a157684d8027038800e038009c064010,0x879318d152e01a69053f10a7b6a0f3e81e6083c9b5069940e2e41c48769581e80d3e41dd4034c287722d0da241ae9435d96869f20d303581855b95b2561b8941ae4e1b83b3d0d2c501848a157684d8027038800e038009c064010,0x21c4c63454a00699414fa229edac3ce006b140f2e21e4dbc38a087126b0c285b01a7043ba8069850ee45c1af8435d286bb2e0d3821a606ac30b8861578561bc931ad4e0ec73780d2c501848a157684d8027038800e038009c064010,0x86542ca0c32a1970432d1678f835a18e0b3d3b791e4e87429e4dc00703800462036008c06a000,0x86592ab0c3258195c432a8f42a453818dca713f2d4ec6ac742ab4dc00703800462036008c06a000,0x432b8f406364b0cba3e195cae47d1ca0c72c18dca713f19e1e0b8742af4dc00703800462036008c06a000,0x432a0ef86364c0cb43e19507a15329a0c72c18dca713f294e9f4782dd4dc00703800462036008c06a000],[0x10caa5819646832b206541df0c6c5c18646832e2065a1b0cac819507a1534d1f073431cb063729c4fca53a7d1e0ac752ba4dc00703800462036008c06a000,0x863a2ca0c2a3c194843281678f4f818e0e2139481e5ac722994dc007038004620360094066000,0x863f2ab0c2a7a18f4431d8f42a03d618dca713f5e4e46ac7229e4dc007038004620360094066000,0x10c765818fcac31e8863b7a0c6c31a1854ac329886511e0c7a218ec7a150581ec66431cb063729c4fd69394c1e17c722aa4dc007038004620360094066000,0x10c765818fcb431e8863b7d0c6c3101854b4329886511e0c7a218ec7a150581ec67031cb063729c4fd3d394f1e170722ad4dc007038004620360094066000,0x10c765818fcb431e8863b7f0c6cfc1854b4329886511e0c7a218ec7a150581ec67831cb063729c4fd3539591e168722af4dc007038004620360094066000,0x431e8c486361aa0ca63e18f4ae47b19f0c72c18dca713f19e1e164722b84dc007038004620360094066000,0x431d0c406361ab0ca03e18e87a1511ef0c72c18dca713f4c4e168783894dc007038004620360094066000,0x10c765818fcb031e0863a1880c6cfc1854b0329086501e0c78218e87a151581e867c31cb063729c4fd31385a1e164732b84dc007038004620360094066000,0x2187183182861f10c3a31418617030abe863410c6461878430e0f427ad63b0c5861a10c3070185c430a8f5a74729cbd0ea72390fe8612484dc00703800466034008c066000,0x2187183182861f10c3a31e18617030abe863410c6461878430e0f427ad63b0ce061a10c3070185c430a8f5a74729cbd0ea72391450612484dc00703800466034008c066000,0x10c383fe1855f431a086322cf1d86a430d1c861710c2a5389cbd0ea72391470612484dc00703800466034008c066000,0x10c623f2185462c30f8861d1e84f0a6030c96861710c2a3dc9d972723563914c8612484dc00703800466034008c066000,0x218750318a861f10c3a33618616030abe863510c66a187c430e8f4278d23b8d6861b40c3256185c430a8fc276589cbe0e85e3914d8612484dc00703800466034008c066000,0x10c3e33a186073031ab061f2ca1dc6b830da06192a0c2e3f49d8d40e85c3914e0612484dc00703800466034008c066000,0x10c3833818607343193061c1e84f4a3c30da06192b0c283f29d95a70fa3a1650612484dc00703800466034008c066000],[0x218750318a061e10c3833818616030abe063410c64a1878430e0f427ad23b0d7061b40c32541858430a0fca76569c3e8e85c3994e0612484dc00703800466034008c066000,0x5bd46c47a1d046f8dbc26edbd5d2c81690581bc57895c1ac4eca64522144ec3c1ef4dc00d01c0056036008c06a000,0x16f51b13a6c91b836d85b516c46a9d046f8dbc26eca97c16e457b16c5295d19e5486a85a41607355e2571fd3f2d4eca64522144ec3c1fc4dc00d01c0056036008c06a000,0x16c91b81af7411be3c5f05b915ecbf85a41607695e18d4fcae8522144ec3c2884dc00d01c0056036008c06a000,0x16f0f9b2196dc5b41a974065bd395f05b956c0e95c1ae54c6605a1e857955d18b4fca53a28e148f43c28b4dc00d01c0056036008c06a000,0x5b746c46bdbd46ecb57c45e91b01e854cbf55d18b4fca53a28c1490502be4dc00d01c0056036008c06a000,0x16c0f9b866d4db11aa6f865bb2e6e0d7a46c0e15d1b854c668581dc57dd5d18b4fca53a298140e43d28d4dc00d01c0056036008c06a000,0x16f15b0396c95b846d89b536c4675d056f91bc56ecb17d26e0d7a46c0e15d1b854c6345a51607715f757462d3f294e8a2c535140e43d28d4dc00d01c0056036008c06a000,0x16487e99f567099a69564b60575151399125f9b15a25606b1391e81488516c0e872957284dc00d01c00560360094066000,0x5924c66419756509927b5f097b2f67d59c2668b995264ce5591af5406a45751517d9125f8617b5c5689584e4fd79391e81488516c0e873d57284dc00d01c00560360094066000,0x5924c66419756509921885f097b2a67d59c2668ed95264cb1591bc540670575151b19125f8717b585689585a4fd69391e81488516c0e876d57284dc00d01c00560360094066000,0x16641971995f0a99f4c6549932a5646f95019a15ded91295ed355a2561753f4f4e47a0526e0e877957284dc00d01c00560360094066000,0x5934a664197565499318a5f117a1e67d59d266cf595264ca9591be540668575155b99145fc7d7b4b5689585f4fd35391e81490506a0e87a157284dc00d01c00560360094066000,0x16546657a2a674fd95389155ed7f1f5ed295a6a4fcae450690e87a557284dc00d01c00560360094066000,0x5924a660196465499218a5f557a1e67919d2668f5952648ad581bd54466c564155b99055fc7d7b4a568959684fd31381e814d450690e87a557284dc00d01c00560360094066000,0x59218a5f557a2c668fd921e8544a359055fc7d7b4c565a13f4c4e07a0535140b2957284dc00d01c00560360094066000],[0x15c0657425cc97118c571715925e097655c89701e84f473c3e5a57895c1ac4e8e53929d0f4e43a28e4dc00d01c005a034008c066000,0x15c0657425cc971199571715925e097655c89701e84f473c3e6b57895c1ac4e8e53929d0f4e43a29b4dc00d01c005a034008c066000,0x57028a56497825d8ef83e7857877d3929d0f4e43a29f4dc00d01c005a034008c066000,0x15c1d7525c897019b575695925e097675cc9711e84f07343e7a57955d1ac4ecb93929d0f4e43a2aa4dc00d01c005a034008c066000,0x5751f95646d7325c47a13c2ce5746b13b2c4e4b383a2ac4dc00d01c005a034008c066000,0x15cc6795c5b5e465733af0fded5f75746b13b2c90f0e03a2ad4dc00d01c005a034008c066000,0x15c157415cc97019c571695815e497675cc9701e84f47343f7b57dd5d1ac4ecad3829e0f0e03a2ad4dc00d01c005a034008c066000,0x15c06715c5d5d865701e84f4b215f75746b13b2b4e0a783c2dd4dc00d01c005a034008c066000,0x4f52837ccf35f3e0cf413d864f01371b8b722d1789718a1f5685a41606ecba22e48b5392604961ae1e0e8756e1488513b0f0bac90381c400701c0056036008c06a000,0x13d463cf833d04f61e825c7705a4160730ba22e4ec9812587a0756e1488513b0f0be090381c400701c0056036008c06a000,0x4f528378cf26c3e0cf413d878f11375b8b622d5649718f1f1345a4160764ba22e58b42d2604961ba1e4b8756e1488513b0f0bf090381c400701c0056036008c06a000,0x1379bcf82c3c5bcb62ad16877cba1b2d0a8981be1e4664523d0f0bfc90381c400701c0056036008c06a000,0x4f36f3d4b0dc6c2d90b41e81f4aa0ba42e064b42b25c6f4792b1d1b0524140ee890381c400701c0056036008c06a000,0x13d8a0f03371e0b44d25c66c7d4d16077cb8192d0a099325c6f4792b1d1e050390f4e2490381c400701c0056036008c06a000,0x4f41e378cf26c3e0cf423d8a0f03371acb752d1349719b1f5205a5160768bb52e064b428264c971bd1e4ac746b14d450390f4e2490381c400701c0056036008c06a000,0x13450bc283404d213410bf12f570db13650d6135060be12f04b722d06f4931981ed645751507e0941249f4786b1ccf4522145b03a38e1c400701c00560360094066000],[0x4d142f0660db13650d61350764931e915d4542892504921e81ccf4522145b03a39b1c400701c00560360094066000,0x13450bc283444d313450be12f1a4db13650d6135074bf12f44b622d46e09319d1e930575150a38941248624795f1ccf4522145b03a39f1c400701c00560360094066000,0x1344a8d1134c4d16e36c4d92c2fc4bd12d86e09319f1e9285729d25049218c1e570733d149b83a3aa1c400701c00560360094066000,0x13448bd1e3444d313450bf12f5a4db13650d713547cbf12f44b642d06b09319f1e928575154a60941248638795a1ccf4524141a83a3ac1c400701c00560360094066000,0x12f478d152fc4bd6e35c4d51f2fc4bd62d06b09319e1e93c5529825049218f1e564734a141a43a3ad1c400701c00560360094066000,0x13490bf6b3690d7282fc8b752d0e34564154a60941981e4638535141a43a3ad1c400701c00560360094066000,0x4d142f1acd94350a0bc12dd4b42ca1ecba09318f1e564723d14d45048e1c400701c00560360094066000,0x1268c9e327449b1892c84b0227049a22597c931ef1ddb03e1bf2504921af1d0e4737a0f4e43a3ba1c400701c005a034008c066000,0x1268c9e327449b18e2c84b0227049a22597c931ef1ddb03e1d82504921af1d0e4737a0f4e43a3bf1c400701c005a034008c066000,0x1268c9e327449b18e2c84b0227049a22597c931ef1ddb03e1dd2504921af1d0e4737a0f4e43a3cb1c400701c005a034008c066000,0x126866cb212c1b0932db0f877c9412487a0737a0f4e43a3ce1c400701c005a034008c066000,0x127c66c9d126da4931ef1d8b2c9412486e4752f1cc6ac3a3d81c400701c005a034008c066000,0x126c49f227449b18c2cc4b1227449b32597c931ee1d9b03f1df2504921ba1d4b8737b0f0e03a3d91c400701c005a034008c066000,0x49d18d2ccc9d4258ee43f1df2506ec751a90f0e03a3d91c400701c005a034008c066000,0x49a18d2c0c9a3258b34772cc24c6e8752e1c9ec3c4891c400701c005a034008c066000,0x53c3cf4e8e5395bc4d802f01b0046035000c064010],[0x5547a54db5504c4f0eed3e2d4e8e5395c94d802f01b0046035000c064010,0x55048b4f969395cd4d802f01b0046035000c064010,0x55518a549a9503f4f4f3d3e294ecb9395d84d802f01b0046035000c064010,0x55518c549a1503f4f4f653e294ecb1395da4d802f01b0046035000c064010,0x5524f84f8a53b5fe4d802f01b0046035000c064010,0x55418d5497d513f4f0f693e294ecad385db4d802f01b0046035000c064010,0x47f7e1f1b47b5f1d8ea4793a1d0e4735bd1c002901b0046035000c064010,0x4763ec1d0e4735ca1c002901b0046035000c064010,0x47e1981f5b47a5a1d8f2c782e1d0e4735ce1c002901b0046035000c064010,0x47a4a81e170735d91c002901b0046035000c064010,0x47f19c1f1ac7a581dcf68782b1d4bc735db1c002901b0046035000c064010,0x47f19d1f1a87a581dcf6c782b1d4b8735dc1c002901b0046035000c064010,0x47c58d1e0ac7568a1c002901b0046035000c064010,0x47e19d1f1a87b581d8f6c782b1d4b8725dc1c002901b0046035000c064010,0x45f51746305a4161a0565155b43e3a91488513b0f0e43b5be0e002301b0046035000c064010,0x45f51746645a4161a0565155b43e3ba1488513b0f0e43b5cb0e002301b0046035000c064010],[0x45f51746645a4161a0565155b43e3bf1488513b0f0e43b5cf0e002301b0046035000c064010,0x45f19c169b0567a0f8f24523d0f0e43b5da0e002301b0046035000c064010,0x45651512b8524141a83b5dc0e002301b0046035000c064010,0x45d19c161b0546d0fcf3850390f4e03b5dd0e002301b0046035000c064010,0x45f217463c5a5161a0574151b43f3c914d450390f4e03b5dd0e002301b0046035000c064010,0x45a5161668535140e43d68d0e002301b0046035000c064010,0x1142442845b83ba10773780d7471a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x1142442845b83ba10773780d747321a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x8a12780ee891c1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x1142482841b03ba20772780d767381a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x45083c0772780d767381a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x11426a2841ac3baa8772780d767381a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x1142442845b83ba10773780d747541a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x8a12780ee893e1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x1142482841b03ba20772780d7675a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x45083c0772780d7675a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010],[0x11426a2841ac3baa8772780d7675a1a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x8a12780ee89581a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x1142482841b03ba20772780d767741a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x45083c0772780d767741a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x11426a2841ac3baa8772780d767741a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x8a12780ee89701a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x21a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x8a13780eea9721a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x4508bc0773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x11426a2845ac3baa8773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x1142482845b03ba20773780d747781a58f03591e06961ac0c26f0ab3c1223589b004f071001e070010,0x29b8006b070008d606e000,0x431c16c0f07f69b8006b070008d606e000,0x431b8f427c9ba9b8006b070008d606e000,0x431b95586391f0c6e3d09f2c8f29189b8006b070008d606e000,0x21864b3c30d886191e84e9bc751ad0c265389b8006b070008f406a000],[0x2186cb60751b90c265389b8006b070008f406a000,0x218607a13b2a80c265389b8006b070008f406a000,0x21864b7030d206181e84edb0741bc0c265389b8006b070008f406a000,0x2186cb60751ca0c265389b8006b070008f406a000,0x218607a13b2b90c265389b8006b070008f406a000,0x21864ba430d206181e84edb0741cd0c265389b8006b070008f406a000,0x10c265389b8006b070008f406a000,0x21868b60741da0c265389b8006b070008f406a000,0x218647a13a2be0c265389b8006b070008f406a000,0x21864ba430db06191e84e9a8751dc0c265389b8006b070008f406a000,0x21854ba030b886151e84e1bc737c0c265389b8006b0700094e066000,0x21854bb430b886151e84e1bc731880c265389b8006b0700094e066000,0x21854bbc30b886151e84e1bc7318b0c265389b8006b0700094e066000,0x21854bbc30b886151e84e1bc7318d0c265389b8006b0700094e066000,0x2185cb607318e0c265389b8006b0700094e066000,0x218507a1391fd0c265389b8006b0700094e066000],[0x21854bb830b086141e84e5bc7218e0c265389b8006b0700094e066000,0x21854be830b886151e84e1bc731990c265389b8006b0700094e066000,0x21854bf030b886151e84e1bc7319c0c265389b8006b0700094e066000,0x21854bf030b886151e84e1bc7319e0c265389b8006b0700094e066000,0x2185cb607319f0c265389b8006b0700094e066000,0x218507a13928e0c265389b8006b0700094e066000,0x21854bec30b086141e84e5bc7219f0c265389b8006b0700094e066000,0x21854bf030b886151e84e1bc731a90c265389b8006b0700094e066000,0x21854bf030b886151e84e1bc731ab0c265389b8006b0700094e066000,0x2185cb60731ac0c265389b8006b0700094e066000,0x218507a13929b0c265389b8006b0700094e066000,0x21854bec30b086141e84e5bc721ac0c265389b8006b0700094e066000,0x21854be830b886151e84e1bc731ad0c265389b8006b0700094e066000,0x2185cb60731ae0c265389b8006b0700094e066000,0x218507a13929d0c265389b8006b0700094e066000,0x21854be430b086141e84e5bc721ae0c265389b8006b0700094e066000],[0x21854bbc30b086141e84e5bc721ae0c265389b8006b0700094e066000,0x10c265389b8006b0700094e066000,0x21858b60721ad0c265389b8006b0700094e066000,0x218547a13829c0c265389b8006b0700094e066000,0xb204bf9df0a44288d6aac3589b800b603800bc06e000,0xb204bf9df0a44288dcaac3589b800b603800bc06e000,0xb20790290df2ac3589b800b603800bc06e000,0xb208bf1de0a48280de2ac3589b800b603800bc06e000,0xafc790280de2ac3589b800b603800bc06e000,0xb22abf1dd8a6a280de2ac3589b800b603800bc06e000,0xaf84bd8dcb204bf96af63d09f0dc8a44288e52ac3589b800b603800bc06e000,0x2be0ddb2074bd8f427c35c290e7aac3589b800b603800bc06e000,0xaf88bd0d7b208bf1c2f63d09f0d60a48280e6aac3589b800b603800bc06e000,0x2bd0ddafc70bd8f427c370280e6aac3589b800b603800bc06e000,0xafaabd0d7322abf1c2f63d09f0d58a6a280e6aac3589b800b603800bc06e000,0x2be0ddb207ebd8f427c352290ee2ac3589b800b603800bc06e000],[0xaf88bd0d7b208bf1eaf63d09f0cf8a48280ed2ac3589b800b603800bc06e000,0x2bd0ddafc7abd8f427c356280ed2ac3589b800b603800bc06e000,0xafaabd0d7322abf1eaf63d09f0cf0a6a280ed2ac3589b800b603800bc06e000,0x2be0ddb2096bd8f427c33a290f42ac3589b800b603800bc06e000,0xaf63d09f17eaac3589b800b603800bc06e000,0x2be8ddb2298bd8f427c338298f4aac3589b800b603800bc06e000,0x2bd8ddafe7ebd8f427c352288ee2ac3589b800b603800bc06e000,0xafaabd8d7322abf9faf63d09f0ce0a6a288ee2ac3589b800b603800bc06e000,0xaf88bd8d7b208bf9faf63d09f0ce8a48288ee2ac3589b800b603800bc06e000,0xaba3beaf92ba3d09d0ef07a53c9b800b6038008d606a000,0x2af9e407a5549b800b6038008d606a000,0xab83d8afaab83d09d8ed87a55a9b800b6038008d606a000,0x2ae0f42769109b800b6038008d606a000,0xaba3d8af3ab83d09d8ec87855e9b800b6038008d606a000,0x2af9e407a5769b800b6038008d606a000,0xab83f2afaab83d09d8ed87a57c9b800b6038008d606a000],[0x2ae0f42769329b800b6038008d606a000,0xaba3f2af3ab83d09d8ec8785909b800b6038008d606a000,0x2af9e407a5969b800b6038008d606a000,0x29b800b6038008d606a000,0x2af1e407859a9b800b6038008d606a000,0x2ae8f427493c9b800b6038008d606a000,0xab83f2af0caba3d09d0e787859e9b800b6038008d606a000,0xaba3f2af8caba3d09d0e787a59e9b800b6038008d606a000,0x2ac8fc2b64ac8f42703bc1da4aae3589b800b6038008f4066000,0x2ac8feab64ac8f42703bc1da6aae3589b800b6038008f4066000,0x2ac8ffab64ac8f42703bc1dac2ae3589b800b6038008f4066000,0x2ac8ffab64ac8f42703bc1dad2ae3589b800b6038008f4066000,0xab67901dadaae3589b800b6038008f4066000,0x2ac0ff2b64ac0f42723bc1dadaae3589b800b6038008f4066000,0xab03d09c95caae3589b800b6038008f4066000,0x2ac9452b64ac8f42703bc1daf2ae3589b800b6038008f4066000],[0x2ac9462b64ac8f42703bc1db4aae3589b800b6038008f4066000,0x2ac9462b64ac8f42703bc1db5aae3589b800b6038008f4066000,0xab67901db62ae3589b800b6038008f4066000,0x2ac145ab64ac0f42723bc1db62ae3589b800b6038008f4066000,0xab03d09c9652ae3589b800b6038008f4066000,0x2ac9462b64ac8f42703bc1db72ae3589b800b6038008f4066000,0x2ac9462b64ac8f42703bc1dbc2ae3589b800b6038008f4066000,0xab67901dbcaae3589b800b6038008f4066000,0x2ac145ab64ac0f42723bc1dbcaae3589b800b6038008f4066000,0xab03d09c967aae3589b800b6038008f4066000,0x2ac9452b64ac8f42703bc1dbd2ae3589b800b6038008f4066000,0xab67901dbdaae3589b800b6038008f4066000,0x2ac144ab64ac0f42723bc1dbdaae3589b800b6038008f4066000,0xab03d09c96caae3589b800b6038008f4066000,0x2ac0ffab64ac0f42723bc1dbdaae3589b800b6038008f4066000,0xab67901dbd2ae3589b800b6038008f4066000],[0xaae3589b800b6038008f4066000,0xab23d09c16c2ae3589b800b6038008f4066000,0x97445c9df0a44288f49203d0388006b038008f406e000,0x96e45a3417445cb1685b03cb40a44288f69203d0388006b038008f406e000,0x25bb5174365a16c0f2ba290fd1203d0388006b038008f406e000,0x96e85aaf17485c0c9685b03cad8a48280fc1203d0388006b038008f406e000,0x25ab5170325a16c0f2be280fc1203d0388006b038008f406e000,0x96ca5aae976a5c0c9685b03cad0a6a280fc1203d0388006b038008f406e000,0x97445c9df0a44288ff1203d0388006b038008f406e000,0x974790291459203d0388006b038008f406e000,0x97485c1de0a48281449203d0388006b038008f406e000,0x970790281449203d0388006b038008f406e000,0x976a5c1dd8a6a281449203d0388006b038008f406e000,0x25b37974505a96c0f0b02914c1203d0388006b038008f406e000,0x96c85a3597485c0f16a5b03c270a48281471203d0388006b038008f406e000,0x25a379703c5a96c0f0b4281471203d0388006b038008f406e000],[0x96ea5a35176a5c0f16a5b03c268a6a281471203d0388006b038008f406e000,0x25b37974585a96c0f0982914e1203d0388006b038008f406e000,0x96a5b03c1741203d0388006b038008f406e000,0x25bb79765a5a96c0f0962994e9203d0388006b038008f406e000,0x25ab7972505a96c0f0b02894c1203d0388006b038008f406e000,0x96ea5ab5176a5c9416a5b03c258a6a2894c1203d0388006b038008f406e000,0x96c85ab597485c9416a5b03c260a482894c1203d0388006b038008f406e000,0x24bbd93224b96c0e8de1e8d71203d0388006b0380094e06a000,0x24b8c413224b96c0e8de1e8dd1203d0388006b0380094e06a000,0x9327901e8de9203d0388006b0380094e06a000,0x92c5b03a9561203d0388006b0380094e06a000,0x24b8c513064b16c0eada1e0df9203d0388006b0380094e06a000,0x24b8c693224b96c0e8de1e8e59203d0388006b0380094e06a000,0x9327901e8e71203d0388006b0380094e06a000,0x92c5b03a95e9203d0388006b0380094e06a000,0x24b8c793064b16c0eada1e0ec1203d0388006b0380094e06a000],[0x9327901e8ed9203d0388006b0380094e06a000,0x92c5b03a9651203d0388006b0380094e06a000,0x24b8c793064b16c0eada1e0ee9203d0388006b0380094e06a000,0x9203d0388006b0380094e06a000,0x9307901e0ef9203d0388006b0380094e06a000,0x92e5b03a1661203d0388006b0380094e06a000,0x24b8c693264b96c0e8da1e8ef9203d0388006b0380094e06a000,0x9263124a89265b039378765ba388006b0380096c066000,0x92631c4a89265b039378765d2388006b0380096c066000,0x9263304a89265b039378765d8388006b0380096c066000,0x9263304a89265b039378765dc388006b0380096c066000,0x92631e4a89265b039378765de388006b0380096c066000,0x24a9e40765de388006b0380096c066000,0x24916c0e67bc388006b0380096c066000,0x9263364a89265b039378765f4388006b0380096c066000,0x92633a4a89265b039378765fa388006b0380096c066000],[0x92633a4a89265b039378765fe388006b0380096c066000,0x9263384a89265b03937876710388006b0380096c066000,0x24a9e4076710388006b0380096c066000,0x24916c0e67de388006b0380096c066000,0x92633a4a89265b03937876714388006b0380096c066000,0x92633a4a89265b03937876718388006b0380096c066000,0x9263384a89265b0393787671a388006b0380096c066000,0x24a9e407671a388006b0380096c066000,0x24916c0e67f8388006b0380096c066000,0x9263364a89265b0393787671c388006b0380096c066000,0x9263344a89265b0393787671e388006b0380096c066000,0x24a9e407671e388006b0380096c066000,0x24916c0e67fc388006b0380096c066000,0x9263304a89265b0393787671e388006b0380096c066000,0x24a9e407671c388006b0380096c066000,0x24916c0e67fa388006b0380096c066000],[0x2388006b0380096c066000,0xa747f89b004f2037001e068010,0x29b004f2037001e068010,0xa769109b004f2037001e068010,0xa7e9ba9b004f2037001e068010,0xaa63be9fa62769329b004f2037001e068010,0xaa43d89f9fa7493c9b004f2037001e068010,0xa707969b004f2037003c064010,0xa7079e9b004f2037003c064010,0xa707b49b004f2037003c064010,0xa707b89b004f2037003c064010,0x29b004f2037003c064010,0xa727ba9b004f2037003c064010,0xaa0f49f8dca707d09b004f2037003c064010,0xaa0fa9f8d72707d69b004f2037003c064010,0xaa0fe9f8d62707da9b004f2037003c064010],[0xa7eb329b004f2037003c064010,0xaa23109f8d5a727dc9b004f2037003c064010,0xaa03149f8d4a707f09b004f2037003c064010,0xaa03189f8cfa707f49b004f2037003c064010,0xaa231a9f8cf2727f69b004f2037003c064010,0xaa031c9f8cea707f89b004f2037003c064010,0xaa231e9f8ce2727fa9b004f2037003c064010,0xa78f49db6a707fe9b004ff035001e064010,0xa709169b004ff035001e064010,0xa7a3149d3527091c9b004ff035001e064010,0xa7a3189d342709309b004ff035001e064010,0xa749f09b004ff035001e064010,0xa7831a9d2fa729329b004ff035001e064010,0xa709389b004ff035001e064010,0xa7a31e9d3527093e9b004ff035001e064010,0xa7a3329d342709529b004ff035001e064010],[0xa74b129b004ff035001e064010,0xa783349d2fa729549b004ff035001e064010,0xa709589b004ff035001e064010,0xa7095c9b004ff035001e064010,0x29b004ff035001e064010,0xa7295e9b004ff035001e064010,0xa783369daf2709709b004ff035001e064010,0xa76b1c9b004ff035001e064010,0xa7a3389daea729729b004ff035001e064010,0x8e87fa38004a7037001e068010,0x8fa3d03c350e891238004a7037001e068010,0x8f09d638004a7037001e068010,0x8f83d63c2f8ea91838004a7037001e068010,0x8e893438004a7037001e068010,0x238004a7037001e068010,0x8ea93a38004a7037001e068010],[0x8f29f838004a7037001e068010,0x8fa3fa3cad0ea95438004a7037001e068010,0x8f83fe3cac0e895838004a7037001e068010,0x8e479838004a7037003c064010,0x8f6f63c0e78e47b038004a7037003c064010,0x8f6fc3c0e60e47b638004a7037003c064010,0x8f63103c0e50e47ba38004a7037003c064010,0x8f63123c0e48e47bc38004a7037003c064010,0x8f0b3e38004a7037003c064010,0x8f43123c0e48e67bc38004a7037003c064010,0x8e47d238004a7037003c064010,0x8e47d838004a7037003c064010,0x8e47dc38004a7037003c064010,0x8e47de38004a7037003c064010,0x238004a7037003c064010,0x8e67de38004a7037003c064010],[0x8f43303c8df8e47f238004a7037003c064010,0x8f43343c8de8e47f638004a7037003c064010,0x8f43363c8de0e47f838004a7037003c064010,0x8f2b7038004a7037003c064010,0x8f63363c8de0e67f838004a7037003c064010,0x8f43383c8dd8e47fa38004a7037003c064010,0x8f433a3c8dd0e47fc38004a7037003c064010,0x8f633a3c8dd0e67fc38004a7037003c064010,0x8f63383c8dd8e67fa38004a7037003c064010,0x8ecfc3ab68e491038004b6035001e064010,0x8ec3163ab68e491838004b6035001e064010,0x8e491e38004b6035001e064010,0x8ee31e3a358e493238004b6035001e064010,0x8ee3303a350e493438004b6035001e064010,0x8e89f838004b6035001e064010,0x8ec3303a350e693438004b6035001e064010],[0x8ec3303ab68e493a38004b6035001e064010,0x8e495038004b6035001e064010,0x8ee3383a358e495438004b6035001e064010,0x8ee33a3a350e495638004b6035001e064010,0x8e8b1a38004b6035001e064010,0x8ec33a3a350e695638004b6035001e064010,0x8e495a38004b6035001e064010,0x8ee3383a358e495e38004b6035001e064010,0x8ee33a3a350e497038004b6035001e064010,0x8e8b3438004b6035001e064010,0x8ec33a3a350e697038004b6035001e064010,0x8e497238004b6035001e064010,0x8e497438004b6035001e064010,0x238004b6035001e064010,0x8e697438004b6035001e064010,0x8ec3363ab50e497438004b6035001e064010],[0x8eab3838004b6035001e064010,0x8ee3363ab50e697438004b6035001e064010,0x8ee3343ab58e697238004b6035001e064010,0x8b482c0f50a4428b78787fc1c005e037001e068010,0x8b482c0f78a4428b78789141c005e037001e068010,0x8b43fa293c87891a1c005e037001e068010,0x22920a09f81c005e037001e068010,0x8b03fa283687a91e1c005e037001e068010,0x8b4a2c0fc0a6a283687a91e1c005e037001e068010,0x8b482c0fe0a4428b78789361c005e037001e068010,0x8b4514293c87893c1c005e037001e068010,0x22920a0b1a1c005e037001e068010,0x8b0514283687a9501c005e037001e068010,0x8b4a2c0fe8a6a283687a9501c005e037001e068010,0x8b4514293c8789561c005e037001e068010,0x22920a0b341c005e037001e068010],[0x8b0514283687a95a1c005e037001e068010,0x8b4a2c0fe8a6a283687a95a1c005e037001e068010,0x8a4b501c005e037001e068010,0x87a95e1c005e037001e068010,0x8b451029bd07a95e1c005e037001e068010,0x8a2b381c005e037001e068010,0x229a8a2b381c005e037001e068010,0x8b051028b687895e1c005e037001e068010,0x8b442c0fe0a4828b687895e1c005e037001e068010,0x8aea2a3e8a44288ee07479a1c005e037003c064010,0x8aea2a0c50a44288ee0747b21c005e037003c064010,0x8ae332290ef0747b81c005e037003c064010,0x8aea2a8c60a48280ed0747bc1c005e037003c064010,0x8aa332280ec8747be1c005e037003c064010,0x8ac82a8c60a6a280ec8747be1c005e037003c064010,0x229a8a0b701c005e037003c064010],[0x8aea2a0c78a44288ee0747d41c005e037003c064010,0x8ae33c290ef0747da1c005e037003c064010,0x8aea2a8cc8a48280ed0747de1c005e037003c064010,0x8aa33c280ec8747f01c005e037003c064010,0x8ac82a8cc8a6a280ec8747f01c005e037003c064010,0x229a8a0b921c005e037003c064010,0x8ae33c290ef0747f41c005e037003c064010,0x8aea2a8cc8a48280ed0747f81c005e037003c064010,0x8aa33c280ec8747fa1c005e037003c064010,0x8ac82a8cc8a6a280ec8747fa1c005e037003c064010,0x229a8a0b9c1c005e037003c064010,0x8ae338290ef0747fc1c005e037003c064010,0x8747fe1c005e037003c064010,0x8ac336298ef0747fe1c005e037003c064010,0x8a6bba1c005e037003c064010,0x8a8338288ec8747fe1c005e037003c064010],[0x8ac42a0c78a6a288ec8747fe1c005e037003c064010,0x229a8a2bb01c005e037003c064010,0x8a8336288ed0747fc1c005e037003c064010,0x8a2bb01c005e037003c064010,0x22920a2bb01c005e037003c064010,0x87c3121eb68749121c0046b035001e064010,0x87c31c1eb687491a1c0046b035001e064010,0x87c3301eb68749301c0046b035001e064010,0x8749341c0046b035001e064010,0x87e3321e360749361c0046b035001e064010,0x8789fe1c0046b035001e064010,0x87c3361eb687493c1c0046b035001e064010,0x87c33a1eb68749521c0046b035001e064010,0x8749561c0046b035001e064010,0x87e33c1e360749581c0046b035001e064010,0x878b301c0046b035001e064010],[0x87c33a1eb687495c1c0046b035001e064010,0x8749701c0046b035001e064010,0x87e33c1e360749721c0046b035001e064010,0x878b3a1c0046b035001e064010,0x8749741c0046b035001e064010,0x87e3381e360749761c0046b035001e064010,0x878b3e1c0046b035001e064010,0x8749761c0046b035001e064010,0x21c0046b035001e064010,0x87c3321eb68749741c0046b035001e064010,0x87ab3e1c0046b035001e064010,0x21b800f034009e066000,0x218487a137003c0e0010,0x15587a137000f4070010,0x1240b6071003c070010,0x5360096c06c010],[0x14f8aad360096c06c010,0x536009e4068010,0x14e877d36009e4068010,0x14ec7b136009e4068010,0x14ec7e536009e4068010,0x14e87e536009e4068010,0x14e5e93600a5c064010,0x14e5f53600a5c064010,0x14e5fd3600a5c064010,0x53600a5c064010,0x14e06213600a5c064010,0x14e46293600a5c064010,0x14e46313600a5c064010,0x14e06353600a5c064010,0x14e46393600a5c064010,0x14e063d3600a5c064010],[0x14e463d3600a5c064010,0x14e46653600a5c064010,0x14e06693600a5c064010,0x14e466d3600a5c064010,0x14e06713600a5c064010,0x470008f406c010,0x11e4b2870008f406c010,0x11e0b3c70008f406c010,0x11d47a0700096c068010,0x4700096c068010,0x11d07ac700096c068010,0x11d07e0700096c068010,0x11d47e8700096c068010,0x11d07f4700096c068010,0x11d47fc700096c068010,0x11cdec70009e4064010],[0x11cdf870009e4064010,0x11cc62070009e4064010,0x11cc62470009e4064010,0x470009e4064010,0x11c862470009e4064010,0x11cc62c70009e4064010,0x11cc63470009e4064010,0x11cc63870009e4064010,0x11c863870009e4064010,0x11cc63c70009e4064010,0x11cc66070009e4064010,0x11c866070009e4064010,0x11c863c70009e4064010,0x11cc66870009e4064010,0x11cc66c70009e4064010,0x11c866c70009e4064010],[0x11cc67070009e4064010,0x11cc67470009e4064010,0x11c867470009e4064010,0x11c867070009e4064010,0x11c866870009e4064010,0x4522144b603800bc06c010,0x1148b743800bc06c010,0x4524140b6c3800bc06c010,0x1140b6c3800bc06c010,0x4535140b6c3800bc06c010,0x1148ba83800bc06c010,0x4524140ba03800bc06c010,0x1140ba03800bc06c010,0x4535140ba03800bc06c010,0x1148bb83800bc06c010,0x43800bc06c010],[0x114cbbc3800bc06c010,0x1144ba83800bc06c010,0x4535144ba83800bc06c010,0x4524144ba83800bc06c010,0x1148bbc3800bc06c010,0x4524140bb43800bc06c010,0x1140bb43800bc06c010,0x4535140bb43800bc06c010,0x1148bec3800bc06c010,0x114cbf03800bc06c010,0x1144bbc3800bc06c010,0x4535144bbc3800bc06c010,0x4524144bbc3800bc06c010,0x114cbe83800bc06c010,0x1148be43800bc06c010,0x4522140bb43800bc06c010],[0x10f47a438008f4068010,0x10f47b038008f4068010,0x438008f4068010,0x10f07b838008f4068010,0x10f47e438008f4068010,0x10f07ec38008f4068010,0x10f07f438008f4068010,0x10f47f438008f4068010,0x10f47f838008f4068010,0x10f0a2038008f4068010,0x10f0a2838008f4068010,0x10f4a2838008f4068010,0x10f4a2038008f4068010,0x10f07f838008f4068010,0x10edf0380096c064010,0x10edfc380096c064010],[0x10ec624380096c064010,0x10ec628380096c064010,0x4380096c064010,0x10ec630380096c064010,0x10ec638380096c064010,0x10ec63c380096c064010,0x10ec660380096c064010,0x10ec664380096c064010,0x10ec66c380096c064010,0x10ec670380096c064010,0x10ec674380096c064010,0x10ec678380096c064010,0x43600bc06a000,0x436008f4066000,0x43400bc066000,0xa6c010],[0x8e0010,0x870010,0x86e000,0x86a000,0x866000,1]],
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def correctionIndices33 : List (List (List ℕ)) := [
[
[0x36db6dac6880000003]
],
[
[0xdf39ebc56a94982e5828406480800000034,0x177358b5250f314831040180f32,0x177358b5250f314831040181132,0xb5c6da6585d674c2ca2481c0001342,5376,0x56b5ad6b5ad6b50000005]
],
[
[0xffbb6cc76e94a84e58a9406080800000034,0x9b15eb5d992e549911e3436280800241043,0x3cb1c2f79d71b6996171851003c1542,0x709cb05e992a44688c901e18284003c1834,0x79685746b5a59585756554433222110004c2144,0xbcab9a8978675645342312017060504005c2b44,0x78acd09f1a2c476c94a03e58a8c007c3834,0x78d1624b74e5c376cd5a3344448008c4543],
[0xbd6ab525aa52a13a64a9118202000ac4952,0xfedcba987654321010c4b40,0x3cd2c91c50c1db4cb0bacaa80fc4b51,0xfedcba987654321011c4c40,0x5d54d13cd2c91c50c1db4cb00fc4c51,0xfedcba987654321012c4d40,0xfedcba98765432100fc4e40,0x1c50c1db4cb0bacaa89a48a00fc4e51],
[0xfedcba987654321010c4f40,0x3cd2c91c50c1db4cb0bacaa80fc4f51,0xfedcba987654321011c5040,0x10101010101010101010101b4b2b0ae0005071,20736,20736,0xa3468d1a3468d1a3468d10000007]
],
[
[0xa7c39baac459e8f258239184a140980802000000054,0x13e345890e14170dd72d486c90900501034,0x8c7b6a594837261504736353433221100501a44,0x19ef5db94e54170dd72d486c90900702734,0x7eedddccbbaa998877665544332211000743444,0x8d7c6b5a4938271605746454433221100904344,0x8a7969584736251403726252423221100b05144,0x7ddaab54a9d4a631077b194aa441988822000d45c54],
[0xbfbb9bacc5daa932883b998aa441988822001146854,0x8e7d6c5b4a39281706756554433221101707844,0x9fad95ca64f2591c863f0d458240d84812001948763,0xfedcba98765432102348e40,0x247143076d32c2eb2aa269222308e51,0xfedcba98765432102448f40,0xff779bd6717b148310402848f41,0xfedcba98765432102c49040],
[0x322e2a26221e1915110d090501dcd8d42309062,0x76d32c2eb2aa2692281e71a2309251,0xf38d30baa9a27985513491402349442,0x240dc4c15026cf4793c1dcec753a1cce47102309454,0xfae0d9c8b8a0978675655044332211012449c44,0xfbebdcccbcac9c8c7b6950403a2a100a2849c44,0xfbadb2baa9a279a5923081002c4a742,0x665e564e433d342c241c130a01d8d0c82a0a953],
[0x6ddd5cdc5bdb5a8a098908c847c74682a0ac53,0xf4eddccbbaa4998877665544332211002a4b344,0xf9f4b6390b7d025d0076b01588d30130560a2e4b745,0xfcebdac9b9a897867565544332211000324cb44,0x451e4d058240dc4c15026cf4391c15cac350310d754,0xf1c3467bf5e4467cd94253850600334de43,0x632e95499441dccc55228d0461200ec34190310e654,0xfae0d0c8b0a999807969584037271605344ec44],
[0xfedcba9876543210384f640,0x247143076d32c2eb2aa26922380f651,0xfedcba9876543210394f740,0xff779bd6717b148310403d4f741,0xfedcba9876543210414f840,0xaf569d19f365c98f161c17e10100454f861,0xfedcba9876543210504f940,0xfedcba9876543210544f940],
[0x121c28303bb66ad19b262c17ae5a4d0f961,0xfedcba98765432104e4fa40,0xfedcba9876543210524fa40,0xfedcba9876543210564fa40,0x325ca93223c68b121c28303bb66a4d0fa61,0xfedcba9876543210504fb40,0xfedcba9876543210544fb40,0x121c28303bb66ad19b262c17ae5a4d0fb61],
[0xfedcba98765432104e4fc40,0xfedcba9876543210524fc40,0xfedcba9876543210564fc40,0x325ca93223c68b121c28303bb66a4d0fc61,0xfedcba9876543210504fd40,0xfedcba9876543210544fd40,0x121c28303bb66ad19b262c17ae5a4d0fd61,0xfedcba98765432104e4fe40],
[0xfedcba9876543210524fe40,0xfedcba9876543210564fe40,0x4010040100401004010040100401006d6b52d2000fe91,65280,65280,65280,0xffffffffffffffffff0000008]
],
[
[0x873f6d95ca5cea531883bd92a641984802000000054,0x9e8d7c6b5a493827160574645342312003c0f44,0x9c8b7a6958473625140372625242312005c1e44,0x7f3b6b94c9dcaa33087bb98aa441988822000842b54,0xbfdb9bacc5daa932883b998aa441988822000c43a54,0x9e8d7c6b5a493827160574645342312011c4a44,0x9fa6d5714c4ed2a465083dce6154440cc22044001445964,0xdff6e775cc6edaa665885dd66154440cc22044001e46864],
[0xfcecdbcab9a8988776655443332211002c47844,0x2f271f170f06ddd3cbc4bcb3aaa299902bc8553,0xfbadb2baa9a27995513491402d48c42,0x4f463d342c241c130a01d8d0c8c0b8b02bc8e53,0xf9d3664b74e5c374c952232404002e49543,0x6f33578ab4d224f0672b11468230900761a02bc9954,0xfdecdbcab9a8968577665544332211002f4a844,0xfcecdbcab9a898877665544333221100334b644],
[0x2d12872280b81b6ba3c9e12e963a950a632032cc354,0xf9e9d9c8b7a797867564544433221100344cd44,0x4e22cf4692c11c6c250a00f65a2c9602e16032cd554,0xfdebdcc9bbaa99887766554433221100354e244,0xfdecdccbbaa998877766554433221100394f044,0xd02771a6cb61eef66aad16692389409e2e039cfe54,0xf9e9d9c8b7a6968675645342322211003a50944,0x2c9206e260a81367a3c9e0ae562a8d06632039d1354],
[0xffeeddccbbaa998877665544332211003b51d44,0xfaead9c8b8a8988877665544332110023f52b44,0xfbadb2baa9a27185103091414353442,0x6e32d76aa4ca20ee662b11468230900761a040d3654,0xf8e7d5c0b0a6968076665045342410034454044,0xfcecdbcab9a8988776655443332211004854944,0xaf55a9d459e4cc90411c8c854210d04812004c55663,0xf9d3664bb566c578cd5a336484805755c43],
[0x4d224f0672b11468230900761a0c8602e16055d6254,0xf6ead6c9baa6998877665544332211005856d44,0xf9f4b6390b7d3a5b0c75b2952883391840055c57345,0xaf6ac364cb2e4aa264881dc66154440cc22044006058764,0xfcecdbcab9a8988776655443332211006b59544,0x2e12c74290c01f6da5cae12e963a950a63206ada254,0xffeeddccbbaa998877665544332211006c5af44,0xfeeddccbbaaa99887766554433221100705bf44],
[0xfbead9c9b8a797867564544332211000745ce44,0xaf569d19f365c98f161c17ef4100785da61,0x8f8d1a18161412100e0c0a0806040200835db71,0xfedcba9876543210955dc40,0xfedcba9876543210995dc40,0xfedcba98765432109d5dc40,0x264478d1624385060776cd5a336494ddc61,0xfedcba9876543210975dd40],
[0xfedcba98765432109b5dd40,0xff758b525073148310409f5dd41,0xfedcba9876543210a35de40,0xfedcba9876543210a75de40,0xfedcba9876543210ab5de40,0x13110f0d0b0907050301dedcdad8d6d494dde71,0xff779bd2507314831040975df41,0xfedcba98765432109b5e040],
[0x601dcd8d4d0ccc8c4c0bcb8b4b0aca894de062,0xfbadb2baa9a0718510349141955e142,0xffbdf3beb9e371851030a182995e142,0xf9d3664b14244070c142030405839d5e143,0x260841dc66154450d02304801dc360d4340cc32094de564,0xf9e9d0c8b7a590807666504636201504975e944,0xfbe0dbcbb0aa9a80706b5b403b2b100a9b5e944,0xfcecd0c7b0a09880706959403a20100b9f5e944],
[0xff779bd6717b56931040a35f541,0xf7358b52507314831461a75f541,0xfbadb2baa9a279a59238a100ab5f542,0x2611078321588c36130500771b0d46833190a2df763,0xf9d3664b14e5c376cd5a03040402a55f943,0xfbd7460b1426c57ad56a53040400a95f943,0x781b79b4d66933190c4602f170b6d96bb55a2df963,0xfae2d9cab2a998877266554433221100a360144],
[0xf0efd0cebfa09e8d7c605b4a37201900a760344,0xf0733418bb0542410f703395e80371344010ab60345,0xfd7677197bb55a6b1479b494080341004011af60345,0xfaead9c8b7a694847565544333221100b361d44,0xfcebdacab0a99d8b7b6c5c4b3a2a1009b761f44,0x6404773ed0d4fa1f37e40c4183af75c0b5b62eb5d4cb0e1f65,0xf1c3464b95244376cd4223244480b163243,0xf9e0d0c0b8a898807767574036251505b563244],
[0xfae0d0c0b9a999807060584838201909b963244,0x26644c790d116023c3784e05a03375ec0d41a033564ab0e3265,0xf1df7e6bb4244470d56a03a54600b364243,0xf9e9d0c9b9a890807860594930291908b764244,0xfaead0c0b0a590807660574730201800bb64244,0xfedcba9876543210bf64c40,0xfedcba9876543210c364c40,0xfedcba9876543210c764c40],
[0x264478d1624385060776cd5a3364bee4c61,0xfedcba9876543210c164d40,0xfedcba9876543210c564d40,0xff758b52507314831040c964d41,0xfedcba9876543210cd64e40,0xfedcba9876543210d164e40,0xfedcba9876543210d564e40,0x8f8d8b89878583817f7d0a0806040200d964e71],
[0xfedcba9876543210eb64f40,0xfedcba9876543210ef64f40,0xfedcba9876543210f364f40,0x70503018a88868482807e7c7a787674e8e4f71,0xfedcba9876543210e9e5040,0xfedcba9876543210ede5040,0xfedcba9876543210f1e5040,0xfedcba9876543210f5e5040],
[0x1b19171513110f0d0b09070503018a88e8e5071,0xfedcba9876543210ec65140,0xfedcba9876543210f065140,0xfedcba9876543210f465140,0xf0d0b09070503018a88868482807e7ce8e5171,0xfedcba9876543210eae5240,0xfedcba9876543210eee5240,0xfedcba9876543210f2e5240],
[0x3018a88868482807e7c7a7876747270e8e5271,0xfedcba9876543210e965340,0xfedcba9876543210ed65340,0xfedcba9876543210f165340,0xfedcba9876543210f565340,0x171513110f0d0b09070503018a888684e8e5371,0xfedcba9876543210ebe5440,0xfedcba9876543210efe5440],
[0xfedcba9876543210f3e5440,0x200400801002007e87cef99f2be47c6f89f0be07be00254a1,152832,152832,152832,0x95655000000a]
]
]

private def n32Coefficients : List (List ℕ) := [
[17,0x90002400000004200011,0x20400000020401008011,0x24000900042011,1041,273,4195601,81,66641,16721,0x10000414551,0x1008010001404551]
]

private def n32PairRows : List (List ℕ) := [
[0,0,0x58001401,0,0x1601048200407030040a03,0x1403040240607030000803,0x580c0e01,0x1400030240005040000803,0x50040a01,0x50000801,0,0]
]

private def n33Coefficients : List (List ℕ) := [
[17,0x220000200000000000000000000012,0x4006400000000000011,0x1000800090000000011,0x40100000000040000000000000012,0x100810080000000011,0x40000060400000011,0x44000040000000000012,0x1001900000011,0x90002400000004200011,0x20400000020401008011,0x24000900042011,1041,0x2400000004200411,0x20401008411,0x2400020405208411],
[0x1080024000900042411,0x34008900042411,0x1082424000904242411,0x2434008904242411,0x1080024020d0104a411,0x34028d0104a411,0x1082424020d0524a411,0x2434028d0524a411,273,0x90000000000004200111,0x20401008020401008111,0xb0401008020405208111,0x900042111,0x90000000000904242111,0x20401008020d0104a111,0xb0401008020d0524a111],
[4195601,67110161,0x4006400000004000511,0x1008020401408511,0x1000000a0401408511,0x1008020405008511,0x4007408020405008511,0x40100010008041002002400202412,0x1000000a0405008511,0x41064000a0405008511,0x1080000000900442511,0x10008900442511,0x408000044000048400082042412,0x54000248400082042412,0x1080000000904042511,0x5086400000904042511],
[0x10008904042511,0x4006410008904042511,0x408000044000048402002042412,0x24080c2044000048402002042412,0x54000248402002042412,0x20000c2054000248402002042412,0x1081008020d0144a511,0x1000028d0144a511,0x10000000a0d0144a511,0x4010001000004120a400482242412,0x1004400124a400482242412,0x40000004400904a400482242412,0x1000005400924a400482242412,0x1081008020d0504a511,0x5087408020d0504a511,0x1000028d0504a511],
[0x4007400028d0504a511,0x10000000a0d0504a511,0x50064000a0d0504a511,0x4010001000004120a402402242412,0x421000d200004120a402402242412,0x1004400124a402402242412,0x20000d204400124a402402242412,0x40000004400904a402402242412,0x24000c204400904a402402242412,0x1000005400924a402402242412,0x20100c205400924a402402242412,81,0x90002400108004200051,0x20400000000001008051,0xb0402400108005208051,0x24000000042051],
[0x90002424108004242051,0x2040002400000104a051,0xb040242410800524a051,66641,0x2400108004210451,0x1002c00000004210451,16778321,0x40000060401000451,0x2400108005200451,0x1002c00000005200451,0x40100042000050200002440002092,0x42400168405200451,0x1042c00060405200451,0x1080024000000052451,0x34008000052451,0x1080025001900052451],
[0x35009900052451,0x1082424108004252451,0x80804a042000000002042442092,0x2434118004252451,0x1002c34008004252451,0x1082425109904252451,0x80804a042400018402042442092,0x1002c35009904252451,0x1080024000001042451,0x34008001042451,0x1000834080001042451,0x40100000052040200000402042092,0x10c0024060401042451,0x1080025001901042451,0x35009901042451,0x10c0025061d01042451],
[0x40035069d01042451,0x1082424108005242451,0x80804a042000000002442042092,0x40508042042050200002442042092,0x2434118005242451,0x1002c34008005242451,0x80005a052008000002442042092,0x40100042052050600002442042092,0x4050004a052040200002442042092,0x10c2424168405242451,0x80a04a042003002002442042092,0x1082425109905242451,0x80804a042400018402442042092,0x1002c35009905242451,0x10c2425169d05242451,0x80a04a04240301a402442042092],
[0x1042c35069d05242451,16721,0x90000000108004204151,0x91000800000004204151,0x2040100800000100c151,0x2044100806040100c151,0xb040100810800520c151,0xb140000800000520c151,0xb050000000800520c151,0xb044100816840520c151,0xb144000806040520c151,262481,0x1001900040151,0x90000000108004240151,0x91000800000004240151,0x210000000044010240002042000492],
[0x90000001109904240151,0x91000801001904240151,0x20401008000001048151,0x20441008060401048151,0x4008001004c000040000402200492,0x20401009001901048151,0x20441009061d01048151,0xb0401008108005248151,0xb1400008000005248151,0xb0500000008005248151,0xb0441008168405248151,0xb1440008060405248151,0x25008001004c010240002442200492,0x25048000004c000040002442200492,0x250090000044000240002442200492,0xb0401009109905248151],
[0xb1400009001905248151,0xb0441009169d05248151,0xb1440009061d05248151,0x10000414551,0x100004014551,0x4006400100004014551,0x1000800010004014551,0x5006c00010004014551,0x20200004040482492,0x1008010001404551,0x100000090001404551,0x41008070401404551,0x1400000f0401404551,0x1008100005004551,0x4007408100005004551,0x1000008010005004551],
[0x5006408010005004551,0x40100010008050000002400082492,0x40500000008040400002400082492,0x100000000005004551,0x4106400000005004551,0x1100800090005004551,0x5106c00090005004551,0x40110000000040000002400082492,0x421100c2000040000002400082492,0x41008160405004551,0x1040008070405004551,0x5046408070405004551,0x40102010008053002002400082492,0x40502000008043402002400082492,0x140000060405004551,0x11408000f0405004551],
[0x5146c000f0405004551,0x10008020200004440082492,0x400000008010000004440082492,0x24000c2008010000004440082492,0x10000000010200004440082492,0x12000000013202004440082492,0x20018000400000880282492,0x2020018003402000880282492,0x1201000800b402000880282492,0x20018010000002800282492,0x400010018000400002800282492,0x24000d2018000400002800282492,0x2020018013002002800282492,0x402010018003402002800282492,0x24020d2018003402002800282492,0x12010008003002002800282492],
[0x41200000800b402002800282492,0x24120c200800b402002800282492,0x20018020200004840282492,0x400010018010000004840282492,0x24000d2018010000004840282492,0x10010008010200004840282492,0x12010008013202004840282492,0x412000008003002004840282492,0x24120c2008003002004840282492,0x1080000010000450551,0x10000000450551,0x408000044000440000082402492,0x54000040000082402492,0x1080001011900450551,0x11001900450551,0x408000044400458400082402492],
[0x54400058400082402492,0x1080000100004050551,0x5086400100004050551,0x808008000000400002002402492,0x28080ca000000400002002402492,0x10108004050551,0x1000810000004050551,0x5006c10000004050551,0x408000044010040002002402492,0x24080c2044010040002002402492,0x808008044000440002002402492,0x28080ca044000440002002402492,0x54010240002002402492,0x20000c2054010240002002402492,0x400008054000040002002402492,0x24000ca054000040002002402492],
[0x1080001101904050551,0x808008000400418402002402492,0x28080ca000400418402002402492,0x11109904050551,0x1000811001904050551,0x5006c11001904050551,0x408000044410058402002402492,0x808008044400458402002402492,0x28080ca044400458402002402492,0x400008054400058402002402492,0x24000ca054400058402002402492,0x408000000020200004042402492,0x808008000010000004042402492,0x28080ca000010000004042402492,0x408000044020240004042402492,0x408000044420258404042402492],
[0x1081008010001440551,0x1000000001440551,0x1000000090001440551,0x40100010000040000000482002492,0x10c1008070401440551,0x41000060401440551,0x10400000f0401440551,0x40102010000043002000482002492,0x40801004c000440000482002492,0x10044000040000482002492,0x400000044008440000482002492,0x40100010044040040000482002492,0x10000054008040000482002492,0x410008054018440000482002492,0x40110000054048040000482002492,0x40200004400b442000482002492],
[0x1081009011901440551,0x1001001901440551,0x1000001091901440551,0x40100010000440018400482002492,0x10c1009071d01440551,0x10400010f1d01440551,0x4010201000044301a400482002492,0x40801004c400458400482002492,0x10044400058400482002492,0x10000054408058400482002492,0x201004440305a400482002492,0x40200004440b45a400482002492,0x1200005440b05a400482002492,0x1081008100005040551,0x808000008000400002402002492,0x28080c2008000400002402002492],
[0x40508010008050000002402002492,0x40908000008040400002402002492,0x1000000000005040551,0x5006400000005040551,0x40500000000040000002402002492,0x10c1008160405040551,0x1040000060405040551,0x5046400060405040551,0x40502000000043002002402002492,0x425020c2000043002002402002492,0x40801004c010040002402002492,0x1081009101905040551,0x808000008400418402402002492,0x28080c2008400418402402002492,0x40801004c410058402402002492,0x80800004c400458402402002492],
[0x28080c204c400458402402002492,0x10044410258402402002492,0x400000044400058402402002492,0x24000c2044400058402402002492,0x408010008020200004442002492,0x808000008010000004442002492,0x28080c2008010000004442002492,0x40801004c020240004442002492,0x408010008420218404442002492,0x808000008410018404442002492,0x28080c2008410018404442002492,0x400000044410258404442002492,0x24000c2044410258404442002492,0x408020018000400000882202492,0x20008000000000882202492,0x40a020018003402000882202492],
[0x2020008003002000882202492,0x40201000800b402000882202492,0x1201000000b002000882202492,0x408020018400418400882202492,0x40a02001840341a400882202492,0x40201000840b41a400882202492,0x40802005c400458400882202492,0x2004c400058400882202492,0x202004c40305a400882202492,0x40201004c40b45a400882202492,0x1201004440b05a400882202492,0x408020018010000002802202492,0x808010018000400002802202492,0x28080d2018000400002802202492,0x400010008000000002802202492,0x24000d2008000000002802202492],
[0x402010008003002002802202492,0x24020d2008003002002802202492,0x80200000800b402002802202492,0x28020c200800b402002802202492,0x41200000000b002002802202492,0x24120c200000b002002802202492,0x408020018410018402802202492,0x40201000840301a402802202492,0x2004c410258402802202492,0x1201004440325a402802202492,0x818000000000400000084442492,0x408000010000000000084442492,0x818000000400418400084442492,0x408000010400018400084442492,0x808008010408418400084442492,0x20400218400084442492],
[0x400008020408018400084442492,0x408000054400058400084442492,0x818000000010000002004442492,0xc18008000000400002004442492,0x2c180ca000000400002004442492,0x408000010010200002004442492,0x808008010000000002004442492,0x28080ca010000000002004442492,0x818000000410018402004442492,0xc18008000400418402004442492,0x2c180ca000400418402004442492,0x408000010410218402004442492,0x808008010400018402004442492,0x28080ca010400018402004442492,0xc08018010408418402004442492,0x2c080da010408418402004442492],
[0x400008020400218402004442492,0x24000ca020400218402004442492,0x800018020408018402004442492,0x28000da020408018402004442492,0x808008054400058402004442492,0x28080ca054400058402004442492,0x818010008000400000484042492,0x408010000000000000484042492,0x808000000008400000484042492,0x40508010000040000000484042492,0x400000010008000000484042492,0x40a010000003002000484042492,0x4050a010000043002000484042492,0x818010008400418400484042492,0x408010000400018400484042492,0x808000000408418400484042492],
[0x40508010000440018400484042492,0x10010400218400484042492,0x400000010408018400484042492,0x40a01000040301a400484042492,0x80a00000040b41a400484042492,0x201001040321a400484042492,0x40200001040b01a400484042492,0x4010201001044321a400484042492,0x4050200001044b01a400484042492,0x408010044400058400484042492,0x818010008010000002404042492,0xc18000008000400002404042492,0x2c180c2008000400002404042492,0x808000000000000002404042492,0x28080c2000000000002404042492,0x818010008410018402404042492],
[0xc18000008400418402404042492,0x2c180c2008400418402404042492,0x808000000400018402404042492,0x28080c2000400018402404042492,0x818020018000400000884242492,0x408020008000000000884242492,0x40a020008003002000884242492,0x80a01000800b402000884242492,0x40201000000b002000884242492,0x818020018400418400884242492,0x408020008400018400884242492,0x40a02000840301a400884242492,0x80a01000840b41a400884242492,0x40201000040b01a400884242492]
]

private def n33PairRows : List (List ℕ) := [
[0,0,0x84000a8050007a002a70a4906a002a66a0005e14485522885280000000004825243aaa943401122e48082509501d40a000000000000000000000000000000012055409402a008244000000000001930064b2200c8638018dc60031775005d2e600b95c40170b7802dd6d005b2d400b4d9c0166b2002c75500552a600a95440150a78029d4d0053278009dce801399b0026b33004ca600097cb4012c9480251270049a46009147c011e7e801f8fa003e5f0007bbd400f479001e2ef003b9da00763ac00ea74801d0e700399c80071b8800e16c001aed40034da2006833800cd6580194c30030980005faec00ba5c0016eb6002d5680059ac000af570015aa7002994a00521280049240008e46001148800219080041200007e3e000f46a001a0cc003218800602f000b85200140980025110004244,0x17421015e12a94d020d34e49126800d1824050c0449012004f49008e44888d42124b8cc98b00110a248088948687580c8625204508910352ac82408a81824400c01840212000000000000000000033800cde5c0196c80031f8b0062b1000c3e180185c2003078200606fe00bf5e00177b9802e372005c2de00b6db8016cb6002d769005a2cc00b2d8c0162b0002bf5e00576a600a8d480150a60029749005228200a04e401389a8026932004c65e00974b0012b90802411e0047636008d448011186802190a004260c0082c0801017e001f6f7003d9e80079bc400f077801daee003b1d60074ba800e873001cae400389c60070b5c00d669801a4d00033d9a006632800c96100182bf002f97a005e2e800b95b00168b5002cd640058ac000ae578015aa7002954c005228800a1500013e9d0027136004d260009748801208e00235140044a1c008641801047f001f8f8003d9e800793c000ee76001d4ea003a1c8007135000d26600194c8003198800612e000b65900160aa002a1200046238008a420010082001f8ec003a1c0006e5f,0x3300602ec9800000000000000000000000002a00cc24e0261c3666000000000000000000000000140e7911e0000000000000000c00760a0600080300050007028180000060000000000000c40030d87006170003bfe00017ebe002f77901de2f200bbca40127940024d240148e480091484051f908023d20004762c038ac4c071289802230e01c361c008642c070a85802130701c1a0e0082c0c07028180202bd012ed7a005d2f000b95c00d6cb701ad570005a2dc00b35900960b2002bd6202572c400ad3c00cec78001d4ee003a1cc067239800e26b019a8d6003496806592d000b044019088603209100040218007e39018e072001b89c0426138004a35,0x951ad38e9c1987e3c07cff1c74740f6b3b5368a00163c0235aed91540f114e01c7460f1e40aa0c3a7086323e072dea002931802700c020d80e19a16617a0001301e00c6c4c04d4e8000055000000ce80f399d0066f3403cce600797cc0032d9501e532603c8e480790c90031f8e01e331a03c5e34018ac300f09860060f0404c0608077fc1002fd7f005f6f404bcde80778bd002ef78005dae603b7dc8076eb9802db72005b2e000b5dbc016ab7002d36c005a2ce03b25980763b3002c56001d7ac000aed78015cad80eb55501d4ea803a95540151aa002a14f01d369c03a6538014ba500e934a005228e03a35140144a100e83420050282009fcf8073d9980e613201cbe64009749801259200e43240048246038fc88071e910023b1c01c6e38008d46401188c00e2f1500452240088438010b86802150c0042614008441801048100200fa01be1f2037bbe400f67a80de4f401bc5e800783bc06eb7700dd4ef003a5dc007439c06e47300dc6e700389cc0070b8006df6f00dbadc01b6db4036cb5406d36a801a4d100339a00066b3c00cc640018ec401b09880060afc08bd5f01178c0002ed7e005d2f800b95b80d64b7002c56c00582d400af5a0015cb3002b5580055aa800a94f00d3a9e0027132034c26400974400d0e880021900033fa00007e3e80cf87d001ecf000399d800723a800e270019bcdc03369a800683380ccc6700194c8033119000613000cbe5e019749403241240647250008c490011484001f104003d1e00c763c000e870001b0d406331a00c6431018bc6003170b4062c1580c54280209c5200130a00025120004617018582a030a04c06120880c209d,0x9408408e000e838f000000000000007b811076c00070003864461a58481e0000000000005600404c1ca03e01de354c022907482003a01070dc08ca00000e800000000000000000000000000000019b0066b2c00cae180182c28030383026030800bfe0c017ebd816f57c005e6f603bc5ec0177a88029f500053a9000a3d100143a00027d3f004f650009249c01239300245250047638008cc6801188b00227150044a28008843c0b0d8780215070040e0c008141401018200200d6003559c0065b3400ca6600192c7003198a00622f808b7600016cbf002d57c0059af400b25e00162bb002c1740057ae400ad5600154ab002a5440050284009f4d015329b0026134004ba58009549801248902a21140043a240086428010880001f4fe003e1f8007b3d014ec79029d4f204399e800723c800e270001b8de00369b00a6a36000d05b02168b8002c96c00582b800ac4c,0x134001527003113c005098000fc00e0f400c0e4e080c481fca8037c8c60dc7003f8619800000000000000000000443e303d800000000000000000000028007c120e0c0330000000000000031205c16240980c480eff89005faea05b9dd00b72ba80edf7401dbaea00b6dd0016cb0816c16101d7ac200aed240145a301a89460050e6e039acdc0134980025b2f004b25c0095ca80d25950023b1a0245a36008ac5c0d148c012271801c4a300088c5c01108581a0f0f0041a10068242c0103850020509004061000803f806fc7f001f6fa003d5f2007a3e000f27b801e2f6003c1de0073bb800e676001caeb00391d40071ba400e274001c2e000379be006eb7000da6d801b29d0326d38064d27800994e801309c0025d280649a5000924780d1c8f002348c04221140843240008447001048c0020114003f1d010723b000e074001b8d400311a0006033000bc6400170b4002b16000544f,0xbe03e0b4f800a63f809a01f89418029010048541e08208007dc0005fffbe5c800045bbf43c3c000000000000000000002a7b3823d000140ecc043e2c00c0000000000000000000000000000000019d006633800cbe6c0196cd0032b99006532600c7648018dc880319900062f1e00c560c097cc1802f782005eb0000bcdfc0178bf002ef7d005dada00b3db00166b5802cb6a00592d200b1da00162ae802b75c0056aae00a8558014ba28028344004fe86009ece00f379d0026d39004d670009a4b8012a968023f2c0047a56008ec6c010f8c8121d1901c36320086460090b8c00e1518004262e008445801078a8020d1400412260081c48010288802031000401fe007f3e800ef7c801dcf303bb1f00075bdc00ea7b001d0f50039de800733cc00e579001c8f10038de00070b8000dc6f801b6de00369ba006ca800e9d4f81d38a20026d42004d28000984f8012e9503a512c0049a5400924801d1e9100239200046a30008b3f800f47e001e4fa043c1f406763e800ea7c001c8f600389bc006c37010d66e019a8dc00349b4006833800c86600188ca0030980005e2f800ba64,0x6160c05f000359fc005600075360025208004e21814a00a300000048000341fe003c83c0000000363e0831007c2c18322b000122ff011be0ca18a800111fc00a3c19025533005000c9806fd9100df71c01bbe300376ba806c37300d82e201afdbc035eb6806bb6a00d72ce01add90035aaa806855300d06a201a053c033ea68067b3c00cc6740195cd8031d99806313000c5e5a01884a40307938060b2300c063e01803f402e17d005c0f800b7dea016f3c802dd77805b8eb00b6dce016d39002d96c0059ed400b25a2016433802c7658058cc300ab58001562ec02ab5b00554b000aa54e0151a880496500092a9d01251360249a60049248809188e0122d140242a1c0484418090280009c0fe01379f4026e3e004da7a009b0f001359d8026a3a804d272009a0ce0130198025f32004bc6200974b8012b96402562a804a65201944a00327938064d2600c964a008f090011d918023a220047242008e080011b8f802361a8045a33008b06201158bc022a1480448260088c44011007c041e0e808381b0106832020c05c02150b00428130084424010803c020e068041865,0xc8c180c40006b9f800000000b60004b01018a5c302a000060000009401b687fc0080001c7e00026d47f068000659f01c0000004801fe3bc07235300028007e17f80e06661e0064019d025fb3804bee600977cb812ed8803d871005b061c0b5fc400ebd88005770804ae5f00b5bbe00eb559024c6ae0495d540923aa01245530247ea4048f540091da501231490245e8a04885080901a0812012902b9e5005734a406e49400dc7280038638047046c08df8b015bd1601b761c066e43c08db83815b50701b65b00461b5c08c26b01182d1022c1a00457b3c08ad6401152c5022a1800453afc08a65c0194abe02291580451a880a9150815209e0323d3605472680a8d4b015189302a2d140541a240a824281502800219cfe04331f808653c018c8770318cf404311e4086138010c06f0217cd6062f1b0085d2e010aa5b02150ae04299480c50288189e4e031309a06259280835248106848020cc8e04191100a31218146044018bc8603170f0082d1d8105839028ac7203150a40822140104224020803e050e8780a1c0d814321a028602e040985808120a8102214020401e0406838080c050241268,0x4c00024b200000000049c0004500a30000004000da3e06003783cc3600012bbef80000002107fe0000000000001817f81478000000000a03ff060f0000f600ce81e839a03cf726078fe480f1ec381e0f8503c17020780e240100b881dcf7003b9aea00725d000e3b581dc35f03b6ac2006cd6400cfac001934a00322900063d1c00c69e001873b0030a6600584c800af988015b1c002b2340055c6400aa8c00152fa0029df200533b410a57981d48e00028d4407452840e894f02110a003a1d3e07432580e854a81d089103a0d2007412300e8140000b87704168fa002c9d0105838000ae6e00158ce002a98c105430000a65204138a20826940104c27820964a000a49200141140827230004c45000947800120e800231a8004434000845a001007c0e1b0f01c341d0386438070c05c000f0a8001c130003422000602c140a05824124d,0x3400de17fffc0000000000001400020f300000000000000006aa00001c01570025aac054ad400093a7001253902a467005484dc0a8f9a8151d3402a36560546488008b6b80114d600225aa054435406876a8010ccf0021592054231006836200104b300204e200281a0004f2c00098560012c7a000f0b8001c12800342100060200005838000a068001220,0x9d015193602a2db00042b500a846181502720013cb20025848000b078001409,0xab81519540022dae0541b580a826781502410007050000c050000b078001209,0x3600a810b0001602],
[0xac00d093b01a0e7600414c800813d800986d0012c64000c050000a090001209,0xac8010b5802a12760541cc40a813700096450006868000c054000a098001209,0x27803409f0004b0b0001403,0x27805409f4004b0b8001403,0x2b2034091c00180b0001203,0x2b2054092400180b8001203,0,0,0x1480008e7afb89d97c07bc0000000000000003807f807f006140070c1800df81001bafc0036dec006cbd000d577001a2e00033db00066b5800cb6502992cc00315940061af800c15d0017eb6002ec98005c91000b3050015e02002b398005572800a8da0014d2e0027248004d46800988b0012c7e000b8f400161b8002a36000506000098b8001215800222a000404a000788c000e108001a2000030380005868000a0c800122a,0x17000982d8012fd98025d93004af2200959cc0129a60004d47000963f008547a010a0c0021117004202500838420106074000b0d8001410,0x18700182f8002eca0005583800a69a0013126002590c00131c800222700034460406078000b0d800120c,0x94004a69b0012c86010889c020c0f8001605,0x6140057c0800ad7000156be00298fc000f1b8001c3000034560006078000a0e800120a,0x1700094c7e01070c0020c0f8001404,0x1870014c8600068e4000c0f8001204,0x218041801],
[0x19500146ee0027cf8004d2c06099010012c54000588c000a108001208,0x31a0027d38004d9a01499220012c5c0005894000a0c8301207,0x638004fa78009b230012c5e0005898000a0c0341206,0x1960013e8000258d8000b128001204,0x1980013e8400258e0000b140001204,0x2a000258f4000b0d8301203,0x2a200258f8000b0d0341203,0x540084b1e8101602,0x2a80025904000b0c8381203,0x2aa0025908000b0c03c1203,0x19a00136fc00258d8000a170001204,0x30200258dc000a180001203,0xcd01c9b1d059331200258d80e0a190001205,0x13e059370207258e8000a1a0001204,0x32400258f4000a0e8301203,0x32600258f8000a0e0341203],
[0x1f8001401,0x200001401,0x32407258f40e0a0c8401203,0x32607258f80e0a0c0481203,0x2440b25914000a0c8441203,0x2460b25918000a0c04c1203,0x66c004b1e8001202,0x1f8001201,0x674004b208001202,0x218001201,0x500164b228001202,0x6740e4b238001202,0x508164b248001202,0xf8301201,0xf0341201,0],
[0,0xe8381201,0xe03c1201,0,0,0xd8441201,0xd04c1201,0xc8501201,0xc0581201,0xc8541201,0xc05c1201,0x4e3ffe2ffffe0ffffe01fc010c000f214001dc24003a818007302000e202001bc000036768006aec000d1d20019ba000327280862e5000c1c40017b84002e6e0005adb000b1b40015b64002a5a00052b3000a1620013ab80026568004aaa00091520011a9400225200042a3000812e000fa48001e468003a8b000710c000da10001a41000328100060e8000b9c40016348002a6800050c6000998400122f000225d00040b00007958000e2a0001a53000309e0005934000a260001234,0x1d20116388022a5a00448ae0088d4a011025c041e4680838860106904020c1c4021430804205800838a80106140000b27000140f,0x21c0016c2c062c818145703018a97000112dc00215501040990007524050e22000194201430770004ce600091ac001134010205a00034ac0406144000b270001213,0x2e002204c808388801060e60108168020c290001606,0x218001242400237680044ec00085b80010270001b4a000348f0006516070c1d0000f348001c6300034bc0006144000a28000120f],
[0x3b402204e008348f01060e8010718c020c290001406,0x43800204f000329402860ee00069ac000c290001206,0x27804183b8041802,0x268000fc74001e7d8003ae10007182000dab4001a5400032a400060ba0005958000a2a000120b,0x4d0041e7d80838c10106950020c184000b2c0001406,0x9b0003cfd0007186000d188000b2c8001405,0xa70003d2200071aa000db240a1a6200032b300060d00005934180a2c0001209,0xa80003d2600071ac000db3c001a6280032be00060d8000592c1c0a2d8001209,0xd50106988020c1c4000b270301404,0xd40286986050c1c8000b268341404,0x398001601,0xd6010698a020c1e4000b260381404,0x1b0000d1e8000b2583c1403,0x4dc001b9500034fe00065d0000c1a0000a308001206,0x1d8000c1a4000a318001203,0xff00065ec000c1b4000a328001204],
[0x304161b9880034a805865e6070c1b8000a318201206,0x26e020d3f80418388001403,0x26c070d3f40e18390001403,0x3a0001401,0x3a8001401,0x3fc04183d8001402,0x3e0001401,0x4f0001a3e8001402,0x940606a54050c144180a388001204,0x3a0001201,0x3a8001201,0x3b8001201,0x1500386a4c070c13c1c0a3c8001204,0x264000c134200a3d8001203,0x1580286a62050c134220a3a0201204,0x12c280a3f0001202],
[0x2b2000d12c2a0a2d82c1203,0x290301401,0x288341401,0,0,0,0,0,0,0x280381401,0x2783c1401,0x270401401,0x268481401,0x2684c1401,0x260501401,0x258581401],
[0x2585c1401,0xb0180bc740016808002b0000051ca0009b8400126d00022d9000415a0007aa4000e520001aa300031160005a10000a41000120f,0x47402147080420ad00839480106234000b430001406,0x122008563c010a39802117180420af008394c0106238000b438001408,0x5a0c04e40000940c00118001020b100035520406248000b430001208,0x15034138380022bc0003556040624c000b448001206,0x24001082c4020c4b8001603,0x124008464201082c8020c4c0001604,0x2dc020c4c8001602,0x2f0020c4d0001602,0x2500108af4020c4d8001603,0x690c056ee000a18c3013b2800245e0c046b60008404000e728001ada000309e1805a48000a46800120c,0x18100056fc000a1503813b5800255f00046ba0008444000e798001ade00030961c05a54000a48000120c,0x16500841ca0106140300b4b8001404,0x2f064236600841cc010613c320b4c0001405,0x3b0020c4e0001402],
[0x16b00841e60106130380b4f8001404,0xb8004236c00841e8010612c3a0b500001405,0x35860237900042060006144300b4b8001205,0x5e0d0460e000613c340b4d0001204,0x42c000c4e0001202,0xc0810238000042260006134380b4f8001205,0x187000462c000612c3c0b508001204,0x290601601,0x288641601,0,0x280681601,0x2786c1601,0,0,0,0x270701601],
[0x268741601,0x260781601,0x2587c1601,0x1b20005aa4000a520001203,0x1c20005ab4000a540001203,0x1c40005ab8000a540081203,0x1c60005abc000a5400c1203,0x1c80005ac0000a0c1541203,0x3ec000b608001402,0x2000005b18000a568001203,0x408000b598001202,0x2080005b1c000a5c8001203,0x20c0005b20000a5f0001203,0x23a0005b24000a608001203,0x608081201,0x23c0005b28000a610001203],
[0x23e0005b2c000a618001203,0x900001601,0x908001601,0x620001201,0x620081201,0x6200c1201,0x618141201,0x620101201,0xc1681201,0x24a0005b30000a608181203,0x23c0605b34000a610181203,0x23e0605b38000a618181203,0x900181601,0x908181601,0x24c0005b3c000a628001203,0x24c0305b40000a6280c1203],
[0x24e0305b44000a0c1701203,0x4d0000b690001402,0x4d4000b698001402,0x4d8000b6a0001402,0x6a8001401,0x6b0001401,0x4f4000b648001202,0x4fc000b660001202,0x504000b678001202,0x52c000b690001202,0x530000b698001202,0x534000b6a0001202,0x52c0c0b690181202,0x5300c0b698181202,0x5340c0b6a0181202,0x540000b6b0001202],
[0x548000b6b8001202,0x54c000b6c0001202,0,0,0,0,0x260941601,0,0,0x2b40005c00000a708001203,0x2b60005c04000a728001203,0x420000a740001202,0x424000a760001202,0x2b80005c40000a780001203,0x2ba0005c44000a798001203,0x2b80705c5c000a7b0001203],
[0x2c20005c60000a7981c1203,0x2c40005c74000a7d8001203,0x7d8081201,0x2c60005c78000a7e0001203,0x2c80005c7c000a7e8001203,0xb28001601,0x598000b910001402,0x59c000b918001402,0x7f0001201,0x7f0081201,0x7f00c1201,0x7e81c1201,0xc9781201,0xc18c1201,0x7f0141201,0xc1901201],
[0x2d00005cac000a7d8201203,0x2d20005cb0000a7e0201203,0x2d40005cb4000a7e8201203,0xb58001601,0xb60001601,0xb68001601,0x2d00705cb8000a7f8001203,0x2d20705cbc000a7f80c1203,0x2d40705cc0000a0c1981203,0x2e80005cc8000a7f8141203,0x2ea0005ccc000a0c19c1203,0x9a0001401,0x9a8001401,0x9b0001401,0x9b8001401,0x9c01c1401],
[0x2ec0005cf4000a8e8001203,0x2ee0005cf8000a2c0601203,0x5e0000b910001202,0xbc8001601,0x2ec0605cfc000a928001203,0x2f60005d00000a2d8601203,0x2f60305d04000a930001203,0x2f80005d00080a2a0681203,0x950001201,0xd1781201,0x950141201,0,0xc1a41201,0xc1a81201,0xc1ac1201,0x9301c1201],
[0x2fa0005d0c000a958001203,0xbf0001601,0xbf8001601,0xc00001601,0x2fa0605d10000a928201203,0x3080005d14000a930201203,0xc18101601,0x2fa0705d18000a970001203,0x3120005d1c000a988001203,0x988141201,0x3120605d20000a988181203,0x3080705d24000a0c1bc1203,0x30c0705d28000a0c1c01203,0x3140005d2c000a9a0001203,0x3160005d30000a9a8001203,0x3180005d34000a9b0001203],
[0,0,0x31a0005d38000a9a0141203,0x31c0005d3c000a260881203,0,0xa58181401,0xa80001401,0xa88001401,0xa80101401,0xa88101401,0xa581c1401,0x31e0005d58000a9c0001203,0x640000b9c8001202,0x644000b9d0001202,0x63c0e0b9c01c1202,0x6400e0b9c81c1202],
[0x6440e0b9d01c1202,0x23a0b05d60000a6082c1203,0x6480e0b9d8001202,0x64c0e0b9e0001202,0,0,0,0,0,0,0,0x260c81601,0x260cc1601,0x650000ba58001202,0x654000b270801202,0x6500c0ba58181202],
[0x658000b2608c1202,0x65c000ba80001202,0x660000b260901202,0x664000bab0001202,0x6640c0bab0181202,0x670000bab8001202,0x6640e0bab01c1202,0x6680e0bac0001202,0x66c0e0bac0181202,0x6700e0bab81c1202,0x6740e0bac8001202,0x5b481201,0x5b4c1201,0x5b501201,0x270841201,0x270881201],
[0x260941201,0x260981201,0x5b5c1201,0x5b601201,0x260a01201,0x260a41201,0,0,0x270b01601,0x260ec1601,0x5d8000ab10001202,0x5dc000ab28001202,0x5f4000ab40001202,0x5f8000ab58001202,0x5fc000ab60001202,0x604000a2a0701202],
[0x608000ab80001202,0x624000ab581c1202,0xc50001401,0xc58001401,0xc60001401,0,0xc68001401,0xc70001401,0xc78001401,0xc80001401,0xc88001401,0,0xc90001401,0xc98001401,0xc900c1401,0xc980c1401],
[0x258c01401,0x258c41401,0xc90141401,0xc98141401,0xc901c1401,0xc981c1401,0x650000ac50001202,0x654000a280801202,0,0,0,0xcb0001401,0xcb0101401,0x664000ac78001202,0x668000a260a81202,0xcd00c1401],
[0,0x268ac1401,0xcd0141401,0xcd8001401,0xce0001401,0x258dc1401,0xce8001401,0x258e41401,0xce8101401,0xcd01c1401,0x5cd01201,0x5cd41201,0x5cd81201,0x280841201,0x280881201,0x5ce01201],
[0x5ce41201,0x5ce81201,0x260b81201,0x260bc1201,0x5d2c1201,0x290801201,0x2808c1201,0x5d401201,0x280901201,0x5d581201,0x270a81201,0x260d81201,0x5d5c1201,0x260e01201],
]

private def boundedPcWord (words : Array PcWord) (i : ℕ) : PcWord :=
  words[i % 512]?.getD []

private theorem boundedPcWord33 (i : ℕ) : boundedPcWord wordsN33 i = wordAt33 (i % 512) :=
  pcWordAt33 _

private def boundedWord (d : ℕ) (words : Array PcWord) (i : ℕ) : FreeNilpotent 3 d :=
  evalPcWord d (boundedPcWord words i)

private theorem boundedWord_mod (d : ℕ) (words : Array PcWord) (i : ℕ) :
    boundedWord d words (i % 512) = boundedWord d words i := by
  rw [boundedWord, boundedPcWord, Nat.mod_mod]
  rfl

private abbrev pi32 := freeNilpotentProjection 3 (Nat.le_succ 1)
private abbrev pi33 := freeNilpotentProjection 3 (Nat.le_succ 2)

private def rawCorrection32 (n j : ℕ) : List SparseTerm :=
  sparseColumnAt ([n32Terms1Blocks, n32Terms2Blocks, n32Terms3Blocks,
    n32Terms4Blocks, n32Terms5Blocks][n]?.getD []) j

-- Each block stores the correction indices and row offsets as separate deltas.
private def correctionIndex33 (n j : ℕ) : ℕ × ℕ :=
  let region := ((correctionIndices33[n]?.getD [])[j / 128]?).getD []
  let block := (region[j / 16 % 8]?).getD 0
  let width := block &&& 15
  let extra := (block >>> 4) &&& 15
  let field := packedDigit (width + extra) (block >>> 28) (j % 16)
  (((block >>> 8) &&& 1023) + (field &&& ((1 <<< width) - 1)),
    ((block >>> 18) &&& 1023) + (field >>> width))

private def rawCorrection33 (n j : ℕ) : List SparseTerm :=
  let (index, offset) := correctionIndex33 n j
  let data := tableBlock 1 (relativeCorrections33[n]?.getD []) index
  unpackColumnAux 250 offset data

private def axes32 (i : Fin 3) : ℕ := 3 - i.val
private def axes33 (i : Fin 8) : ℕ := 8 - i.val

private theorem word32_zero : boundedWord 2 wordsN32 0 = 1 := rfl
set_option maxRecDepth 12000 in
private theorem word33_zero : boundedWord 3 wordsN33 0 = 1 := by
  rw [boundedWord, boundedPcWord33]
  rfl

private theorem word32_axis (a : Fin 3) :
    boundedWord 2 wordsN32 (axes32 a) = (kernel21Lattice (Multiplicative.ofAdd (Pi.single a 1)) :
      FreeNilpotent 3 2) := by
  rw [kernel21Lattice_generator, kernel21Generator_val_index]
  have ha : boundedPcWord wordsN32 (axes32 a) = [(⟨a.val + 3, by omega⟩, 1)] := by
    fin_cases a <;> decide +kernel
  simp only [boundedWord, ha, evalPcWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, zpow_one]

private theorem word33_axis (a : Fin 8) :
    boundedWord 3 wordsN33 (axes33 a) = (kernel32Lattice (Multiplicative.ofAdd (Pi.single a 1)) :
      FreeNilpotent 3 3) := by
  rw [kernel32Lattice_generator, kernel32Generator_val_index]
  have ha : boundedPcWord wordsN33 (axes33 a) = [(⟨a.val + 6, by omega⟩, 1)] := by
    rw [boundedPcWord33]
    fin_cases a <;> decide +kernel
  simp only [boundedWord, ha, evalPcWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, zpow_one]

private theorem word32_central (i : ℕ) (hi : i ≤ 3) (g : FreeNilpotent 3 2) :
    boundedWord 2 wordsN32 i * g = g * boundedWord 2 wordsN32 i := by
  by_cases h : i = 0
  · simp [h, word32_zero]
  · let a : Fin 3 := ⟨3 - i, by omega⟩
    have ha : axes32 a = i := by dsimp [a, axes32]; omega
    rw [← ha, word32_axis]
    exact (Subgroup.mem_center_iff.mp
      (freeNilpotentProjection_ker_central 3 1 (kernel21Lattice _).property) g).symm

private theorem word33_central (i : ℕ) (hi : i ≤ 8) (g : FreeNilpotent 3 3) :
    boundedWord 3 wordsN33 i * g = g * boundedWord 3 wordsN33 i := by
  by_cases h : i = 0
  · simp [h, word33_zero]
  · let a : Fin 8 := ⟨8 - i, by omega⟩
    have ha : axes33 a = i := by dsimp [a, axes33]; omega
    rw [← ha, word33_axis]
    exact (Subgroup.mem_center_iff.mp
      (freeNilpotentProjection_ker_central 3 2 (kernel32Lattice _).property) g).symm

private theorem rank32_pos (n : ℕ) (h : n ≤ 4) : 0 < rank32 n := by
  interval_cases n <;> decide +kernel

private theorem rank33_pos (n : ℕ) (h : n ≤ 4) : 0 < rank33 n := by
  interval_cases n <;> decide +kernel

private abbrev CheckedInterval (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → f i = true

private theorem CheckedInterval.join {f : ℕ → Bool} {lo mid hi : ℕ}
    (left : CheckedInterval f lo mid) (right : CheckedInterval f mid hi) :
    CheckedInterval f lo hi := by
  intro i hlo hhi
  rcases lt_or_ge i mid with hm | hm
  · exact left i hlo hm
  · exact right i hm hhi

private theorem CheckedInterval.ofLt {f : ℕ → Bool} {hi bound : ℕ}
    (h : CheckedInterval f 0 hi) (hbound : bound ≤ hi) : ∀ i < bound, f i = true :=
  fun i hi' => h i (Nat.zero_le i) (hi'.trans_le hbound)

private abbrev blockChecks (f : ℕ → Bool) (width : ℕ) : ℕ → ℕ → Prop
  | _, 0 => True
  | lo, count + 1 => (List.range' lo width).all f = true ∧ blockChecks f width (lo + width) count

private theorem checkedBlocks {f : ℕ → Bool} (lo width count : ℕ)
    (h : blockChecks f width lo count) : CheckedInterval f lo (lo + width * count) := by
  induction count generalizing lo with
  | zero => intro i hlo hhi; simp at hhi; omega
  | succ n ih =>
    obtain ⟨first, rest⟩ := h
    have head : CheckedInterval f lo (lo + width) :=
      fun i hlo hhi => List.all_eq_true.mp first i (List.mem_range'_1.mpr ⟨hlo, hhi⟩)
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm lo]
    exact head.join (ih (lo + width) rest)

private def fastFaces (shift : ℕ) : ℕ → ℕ → List SparseTerm
  | 0, _ => []
  | n + 1, code =>
    if code == 0 then [] else
      let face := code &&& 4095
      let row := shift + (face >>> 5)
      let z : ℤ := if (face &&& 1) == 0 then 1 else -1
      (row, (face >>> 1) &&& 15, z) :: (row, 0, -z) ::
        fastFaces shift n (code >>> 12)

private def fastVerticalAux (faces : List (List ℕ)) (j : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → List SparseTerm
  | [] => []
  | (endCol, startRow, width, rowWidth) :: blocks =>
    if j < endCol then
      fastFaces (startRow + j / width * rowWidth) 5
        ((faces.headD [])[j % width]?.getD 0)
    else fastVerticalAux faces.tail (j - endCol) blocks

private def faceTable33 : List (List ℕ) := [[16,14,12,10,8,6,4,2],
[61488,53328,45168,37008,28848,20688,12528,184398,176238,168078,159918,151758,143598,307308,299148,290988,282828,274668,430218,422058,413898,405738,553128,544968,536808,676038,667878,798948],
[0xc02f0f0,0xa04f110,0x806f130,0x608f150,67826032,34402704,704958896,671535568,638112240,604688912,571265584,0x4806b250,0x4608b270,0x440ab290,0x420cb2b0,0x660892d0,0x640a92f0,0x620c9310,0x840a7330,0x820c7350,0xa20c5370,0xea10d1ae,0xe812d1ce,0xe614d1ee,0xe416d20e,0xe218d22e,4430410318,4396986990,4363563662,4330140334,4933849806,4900426478,4867003150,5437289262,5403865934,5940728686,7115420236,7081996908,7048573580,7015150252,7618859724,7585436396,7552013068,8122299180,8088875852,8625738604,9766867658,9733444330,9700021002,0x26428732a,0x2622a734a,0x2822a536a,0x2c42e7328,0x2c2307348,0x2e2305368,0x322345366],
[0xb02c0cf2b0,0x904c0ef2d0,0x706c10f2f0,0x508c12f310,0x30ac14f330,0x2904a16f350,0x2706a18f370,0x2508a1af390,0x230aa1cf3b0,0x470681ef3d0,0x4508820f3f0,0x430a822f410,0x6508624f430,0x630a626f450,0x830a428f470,0xc90ea16d490,0xc710a18d4b0,0xc512a1ad4d0,0xc314a1cd4f0,0xe71081ed510,0xe512820d530,0xe314822d550,0x10512624d570,0x10314626d590,0x12314428d5b0,0x1671881eb5d0,0x1651a820b5f0,0x1631c822b610,0x1851a624b630,0x1831c626b650,0x1a31c428b670,0x1e5206249690,0x1e32262696b0,0x2032242896d0,0x2432642876f0,0x2a92ca34d48e,0x2a72ea36d4ae,0x2a530a38d4ce,0x2a332a3ad4ee,0x2c72e83cd50e,0x2c53083ed52e,0x2c332840d54e,0x2e530642d56e,0x2e332644d58e,0x30332446d5ae,0x3473683cb5ce,0x3453883eb5ee,0x3433a840b60e,0x36538642b62e,0x3633a644b64e,0x3833a446b66e,0x3c53e642968e,0x3c34064496ae,0x3e34044696ce,0x4234444676ee,0x4874a850b5cc,0x4854c852b5ec,0x4834e854b60c,0x4a54c656b62c,0x4a34e658b64c,0x4c34e45ab66c,0x50552656968c,0x5035465896ac,0x5235445a96cc,0x5635845a76ec,0x5c55e662968a,0x5c36066496aa,0x5e36046696ca,0x6236446676ea,0x6836a46c76e8],
[0x802b0ac1ef470,0x604b0cc20f490,0x406b0ec22f4b0,0x208b10c24f4d0,0x2604912c26f4f0,0x2406914c28f510,0x2208916c2af530,0x4406718c2cf550,0x420871ac2ef570,0x620851cc30f590,0xa60c912a32f5b0,0xa40e914a34f5d0,0xa210916a36f5f0,0xc40e718a38f610,0xc21071aa3af630,0xe21051ca3cf650,0x1241471883ef670,0x1221671a840f690,0x1421651c842f6b0,0x1821a51c644f6d0,0x1e620926a32d6f0,0x1e422928a34d710,0x1e22492aa36d730,0x2042272ca38d750,0x2022472ea3ad770,0x22224530a3cd790,0x2642872c83ed7b0,0x2622a72e840d7d0,0x2822a530842d7f0,0x2c22e530644d810,0x3243473883eb830,0x3223673a840b850,0x3423653c842b870,0x3823a53c644b890,0x3e24054264498b0,0x4664894ea5ad6ee,0x4644a950a5cd70e,0x4624c952a5ed72e,0x4844a754a60d74e,0x4824c756a62d76e,0x4a24c558a64d78e,0x4e450754866d7ae,0x4e252756868d7ce,0x5025255886ad7ee,0x5425655866cd80e,0x5a45c760866b82e,0x5a25e762868b84e,0x5c25e56486ab86e,0x6026256466cb88e,0x6626856a66c98ae,0x6e47077487ab82c,0x6e27277687cb84c,0x7027257887eb86c,0x74276578680b88c,0x7a27c57e68098ac,0x8228458668898aa]]
private def blockTable33 : List (List (ℕ × ℕ × ℕ × ℕ)) := [
[(8, 0, 8, 1)],
[(48, 0, 8, 1), (28, 6, 28, 8)],
[(120, 0, 8, 1), (168, 15, 28, 8), (56, 63, 56, 28)],
[(160, 0, 8, 1), (420, 20, 28, 8), (336, 140, 56, 28), (70, 308, 70, 56)],
[(120, 0, 8, 1), (560, 15, 28, 8), (840, 175, 56, 28), (420, 595, 70, 56), (56, 931, 56, 70)]
]

private def fastVertical33 (n j : ℕ) : List SparseTerm :=
  fastVerticalAux faceTable33 (j - ([6,15,20,15,6][n]?.getD 0))
    (if j < ([6,15,20,15,6][n]?.getD 0) then [] else blockTable33[n]?.getD [])

private def rank33Fast (n : ℕ) : ℕ := [1,14,91,364,1001,2002][n]?.getD 1

private theorem decodeColumn_reverse_append {G I : Type} [Group G] (row : ℕ → I)
    (word : ℕ → G) (vs cs : List SparseTerm) :
    decodeColumn row word (vs ++ cs) = decodeColumn row word (vs.reverse ++ cs) :=
  (((List.reverse_perm vs).append_right cs).symm.map _).sum_eq

open scoped BigOperators

private def rowBlockSize33 (n q : ℕ) : ℕ :=
  rank32 (n - q) * cubeShapeRank 8 q

private def rowBlockStart33 (n q : ℕ) : ℕ :=
  ∑ t ∈ Finset.range q, rowBlockSize33 n t


private theorem index33_val (n : ℕ) (q : Fin (n + 1))
    (a : Fin (rank32 (n - q.val))) (c : CubeShape 8 q.val) :
    ((extensionIndexEquiv 8 rank32 n).symm ⟨q, a, c⟩).val =
      rowBlockStart33 n q.val + (a.val * cubeShapeRank 8 q.val + ((shapeIndexEquiv 8 q.val).symm c).val) := by
  change (@finSigmaFinEquiv (n + 1) (fun t => rowBlockSize33 n t.val)
    ⟨q, finProdFinEquiv (a, (shapeIndexEquiv 8 q.val).symm c)⟩).val = _
  rw [finSigmaFinEquiv_apply]
  change (∑ t : Fin q.val, rowBlockSize33 n t.val) +
    (finProdFinEquiv (a, (shapeIndexEquiv 8 q.val).symm c)).val = _
  rw [Fin.sum_univ_eq_sum_range]
  change rowBlockStart33 n q.val + (((shapeIndexEquiv 8 q.val).symm c).val + cubeShapeRank 8 q.val * a.val) = _
  ac_rfl

private def shiftFaceRows (shift : ℕ) (ts : List SparseTerm) : List SparseTerm :=
  ts.map fun (r, w, z) => (shift + r, w, z)

private theorem fastFaces_shift (shift fuel packed : ℕ) :
    fastFaces shift fuel packed = shiftFaceRows shift (fastFaces 0 fuel packed) := by
  induction fuel generalizing packed with
  | zero => rfl
  | succ fuel ih =>
    unfold fastFaces
    split
    · rfl
    · simp only [shiftFaceRows, List.map_cons, Nat.zero_add, ih]

private def relativeCubeFaces33 (q : ℕ) (c : CubeShape 8 (q + 1)) : List SparseTerm :=
  (cubeFaceTerms 8 q c).map fun (b, a, z) =>
    (((shapeIndexEquiv 8 q).symm b).val, a.elim 0 axes33, z)

private def checkFacePattern33 (q j : ℕ) : Bool :=
  if h : j < cubeShapeRank 8 (q + 1) then
    fastFaces 0 5 ((faceTable33[q]?.getD [])[j]?.getD 0) ==
      relativeCubeFaces33 q (shapeIndexEquiv 8 (q + 1) ⟨j, h⟩)
  else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checkedFacePattern33 (q : ℕ) (hq : q ≤ 4) :
    ∀ j < cubeShapeRank 8 (q + 1), checkFacePattern33 q j = true := by
  intro j hj
  interval_cases q <;> exact List.all_eq_true.mp (by decide +kernel) j (List.mem_range.mpr hj)

private def verticalBlocks33 (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := blockTable33[n]?.getD []
private def topRank33 (n : ℕ) : ℕ := [6,15,20,15,6][n]?.getD 0

private theorem topRank33_eq (n : ℕ) (hn : n ≤ 4) : topRank33 n = rank32 (n + 1) := by
  interval_cases n <;> decide +kernel

private theorem verticalBlock33_get (n q : ℕ) (hn : n ≤ 4) (hq : q ≤ n) :
    (verticalBlocks33 n)[q]? = some (rowBlockSize33 (n + 1) (q + 1), rowBlockStart33 n q,
      cubeShapeRank 8 (q + 1), cubeShapeRank 8 q) := by
  interval_cases n <;> interval_cases q <;> decide +kernel

private theorem verticalBlock33_start (n q : ℕ) (hn : n ≤ 4) (hq : q ≤ n) :
    ((verticalBlocks33 n).take q |>.map Prod.fst).sum + topRank33 n =
      rowBlockStart33 (n + 1) (q + 1) := by
  interval_cases n <;> interval_cases q <;> decide +kernel

private theorem fastVerticalAux_at (faces : List (List ℕ)) (blocks : List (ℕ × ℕ × ℕ × ℕ))
    (q s start width rowWidth pos : ℕ) (h : blocks[q]? = some (s, start, width, rowWidth)) (hp : pos < s) :
    fastVerticalAux faces (((blocks.take q).map Prod.fst).sum + pos) blocks =
      fastFaces (start + pos / width * rowWidth) 5 ((faces[q]?.getD [])[pos % width]?.getD 0) := by
  induction q generalizing blocks faces with
  | zero =>
    cases blocks with
    | nil => simp at h
    | cons head blocks =>
      change some head = _ at h
      obtain rfl := Option.some.inj h
      cases faces <;> simp [fastVerticalAux, hp]
  | succ q ih =>
    cases blocks with
    | nil => simp at h
    | cons head blocks =>
      obtain ⟨a, b, c, d⟩ := head
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [fastVerticalAux, if_neg (by omega)]
      simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
      have hh := ih faces.tail blocks h
      cases faces <;> exact hh

private theorem fastVertical33_eq (n : ℕ) (hn : n ≤ 4) (j : ℕ) (hj : j < rank33 (n + 1)) :
    fastVertical33 n j = sparseVerticalData 8 rank32 axes33 n j := by
  let i : Fin (rank33 (n + 1)) := ⟨j, hj⟩
  let e := extensionIndexEquiv 8 rank32 (n + 1)
  let s := e i
  have hpos := congrArg Fin.val (e.symm_apply_apply i)
  change (e.symm s).val = j at hpos
  rw [sparseVerticalData, dif_pos hj, extensionVerticalRows]
  change fastVertical33 n j = (verticalRowsFromIndex 8 rank32 n s).map _
  rcases he : s with ⟨q, a, c⟩
  rw [he] at hpos
  change ((extensionIndexEquiv 8 rank32 (n + 1)).symm ⟨q, a, c⟩).val = j at hpos
  rw [index33_val] at hpos
  induction q using Fin.cases with
  | zero =>
    have ha : a.val < rank32 (n + 1) := a.isLt
    have hb : ((shapeIndexEquiv 8 0).symm c).val = 0 := by
      have h := ((shapeIndexEquiv 8 0).symm c).isLt
      change _ < 1 at h
      omega
    change 0 + (a.val * 1 + ((shapeIndexEquiv 8 0).symm c).val) = j at hpos
    rw [hb, mul_one, add_zero, zero_add] at hpos
    have hlt : j < topRank33 n := by rw [topRank33_eq n hn, ← hpos]; exact ha
    change fastVerticalAux faceTable33 (j - topRank33 n)
      (if j < topRank33 n then [] else verticalBlocks33 n) = _
    rw [if_pos hlt]
    rfl
  | succ q =>
    change rowBlockStart33 (n + 1) (q.val + 1) +
      (a.val * cubeShapeRank 8 (q.val + 1) + ((shapeIndexEquiv 8 (q.val + 1)).symm c).val) = j at hpos
    have hqn : q.val ≤ n := Nat.le_of_lt_succ q.isLt
    have hq : q.val ≤ 4 := hqn.trans hn
    let width := cubeShapeRank 8 (q.val + 1)
    let b := (shapeIndexEquiv 8 (q.val + 1)).symm c
    have hp : 0 < width := lt_of_le_of_lt (Nat.zero_le _) b.isLt
    have hdiv : (a.val * width + b.val) / width = a.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt b.isLt, add_zero]
    have hmod : (a.val * width + b.val) % width = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    have hstart := verticalBlock33_start n q.val hn hqn
    have hpos₁ : j = ((verticalBlocks33 n).take q.val |>.map Prod.fst).sum + topRank33 n +
        (a.val * width + b.val) := by
      rw [hstart]
      exact hpos.symm
    have ht : ¬ j < topRank33 n := by rw [hpos₁]; omega
    have hpos' : j - topRank33 n = ((verticalBlocks33 n).take q.val |>.map Prod.fst).sum +
        (a.val * width + b.val) := by
      rw [hpos₁, add_right_comm, Nat.add_sub_cancel]
    have hbound : a.val * width + b.val < rowBlockSize33 (n + 1) (q.val + 1) := by
      change a.val * width + b.val < rank32 (n + 1 - (q.val + 1)) * width
      exact (Nat.add_lt_add_left b.isLt _).trans_le (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ a.isLt)
    change fastVerticalAux faceTable33 (j - topRank33 n)
      (if j < topRank33 n then [] else verticalBlocks33 n) = _
    rw [if_neg ht, hpos', fastVerticalAux_at _ _ _ _ _ _ _ _ (verticalBlock33_get n q.val hn hqn) hbound]
    rw [hdiv, hmod, fastFaces_shift]
    have hf := checkedFacePattern33 q.val hq b.val b.isLt
    rw [checkFacePattern33, dif_pos b.isLt] at hf
    change (fastFaces 0 5 ((faceTable33[q.val]?.getD [])[b.val]?.getD 0) ==
      relativeCubeFaces33 q.val (shapeIndexEquiv 8 (q.val + 1) b)) = true at hf
    rw [beq_iff_eq.mp hf, Equiv.apply_symm_apply]
    simp only [verticalRowsFromIndex, Fin.val_succ, cast_eq, shiftFaceRows, relativeCubeFaces33,
      List.map_map]
    apply congrArg (fun f => (cubeFaceTerms 8 q.val c).map f)
    funext t
    obtain ⟨r, w, z⟩ := t
    simp only [Function.comp_apply, index33_val, Fin.val_mk, Fin.val_cast]
    simp only [Nat.add_assoc]

private def complete32 (n j : ℕ) : List SparseTerm :=
  (sparseVerticalData 3 rank31 axes32 n j).reverse ++ rawCorrection32 n j

private def complete33 (n j : ℕ) : List SparseTerm :=
  (fastVertical33 n j).reverse ++ rawCorrection33 n j

private theorem unpackColumnAux_signs (fuel row data : ℕ) :
    sparseColumnUnitSigns (unpackColumnAux fuel row data) = true := by
  induction fuel generalizing row data with
  | zero => rfl
  | succ n ih =>
    rw [unpackColumnAux]
    split
    · rfl
    · rcases takePacked 3 7 4 data with ⟨d, rest⟩
      rcases h' : takePacked 4 15 3 rest with ⟨w, next⟩
      simp only [h', sparseColumnUnitSigns, List.all_cons]
      by_cases hw : w % 2 = 0 <;>
        simp only [hw, if_true, if_false, beq_self_eq_true, Bool.true_or, Bool.or_true,
          Bool.true_and] <;> exact ih _ _

private theorem fastFaces_signs (shift fuel packed : ℕ) :
    sparseColumnUnitSigns (fastFaces shift fuel packed) = true := by
  induction fuel generalizing shift packed with
  | zero => rfl
  | succ n ih =>
    rw [fastFaces]
    split
    · rfl
    · simp only [sparseColumnUnitSigns, List.all_cons]
      split <;> simp only [neg_neg, beq_self_eq_true, Bool.true_or, Bool.or_true,
        Bool.true_and] <;> exact ih _ _

private theorem fastVerticalAux_signs (faces : List (List ℕ)) (j : ℕ)
    (blocks : List (ℕ × ℕ × ℕ × ℕ)) :
    sparseColumnUnitSigns (fastVerticalAux faces j blocks) = true := by
  induction blocks generalizing faces j with
  | nil => rfl
  | cons t blocks ih =>
    obtain ⟨a,b,c,d⟩ := t
    rw [fastVerticalAux]
    split
    · exact fastFaces_signs _ _ _
    · exact ih _ _

private theorem complete33_signs (n j : ℕ) : sparseColumnUnitSigns (complete33 n j) = true := by
  simp only [complete33, sparseColumnUnitSigns, List.all_append, List.all_reverse]
  exact Bool.and_eq_true_iff.mpr ⟨fastVerticalAux_signs _ _ _, unpackColumnAux_signs _ _ _⟩

private noncomputable def correction32 :=
  decodeCorrectionData 3 rank31 (boundedWord 2 wordsN32) rawCorrection32

private noncomputable def correction33 :=
  decodeCorrectionData 8 rank32 (boundedWord 3 wordsN33) rawCorrection33

private noncomputable def col32 :=
  verticalCorrectionColumns pi32 3 rank31 kernel21Lattice correction32

private noncomputable def col33 :=
  verticalCorrectionColumns pi33 8 rank32 kernel32Lattice correction33

private noncomputable def diff32 (n : ℕ) := liftColumns (col32 n)
private noncomputable def diff33 (n : ℕ) := liftColumns (col33 n)

private theorem col32_eq (n : ℕ) (h : n ≤ 4) (i : Fin (rank32 (n + 1))) :
    col32 n i =
      decodeColumn (numberedRow (rank32_pos n h)) (boundedWord 2 wordsN32) (complete32 n i.val) :=
  (verticalCorrectionColumns_eq_decode pi32 3 rank31 kernel21Lattice axes32
    (boundedWord 2 wordsN32) word32_zero word32_axis _ n (rank32_pos n h) i).trans
    (decodeColumn_reverse_append _ _ _ _)

private theorem col33_eq (n : ℕ) (h : n ≤ 4) (i : Fin (rank33 (n + 1))) :
    col33 n i =
      decodeColumn (numberedRow (rank33_pos n h)) (boundedWord 3 wordsN33) (complete33 n i.val) := by
  rw [complete33, fastVertical33_eq n h _ i.isLt]
  exact (verticalCorrectionColumns_eq_decode pi33 8 rank32 kernel32Lattice axes33
    (boundedWord 3 wordsN33) word33_zero word33_axis _ n (rank33_pos n h) i).trans
    (decodeColumn_reverse_append _ _ _ _)

private def quotientKey (x : ℕ × PcWord) : ℕ :=
  x.2.foldl (fun h (i, z) => (h * 41 + i.val) * 47 + (z + 16).toNat) x.1

private def eraseFinRow {m : ℕ} (ts : List ((Fin m × PcWord) × ℤ)) :
    List ((ℕ × PcWord) × ℤ) :=
  ts.map (fun ((i, w), z) => ((i.val, w), z))

private def quotientWords32 (n : ℕ) (h : 0 < rank32 n) (j : Fin (rank32 (n + 1))) :
    List ((Fin (rank32 n) × PcWord) × ℤ) :=
  (complete32 n j.val).map fun (i, w, z) => ((numberedRow h i, boundedPcWord wordsN32 w), z)

private def compareQuotient32 (n j : ℕ) : Bool :=
  if h : j < rank31 (n + 1) then
    (radixConsolidate quotientKey
      (projectRawTerms (rank31 n) (fun i => i % rank32 n) (boundedPcWord wordsN32)
        (cutPcWord 3) (rawCorrection32 n j) ++
      eraseFinRow (numberedBaseWordTerms n ⟨j, h⟩))).isEmpty
  else true

private def compareQuotient33 (n j : ℕ) : Bool :=
  if h : j < rank32 (n + 1) then
    if hr : 0 < rank32 n then
      (radixConsolidate quotientKey
        (projectRawTerms (rank32 n) (fun i => i % rank33 n) (fun i => wordAt33 (i % 512))
          (cutPcWord 6) (rawCorrection33 n j) ++
        eraseFinRow (quotientWords32 n hr ⟨j, h⟩))).isEmpty
    else true
  else true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction32_projection (n : ℕ) (hn : n ≤ 4)
    (hcheck : ∀ j < rank31 (n + 1), compareQuotient32 n j = true)
    (i : Fin (rank32 (n + 1))) (h : quotientDegree 3 rank31 (n + 1) i = n + 1) :
    extensionProjection pi32 3 rank31 n (correction32 n i) =
      -decodeWordTerms (evalPcWord 1)
        (numberedBaseWordTerms n (extensionBlockEquiv 3 rank31 (n + 1) 0 ⟨i, h⟩).1) := by
  let j := (extensionBlockEquiv 3 rank31 (n + 1) 0 ⟨i, h⟩).1
  have hv : j.val = i.val := extensionBlockEquiv_top_fst 3 rank31 (n + 1) i h
  have hc := hcheck j.val j.isLt
  have hd : correction32 n i =
      decodeColumn (numberedRow (rank32_pos n hn)) (boundedWord 2 wordsN32)
        (rawCorrection32 n i.val) := dif_pos (rank32_pos n hn)
  rw [hd, ← hv]
  exact extensionProjection_decode_eq_neg_of_raw pi32 3 rank31 n
    (numberedRow (rank32_pos n hn)) (boundedPcWord wordsN32) (evalPcWord 2) (evalPcWord 1)
    (cutPcWord 3) (fun w => (evalPcWord_cut_to_one w).symm) _ _ quotientKey
    (List.isEmpty_iff.mp (by simpa only [compareQuotient32, dif_pos j.isLt, eraseFinRow, numberedRow, Fin.val_mk] using hc))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem correction33_projection (n : ℕ) (hn : n ≤ 4)
    (hcheck : ∀ j < rank32 (n + 1), compareQuotient33 n j = true)
    (i : Fin (rank33 (n + 1))) (h : quotientDegree 8 rank32 (n + 1) i = n + 1) :
    extensionProjection pi33 8 rank32 n (correction33 n i) =
      -col32 n (extensionBlockEquiv 8 rank32 (n + 1) 0 ⟨i, h⟩).1 := by
  let j := (extensionBlockEquiv 8 rank32 (n + 1) 0 ⟨i, h⟩).1
  have hv : j.val = i.val := extensionBlockEquiv_top_fst 8 rank32 (n + 1) i h
  have hc := hcheck j.val j.isLt
  have hd : correction33 n i =
      decodeColumn (numberedRow (rank33_pos n hn)) (boundedWord 3 wordsN33)
        (rawCorrection33 n i.val) := dif_pos (rank33_pos n hn)
  have he : col32 n j = decodeWordTerms (evalPcWord 2) (quotientWords32 n (rank32_pos n hn) j) :=
    (col32_eq n hn j).trans (decodeWordTerms_column _ _ _ _)
  rw [hd, show col32 n (extensionBlockEquiv 8 rank32 (n + 1) 0 ⟨i, h⟩).1 =
      decodeWordTerms (evalPcWord 2) (quotientWords32 n (rank32_pos n hn) j) from he, ← hv]
  have hw : boundedPcWord wordsN33 = fun k => wordAt33 (k % 512) := funext boundedPcWord33
  exact extensionProjection_decode_eq_neg_of_raw pi33 8 rank32 n
    (numberedRow (rank33_pos n hn)) (boundedPcWord wordsN33) (evalPcWord 3) (evalPcWord 2)
    (cutPcWord 6) (fun w => (evalPcWord_cut_to_two w).symm) _ _ quotientKey
    (List.isEmpty_iff.mp (by simpa only [compareQuotient33, hw, dif_pos j.isLt, dif_pos (rank32_pos n hn), eraseFinRow, numberedRow, Fin.val_mk] using hc))

private abbrev support32 (n : ℕ) :=
  ∀ j < rank32 (n + 1), checkCorrectionSupport 3 rank31 n rawCorrection32 j = true

private abbrev support33 (n : ℕ) :=
  ∀ j < rank33 (n + 1), checkCorrectionSupport 8 rank32 n rawCorrection33 j = true

private theorem concrete_exact_zero
    (h32 : support32 0) (h33 : support33 0)
    (hq32 : ∀ j < rank31 1, compareQuotient32 0 j = true)
    (hq33 : ∀ j < rank32 1, compareQuotient33 0 j = true) :
    Function.Exact (diff33 0) ringRowsAugmentation := by
  have hb := exact_numberedBaseAugmentation
  rw [numberedBaseDifferential_eq_liftColumns, numberedBaseAugmentation_eq] at hb
  have he : Function.Exact (diff32 0) ringRowsAugmentation :=
    exact_verticalCorrection_zero pi32 3 rank31 kernel21Lattice correction32
      (fun n i => decodeWordTerms (evalPcWord 1) (numberedBaseWordTerms n i))
      (freeNilpotentProjection_surjective 3 _) hb
      (checkedCorrectionSupport 3 rank31 0 _ _ (fun i => h32 i.val i.isLt))
      (correction32_projection 0 (by omega) hq32)
  exact exact_verticalCorrection_zero pi33 8 rank32 kernel32Lattice correction33 col32
    (freeNilpotentProjection_surjective 3 _) he
    (checkedCorrectionSupport 8 rank32 0 _ _ (fun i => h33 i.val i.isLt))
    (correction33_projection 0 (by omega) hq33)

private theorem concrete_exact_succ (n : ℕ) (hn : n ≤ 3)
    (hs32 : ∀ m ≤ n + 1, support32 m) (hs33 : ∀ m ≤ n + 1, support33 m)
    (hq32 : ∀ m ≤ n + 1, ∀ j < rank31 (m + 1), compareQuotient32 m j = true)
    (hq33 : ∀ m ≤ n + 1, ∀ j < rank32 (m + 1), compareQuotient33 m j = true)
    (hsq32 : (diff32 n).comp (diff32 (n + 1)) = 0)
    (hsq33 : (diff33 n).comp (diff33 (n + 1)) = 0) :
    Function.Exact (diff33 (n + 1)) (diff33 n) := by
  have hb := exact_numberedBaseDifferential n
  rw [numberedBaseDifferential_eq_liftColumns n, numberedBaseDifferential_eq_liftColumns (n + 1)] at hb
  have he : Function.Exact (diff32 (n + 1)) (diff32 n) :=
    exact_verticalCorrection_succ pi32 3 rank31 kernel21Lattice correction32
      (fun m i => decodeWordTerms (evalPcWord 1) (numberedBaseWordTerms m i))
      (freeNilpotentProjection_surjective 3 _) n hsq32 hb
      (fun m hm => checkedCorrectionSupport 3 rank31 m _ _ (fun i => hs32 m hm i.val i.isLt))
      (fun m hm => correction32_projection m (by omega) (hq32 m hm))
  exact exact_verticalCorrection_succ pi33 8 rank32 kernel32Lattice correction33 col32
    (freeNilpotentProjection_surjective 3 _) n hsq33 he
    (fun m hm => checkedCorrectionSupport 8 rank32 m _ _ (fun i => hs33 m hm i.val i.isLt))
    (fun m hm => correction33_projection m (by omega) (hq33 m hm))

private def checkAugmentedParity (terms : List SparseTerm) : Bool :=
  ((terms.map fun t => t.2.2 * rawWeight t.1).sum % 2) == 0

private def parity (terms : List SparseTerm) : Bool :=
  terms.foldr (fun t acc => detectorBits.testBit (t.1 % 1001) ^^ acc) false

private theorem parity_eq (terms : List SparseTerm) (hs : sparseColumnUnitSigns terms = true) :
    (!parity terms) = checkAugmentedParity terms := by
  have h (xs : List SparseTerm) (hx : sparseColumnUnitSigns xs = true) :
      (xs.map (fun t => t.2.2 * rawWeight t.1)).sum % 2 = if parity xs then 1 else 0 := by
    induction xs with
    | nil => rfl
    | cons t xs ih =>
      obtain ⟨r,w,z⟩ := t
      obtain ⟨hz, hxs⟩ := Bool.and_eq_true_iff.mp hx
      rcases Bool.or_eq_true_iff.mp hz with hz | hz <;> have hz' := beq_iff_eq.mp hz <;> change z = _ at hz' <;> subst z
      all_goals
        change (_ * rawWeight r + (xs.map (fun t => t.2.2 * rawWeight t.1)).sum) % 2 =
          if detectorBits.testBit (r % 1001) ^^ parity xs then 1 else 0
        rw [Int.add_emod, ih hxs, rawWeight]
        generalize detectorBits.testBit (r % 1001) = b
        generalize parity xs = p
        cases b <;> cases p <;> rfl
  unfold checkAugmentedParity
  rw [h terms hs]
  cases parity terms <;> rfl


private def n33SparseColumns : ∀ i : Fin 5, Fin (n33Rank i.succ) → List SparseTerm :=
  fun i j => rawCorrection33 i.val j.val

private theorem n33Rank_eq_extensionRank (i : Fin 6) : n33Rank i = rank33 i.val := by
  fin_cases i <;> decide +kernel

private noncomputable def n33VerticalColumn (i : Fin 5) (j : Fin (n33Rank i.succ)) :
    Fin (n33Rank i.castSucc) →₀ MonoidAlgebra ℤ N33 :=
  let src : Fin (n33Rank i.succ) ≃ Fin (ExtensionRank 8 rank32 (i.val + 1)) :=
    finCongr (n33Rank_eq_extensionRank i.succ)
  let dst : Fin (n33Rank i.castSucc) ≃ Fin (ExtensionRank 8 rank32 i.val) :=
    finCongr (n33Rank_eq_extensionRank i.castSucc)
  let axes (a : Fin 8) :=
    (kernel32Lattice (Multiplicative.ofAdd (Pi.single a 1)) : N33)
  Finsupp.domLCongr (R := ℤ) dst.symm (extensionVerticalColumn 8 rank32 i.val axes (src j))

private theorem n33VerticalColumn_aug (i : Fin 5) (j : Fin (n33Rank i.succ)) :
    augmentRows (n33VerticalColumn i j) = 0 := by
  have hv := augmentRows_extensionVerticalColumn 8 rank32 i.val
    (fun a => (kernel32Lattice (Multiplicative.ofAdd (Pi.single a 1)) : N33))
    (finCongr (n33Rank_eq_extensionRank i.succ) j)
  exact (augmentRows_domLCongr _ _).trans ((congrArg (Finsupp.domLCongr (R := ℤ)
    (finCongr (n33Rank_eq_extensionRank i.castSucc)).symm) hv).trans (map_zero _))

noncomputable def exportedN33Columns : N33Columns :=
  fun i j =>
    letI : NeZero (n33Rank i.castSucc) := ⟨by fin_cases i <;> decide⟩
    n33VerticalColumn i j +
      decodeColumn (Fin.ofNat _) (boundedWord 3 wordsN33) (n33SparseColumns i j)

private theorem augmentRows_exportedN33Columns (j : Fin 2002) :
    augmentRows (exportedN33Columns 4 j) =
      vec (indexColumn ((n33SparseColumns 4 j).map fun t => (t.1, t.2.2))) := by
  rw [exportedN33Columns, map_add, n33VerticalColumn_aug, zero_add, augmentRows_decodeColumn]
  simp only [vec, indexColumn, List.map_map]
  rfl

private theorem rawPairing_terms (l : List SparseTerm) :
    rawPairing (l.map fun t => (t.1, t.2.2)) = (l.map fun t => t.2.2 * rawWeight t.1).sum := by
  simp [rawPairing, List.map_map, Function.comp_def]

private def checkAugmentedWitness (j : Fin 2002) : Bool :=
  let v := indexColumn ((n33SparseColumns 4 j).map fun t => (t.1, t.2.2))
  let w := column j
  ((v ++ w).map Prod.fst).all fun i => sumAt v i == sumAt w i

private theorem eq_of_checkAugmentedWitness (j : Fin 2002) (h : checkAugmentedWitness j = true) :
    augmentRows (exportedN33Columns 4 j) = certificateBoundary (Finsupp.single j 1) := by
  rw [augmentRows_exportedN33Columns, certificateBoundary, Finsupp.linearCombination_single, one_smul]
  let v := indexColumn ((n33SparseColumns 4 j).map fun t => (t.1, t.2.2))
  let w := column j
  change ((v ++ w).map Prod.fst).all (fun i => sumAt v i == sumAt w i) = true at h
  change vec v = vec w
  ext i
  rw [vec_apply, vec_apply]
  by_cases hi : i ∈ (v ++ w).map Prod.fst
  · exact beq_iff_eq.mp (List.all_eq_true.mp h i hi)
  · simp only [List.map_append, List.mem_append, not_or] at hi
    rw [sumAt_eq_zero_of_not_mem _ _ hi.1, sumAt_eq_zero_of_not_mem _ _ hi.2]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem exportedN33_witness_checked : rawW.all checkAugmentedWitness = true := by
  decide +kernel

theorem exportedN33_witness (j : Fin 2002) (hj : j ∈ rawW) :
    augmentRows (exportedN33Columns 4 j) = certificateBoundary (Finsupp.single j 1) :=
  eq_of_checkAugmentedWitness j (List.all_eq_true.mp exportedN33_witness_checked j hj)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem n33Parity_checked :
    CheckedInterval (fun j => checkAugmentedParity (rawCorrection33 4 j)) 0 2016 := by
  intro j hj hu
  have hs : sparseColumnUnitSigns (rawCorrection33 4 j) = true := by
    unfold rawCorrection33
    rcases correctionIndex33 4 j with ⟨index, offset⟩
    exact unpackColumnAux_signs _ _ _
  change checkAugmentedParity (rawCorrection33 4 j) = true
  rw [← parity_eq _ hs]
  exact checkedBlocks (f := fun i => !parity (rawCorrection33 4 i)) 0 16 126
    (by and_intros <;> decide +kernel) j hj hu

theorem exportedN33_detector (j : Fin 2002) :
    detectingCochain (augmentRows (exportedN33Columns 4 j)) =
      detectingCochain (certificateBoundary (Finsupp.single j 1)) := by
  rw [detectingCochain_certificateBoundary, augmentRows_exportedN33Columns,
    detectingCochain_vec, pairing_indexColumn, rawPairing_terms, ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply Int.dvd_of_emod_eq_zero
  have h := n33Parity_checked j.val (Nat.zero_le _) (j.isLt.trans (by decide))
  change checkAugmentedParity (n33SparseColumns 4 j) = true at h
  exact beq_iff_eq.mp h

private noncomputable def n33Rows (i : Fin 6) :
    (Fin (n33Rank i) →₀ MonoidAlgebra ℤ N33) ≃ₗ[ℤ] ExtensionTerm N33 8 rank32 i.val :=
  Finsupp.domLCongr (finCongr (n33Rank_eq_extensionRank i))

private theorem n33Sparse_eq (i : Fin 5) (j : Fin (n33Rank i.succ)) :
    n33SparseColumns i j = rawCorrection33 i.val j.val := by
  fin_cases i <;> rfl

private theorem exportedN33Columns_transport (i : Fin 5) (j : Fin (n33Rank i.succ)) :
    exportedN33Columns i j =
      (n33Rows i.castSucc).symm (col33 i.val (finCongr (n33Rank_eq_extensionRank i.succ) j)) := by
  have hr := rank33_pos i.val (by have := i.isLt; omega)
  unfold exportedN33Columns n33VerticalColumn n33Rows col33 verticalCorrectionColumns correction33
  simp only [decodeCorrectionData, dif_pos hr, map_add]
  congr 1
  rw [n33Sparse_eq, decodeColumn]
  conv_rhs => unfold decodeColumn
  simp only [map_list_sum, List.map_map]
  apply congrArg List.sum
  apply congrArg (fun f => (rawCorrection33 i.val j.val).map f)
  funext t
  rcases t with ⟨a, b, z⟩
  simp only [Function.comp_def, decodeTerm, Finsupp.domLCongr_symm, Finsupp.domLCongr_single]
  congr 1
  apply Fin.ext
  change a % n33Rank i.castSucc = a % rank33 i.val
  rw [n33Rank_eq_extensionRank i.castSucc]
  rfl

private theorem n33Differential_transport (i : Fin 5) :
    (n33Rows i.castSucc).toLinearMap.comp (n33Differential exportedN33Columns i).hom.toLinearMap =
      (diff33 i.val).comp (n33Rows i.succ).toLinearMap := by
  have hd := reindex_liftColumns (finCongr (n33Rank_eq_extensionRank i.succ))
    (finCongr (n33Rank_eq_extensionRank i.castSucc)) (col33 i.val)
  have he : (n33Differential exportedN33Columns i).hom.toLinearMap =
      (n33Rows i.castSucc).symm.toLinearMap.comp ((diff33 i.val).comp (n33Rows i.succ).toLinearMap) := by
    rw [show (n33Differential exportedN33Columns i).hom.toLinearMap =
      liftColumns (exportedN33Columns i) from rfl, show exportedN33Columns i = _ from
      funext (exportedN33Columns_transport i)]
    exact hd.symm
  rw [he]
  apply LinearMap.ext
  intro x
  exact (n33Rows i.castSucc).apply_symm_apply _

private theorem n33Augmentation_transport :
    n33Augmentation.hom.toLinearMap = ringRowsAugmentation.comp (n33Rows 0).toLinearMap := by
  apply Finsupp.lhom_ext'
  intro i
  apply MonoidAlgebra.lhom_ext'
  intro g
  apply LinearMap.ext
  intro z
  change n33Augmentation.hom (Finsupp.single i (MonoidAlgebra.single g z)) = _
  change (Representation.freeLift (A N33).ρ (fun _ : Fin 1 => 1))
    (Finsupp.single i (MonoidAlgebra.single g z)) = _
  simp only [Representation.freeLift_single_single, Representation.trivial_apply, smul_eq_mul, mul_one,
    LinearMap.comp_apply, Finsupp.lsingle_apply, MonoidAlgebra.lsingle_apply, LinearEquiv.coe_coe, n33Rows,
    Finsupp.domLCongr_single, ringRowsAugmentation_single]

private theorem solution_of_checked_differentials
    (h0 : Function.Exact (diff33 0) ringRowsAugmentation)
    (hs : ∀ n ≤ 3, Function.Exact (diff33 (n + 1)) (diff33 n)) :
    type_of% @OMA.S_mo_288986.main := by
  refine solution_of_N33_columns exportedN33Columns ?_ ?_ exportedN33_witness exportedN33_detector
  · exact exact_of_linear_ladder (n33Rows 1) (n33Rows 0) (LinearEquiv.refl ℤ ℤ)
      (n33Differential exportedN33Columns 0).hom.toLinearMap n33Augmentation.hom.toLinearMap
      (diff33 0) ringRowsAugmentation (n33Differential_transport 0) n33Augmentation_transport h0
  · intro i
    exact exact_of_linear_ladder (n33Rows i.succ.succ) (n33Rows i.succ.castSucc)
      (n33Rows i.castSucc.castSucc) (n33Differential exportedN33Columns i.succ).hom.toLinearMap
      (n33Differential exportedN33Columns i.castSucc).hom.toLinearMap
      (diff33 (i.val + 1)) (diff33 i.val) (n33Differential_transport i.succ)
      (n33Differential_transport i.castSucc) (hs i.val (by have := i.isLt; omega))

-- Nonzero coefficients of each generator raised to powers -2, -1, 1, 2.
private def coefficientPowers : List (List (List (ℕ × ℤ))) := [
[[(0,1),(1,-2),(4,3),(13,-4)],[(0,1),(1,-1),(4,1),(13,-1)],[(0,1),(1,1)],[(0,1),(1,2),(4,1)]],
[[(0,1),(2,-2),(8,3),(26,-4)],[(0,1),(2,-1),(8,1),(26,-1)],[(0,1),(2,1)],[(0,1),(2,2),(8,1)]],
[[(0,1),(3,-2),(12,3),(39,-4)],[(0,1),(3,-1),(12,1),(39,-1)],[(0,1),(3,1)],[(0,1),(3,2),(12,1)]],
[[(0,1),(5,2),(7,-2),(14,-2),(16,2),(23,-2),(25,2)],[(0,1),(5,1),(7,-1),(14,-1),(16,1),(23,-1),(25,1)],[(0,1),(5,-1),(7,1),(14,1),(16,-1),(23,1),(25,-1)],[(0,1),(5,-2),(7,2),(14,2),(16,-2),(23,2),(25,-2)]],
[[(0,1),(6,2),(10,-2),(15,-2),(19,2),(33,-2),(37,2)],[(0,1),(6,1),(10,-1),(15,-1),(19,1),(33,-1),(37,1)],[(0,1),(6,-1),(10,1),(15,1),(19,-1),(33,1),(37,-1)],[(0,1),(6,-2),(10,2),(15,2),(19,-2),(33,2),(37,-2)]],
[[(0,1),(9,2),(11,-2),(27,-2),(29,2),(36,-2),(38,2)],[(0,1),(9,1),(11,-1),(27,-1),(29,1),(36,-1),(38,1)],[(0,1),(9,-1),(11,1),(27,1),(29,-1),(36,1),(38,-1)],[(0,1),(9,-2),(11,2),(27,2),(29,-2),(36,2),(38,-2)]],
[[(0,1),(14,-2),(16,4),(22,-2)],[(0,1),(14,-1),(16,2),(22,-1)],[(0,1),(14,1),(16,-2),(22,1)],[(0,1),(14,2),(16,-4),(22,2)]],
[[(0,1),(17,2),(23,-4),(25,2)],[(0,1),(17,1),(23,-2),(25,1)],[(0,1),(17,-1),(23,2),(25,-1)],[(0,1),(17,-2),(23,4),(25,-2)]],
[[(0,1),(15,-2),(19,4),(31,-2)],[(0,1),(15,-1),(19,2),(31,-1)],[(0,1),(15,1),(19,-2),(31,1)],[(0,1),(15,2),(19,-4),(31,2)]],
[[(0,1),(20,2),(24,-2),(28,2),(32,-2)],[(0,1),(20,1),(24,-1),(28,1),(32,-1)],[(0,1),(20,-1),(24,1),(28,-1),(32,1)],[(0,1),(20,-2),(24,2),(28,-2),(32,2)]],
[[(0,1),(21,2),(33,-4),(37,2)],[(0,1),(21,1),(33,-2),(37,1)],[(0,1),(21,-1),(33,2),(37,-1)],[(0,1),(21,-2),(33,4),(37,-2)]],
[[(0,1),(18,-2),(20,2),(28,2),(34,-2)],[(0,1),(18,-1),(20,1),(28,1),(34,-1)],[(0,1),(18,1),(20,-1),(28,-1),(34,1)],[(0,1),(18,2),(20,-2),(28,-2),(34,2)]],
[[(0,1),(27,-2),(29,4),(35,-2)],[(0,1),(27,-1),(29,2),(35,-1)],[(0,1),(27,1),(29,-2),(35,1)],[(0,1),(27,2),(29,-4),(35,2)]],
[[(0,1),(30,2),(36,-4),(38,2)],[(0,1),(30,1),(36,-2),(38,1)],[(0,1),(30,-1),(36,2),(38,-1)],[(0,1),(30,-2),(36,4),(38,-2)]]
]

private def powerSlots (z : ℤ) : ℕ :=
  if z = -2 then 0 else if z = -1 then 1 else if z = 1 then 2 else 3

private def powerTerms (i : Fin 14) (z : ℤ) : List (ℕ × ℤ) :=
  (((coefficientPowers[i.val]?).getD [])[powerSlots z]?).getD []

private abbrev wordBase : ℤ := 1208925819614629174706176

private def wideDigits (c : ℕ → ℤ) (start len stride : ℕ) : ℤ :=
  (List.range' start len).foldr (fun i acc => c i + wordBase ^ stride * acc) 0

private def sparseDigits (ts : List (ℕ × ℤ)) (start len stride : ℕ) : ℤ :=
  ts.foldl (fun acc (i,v) =>
    if start ≤ i && i < start+len
    then acc + v * Int.ofNat (1 <<< (80 * (i - start) * stride))
    else acc) 0

private def multiplyWordCode (x y : ℕ → ℕ → ℕ → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let x₀ := x 0 1 1
  let y₀ := y 0 1 1
  let y₁ := y 1 3 1
  let y₂ := y 4 9 1
  (x₀ * y₀,
   x₀ * y₁ + x 1 3 1 * y₀,
   x₀ * y₂ + x 1 3 3 * y₁ + x 4 9 1 * y₀,
   x₀ * y 13 27 1 + x 1 3 9 * y₂ +
     x 4 9 3 * y₁ + x 13 27 1 * y₀)

private def wordCodeComponent (v : ℤ × ℤ × ℤ × ℤ) (start _ _ : ℕ) : ℤ :=
  if start == 0 then v.1
  else if start == 1 then v.2.1
  else if start == 4 then v.2.2.1
  else v.2.2.2

private def evalWordCode : PcWord → ℤ × ℤ × ℤ × ℤ
  | [] => (1,0,0,0)
  | (i,z) :: w =>
    multiplyWordCode (sparseDigits (powerTerms i z)) (wordCodeComponent (evalWordCode w))

private def wordCode (c : ℕ → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (c 0, wideDigits c 1 3 1, wideDigits c 4 9 1, wideDigits c 13 27 1)

private def powerEligible (z : ℤ) : Bool :=
  z == -2 || z == -1 || z == 1 || z == 2

private def checkWordCode (w : PcWord) (bits : List (List ℕ)) (i : ℕ) : Bool :=
  if w.length ≤ 15 && w.all (fun x => powerEligible x.2) then
    evalWordCode w == wordCode (packedTableAt (tableBlock 17 bits i))
  else (evalPcTableFast w).val == packedCoeffAt bits i


private def checkPower (i : Fin 14) (z : ℤ) : Bool :=
  let table := (smallPcPower i z).val
  let f := sparseDigits (powerTerms i z)
  let g := wideDigits (tableAt table)
  (f 0 1 1 == g 0 1 1) && (f 1 3 1 == g 1 3 1) &&
    (f 4 9 1 == g 4 9 1) && (f 13 27 1 == g 13 27 1) &&
    (f 1 3 3 == g 1 3 3) && (f 1 3 9 == g 1 3 9) && (f 4 9 3 == g 4 9 3) &&
    table.all (fun x => decide (x.natAbs ≤ 8))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem powers_checked (i : Fin 14) (z : ℤ) (hz : powerEligible z = true) :
    checkPower i z = true := by
  simp only [powerEligible, Bool.or_eq_true, beq_iff_eq] at hz
  rcases hz with ((rfl | rfl) | rfl) | rfl <;> fin_cases i <;> decide +kernel

private theorem powerTable_bound (i : Fin 14) (z : ℤ) (hz : powerEligible z = true) (j : ℕ) :
    (tableAt (smallPcPower i z).val j).natAbs ≤ 8 := by
  have he := powers_checked i z hz
  have hall := (Bool.and_eq_true_iff.mp he).2
  change (smallPcPower i z).val.all (fun x => decide (x.natAbs ≤ 8)) = true at hall
  unfold tableAt
  cases h : (smallPcPower i z).val[j]? with
  | none => decide
  | some t => exact of_decide_eq_true (List.all_eq_true.mp hall t (List.mem_of_getElem? h))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem multiplyWordCode_formula (s t : CoeffTable) :
    multiplyWordCode (wideDigits (tableAt s)) (wordCodeComponent (wordCode (tableAt t))) =
      wordCode (tableAt (tableMul s t)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    simp only [multiplyWordCode, wordCodeComponent, wordCode, wideDigits, tableMul, wordSplitTable,
      List.range'_succ, List.range'_zero, List.foldr_cons, List.foldr_nil,
      List.map_cons, List.map_nil, tableAt, List.getElem?_cons, Option.getD_some,
      List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceBEq,
      Nat.reduceEqDiff, if_true, if_false, Bool.false_eq_true]
    ring

private theorem multiplyWordCode_powers (i : Fin 14) (z : ℤ) (hz : powerEligible z = true)
    (rhs : ℕ → ℕ → ℕ → ℤ) :
    multiplyWordCode (sparseDigits (powerTerms i z)) rhs =
      multiplyWordCode (wideDigits (tableAt (smallPcPower i z).val)) rhs := by
  have h := powers_checked i z hz
  simp only [checkPower, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,_⟩
  simp only [multiplyWordCode, h₀, h₁, h₂, h₃, h₄, h₅, h₆]

private theorem evalWordCode_eq (w : PcWord) (hw : w.all (fun x => powerEligible x.2) = true) :
    evalWordCode w = wordCode (tableAt (evalPcTableFast w).val) := by
  induction w with
  | nil => decide +kernel
  | cons x w ih =>
    obtain ⟨i,z⟩ := x
    have hh := (Bool.and_eq_true_iff.mp hw)
    rw [evalWordCode, evalPcTableFast, ih hh.2, multiplyWordCode_powers i z hh.1]
    exact multiplyWordCode_formula _ _

private theorem tableMul_bound (s t : CoeffTable) (k : ℕ)
    (hs : ∀ i, (tableAt s i).natAbs ≤ 8) (ht : ∀ i, (tableAt t i).natAbs ≤ k) (i : ℕ) :
    (tableAt (tableMul s t) i).natAbs ≤ 32 * k := by
  unfold tableAt tableMul
  rw [List.getElem?_map]
  cases hx : wordSplitTable[i]? with
  | none => simp
  | some terms =>
    let xs := terms.map fun (a,b) => tableAt s a * tableAt t b
    have hlen := of_decide_eq_true (List.all_eq_true.mp
      (show wordSplitTable.all (fun a => decide (a.length ≤ 4)) = true by decide +kernel)
      terms (List.mem_of_getElem? hx))
    have hb : ∀ u ∈ xs, u.natAbs ≤ 8 * k := by
      intro u hu
      obtain ⟨⟨a,b⟩, _, rfl⟩ := List.mem_map.mp hu
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hs a) (ht b)
    exact (sumAbs_le xs hb).trans (by
      rw [show xs.length = terms.length by simp only [xs, List.length_map]]
      exact (Nat.mul_le_mul_right (8 * k) hlen).trans_eq (by omega))

private theorem evalWordCoeff_bound (w : PcWord) (hw : w.all (fun x => powerEligible x.2) = true)
    (i : ℕ) : (tableAt (evalPcTableFast w).val i).natAbs ≤ 32 ^ w.length := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => decide
    | succ i =>
      change ((List.replicate 39 (0 : ℤ))[i]?.getD 0).natAbs ≤ 1
      rw [List.getElem?_replicate]
      split <;> decide
  | cons t w ih =>
    obtain ⟨j,z⟩ := t
    have hh := (Bool.and_eq_true_iff.mp hw)
    simp only [evalPcTableFast, unitTableMul, List.length_cons, pow_succ]
    rw [mul_comm]
    exact tableMul_bound _ _ _ (powerTable_bound j z hh.1) (fun j => ih hh.2 j) i

private theorem wideDigits_compare {f g : ℕ → ℤ}
    (hf : ∀ i, (f i).natAbs ≤ 37778931862957161709568)
    (hg : ∀ i, (g i).natAbs ≤ 128)
    (start len : ℕ) (h : wideDigits f start len 1 = wideDigits g start len 1) :
    ∀ i, start ≤ i → i < start + len → f i = g i := by
  induction len generalizing start with
  | zero => intro i hl hr; omega
  | succ n ih =>
    change f start + (1208925819614629174706176 : ℤ) * wideDigits f (start+1) n 1 =
      g start + (1208925819614629174706176 : ℤ) * wideDigits g (start+1) n 1 at h
    have hfg : f start = g start := by
      have := hf start
      have := hg start
      omega
    intro i hl hr
    by_cases hi : i = start
    · simpa only [hi] using hfg
    · exact ih (start+1) (by omega) i (by omega) (by omega)

private theorem wordCode_coeff_eq {f g : ℕ → ℤ}
    (hf : ∀ i, (f i).natAbs ≤ 37778931862957161709568)
    (hg : ∀ i, (g i).natAbs ≤ 128)
    (he : wordCode f = wordCode g) (i : ℕ) (hi : i < 40) : f i = g i := by
  by_cases h0 : i = 0
  · subst i
    exact congrArg Prod.fst he
  by_cases h1 : i < 4
  · exact wideDigits_compare hf hg 1 3 (congrArg (fun t => t.2.1) he) i (by omega) h1
  by_cases h2 : i < 13
  · exact wideDigits_compare hf hg 4 9 (congrArg (fun t => t.2.2.1) he) i (by omega) h2
  exact wideDigits_compare hf hg 13 27 (congrArg (fun t => t.2.2.2) he) i (by omega) hi

private theorem checkWordCode_sound (words : Array PcWord) (bits : List (List ℕ)) (i : ℕ)
    (h : checkWordCode (pcWordAt words i) bits i = true) :
    checkWordCoefficients words bits i = true := by
  unfold checkWordCode at h
  let w := pcWordAt words i
  change (if w.length ≤ 15 && w.all (fun x => powerEligible x.2) then
      evalWordCode w == wordCode (packedTableAt (tableBlock 17 bits i))
    else checkWordCoefficients words bits i) = true at h
  split at h
  next hh =>
    have hn := of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1
    have hw := (Bool.and_eq_true_iff.mp hh).2
    have he := beq_iff_eq.mp h
    rw [evalWordCode_eq w hw, funext (packedTableAt_eq bits i)] at he
    have hl : (evalPcTableFast w).val.length = 40 := by
      cases w with
      | nil => rfl
      | cons t w =>
        obtain ⟨j,z⟩ := t
        simp only [evalPcTableFast, unitTableMul, tableMul, List.length_map]
        rfl
    have hr : (packedCoeffAt bits i).length = 40 := by
      simp [packedCoeffAt, unpackCoeffTable, binaryCoeffTable]
    change ((evalPcTableFast w).val == packedCoeffAt bits i) = true
    apply beq_iff_eq.mpr
    apply List.ext_getElem (hl.trans hr.symm)
    intro j hj hk
    have hj' : j < 40 := hl ▸ hj
    have hb : ∀ a, (tableAt (packedCoeffAt bits i) a).natAbs ≤ 128 := by
      intro a
      rw [← packedTableAt_eq]
      exact packedTableAt_bound _ _
    have hf (a : ℕ) := (evalWordCoeff_bound w hw a).trans (show 32 ^ w.length ≤ 37778931862957161709568 from
      (Nat.pow_le_pow_right (by decide) hn).trans (by decide))
    have hx := wordCode_coeff_eq hf hb he j hj'
    simpa only [tableAt, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk, Option.getD_some] using hx
  next _ => exact h

-- Put each short coefficient in its own lane before multiplying the packed integers.
private def separateDigits (width stride group bits : ℕ) : ℕ :=
  let n := 18 * stride
  let repunit := ((1 <<< (32 * n)) - 1) / ((1 <<< (group * n)) - 1)
  let mask := ((1 <<< (group * width)) - 1) * repunit
  (bits ||| (bits <<< (group * (n - width)))) &&& mask

private def dilateDigits (data start len stride : ℕ) : ℤ :=
  let width := (data &&& 7) + 1
  let bits := (data >>> (3 + width * start)) &&& ((1 <<< (width * len)) - 1)
  if bits == 0 then 0 else
    let gap := 18 * stride
    let groups := if len ≤ 4 then [2,1] else if len ≤ 16 then [8,4,2,1] else [16,8,4,2,1]
    let expanded := groups.foldl (fun x g => separateDigits width stride g x) bits
    let ones := ((1 <<< (len * gap)) - 1) / ((1 <<< gap) - 1)
    let sign := expanded &&& ones
    let magnitude := (expanded &&& (6 * ones)) >>> 1
    (Int.ofNat magnitude) - Int.ofNat (sign + 2 * (magnitude &&& (3 * sign)))

private def rawRepCoefficients (i : ℕ) : ℕ :=
  tableBlock 17 n33Coefficients (i % 512)

private def digitPieces (f : ℕ → ℕ → ℕ → ℤ) :=
  (f 0 1 1, f 1 3 1, f 4 9 1, f 13 27 1, f 1 3 3, f 1 3 9, f 4 9 3)

private def agreeRepDigits (i : ℕ) : Bool :=
  let data := rawRepCoefficients i
  digitPieces (dilateDigits data) == digitPieces (digitCode (packedTableAt data))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem agreeRepDigits_checked : (List.range 512).all agreeRepDigits = true := by decide +kernel

private theorem dilateProduct_eq (a b : ℕ) :
    multiplyWordCode (dilateDigits (rawRepCoefficients a)) (dilateDigits (rawRepCoefficients b)) =
      productCode (packedTableAt (rawRepCoefficients a)) (packedTableAt (rawRepCoefficients b)) := by
  have agrees (i : ℕ) : digitPieces (dilateDigits (rawRepCoefficients i)) =
      digitPieces (digitCode (packedTableAt (rawRepCoefficients i))) := by
    have h := List.all_eq_true.mp agreeRepDigits_checked (i % 512) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    simpa only [agreeRepDigits, rawRepCoefficients, Nat.mod_mod, beq_iff_eq] using h
  have ha := agrees a
  have hb := agrees b
  simp only [digitPieces, Prod.mk.injEq] at ha hb
  rcases ha with ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩
  rcases hb with ⟨b₀,b₁,b₂,b₃,b₄,b₅,b₆⟩
  simp only [multiplyWordCode, productCode, a₀,a₁,a₂,a₃,a₄,a₅,a₆,b₀,b₁,b₂,b₃]
  simp only [digitCode, List.range'_succ, List.range'_zero, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]

private def representativeProduct (a b : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  let c := dilateDigits (rawRepCoefficients b)
  if a % 512 == 0 then (c 0 1 1, c 1 3 1, c 4 9 1, c 13 27 1)
  else multiplyWordCode (dilateDigits (rawRepCoefficients a)) c

private theorem representativeProduct_eq (a b : ℕ) :
    representativeProduct a b = multiplyWordCode (dilateDigits (rawRepCoefficients a))
      (dilateDigits (rawRepCoefficients b)) := by
  unfold representativeProduct
  split
  · rename_i h
    have ha : rawRepCoefficients a = 17 := by
      rw [rawRepCoefficients, beq_iff_eq.mp h]
      rfl
    have h0 : digitPieces (dilateDigits 17) = (1,0,0,0,0,0,0) := by decide +kernel
    simp only [digitPieces, Prod.mk.injEq] at h0
    rcases h0 with ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩
    simp only [ha, multiplyWordCode, a₀,a₁,a₂,a₃,a₄,a₅,a₆, one_mul, zero_mul, add_zero]
  · rfl

private def checkRepCode (i j a b : ℕ) : Bool :=
  representativeProduct i j == representativeProduct a b

private theorem checkRepCode_eq (i j a b : ℕ) :
    checkRepCode i j a b = checkPackedProduct n33Coefficients i j a b := by
  simp only [checkRepCode, representativeProduct_eq, dilateProduct_eq]
  rfl

private def checkBoundedProduct (bits : List (List ℕ)) (n i j a b : ℕ) : Bool :=
  checkWordProductFast bits n (i % 512) (j % 512) (a % 512) (b % 512)

private theorem checkedReps32
    (hword : ∀ i < 16 * n32Coefficients.length, checkWordCoefficients wordsN32 n32Coefficients i = true)
    (hrows : ∀ i < 16 * n32PairRows.length, checkPairRepRow (checkBoundedProduct n32Coefficients 13) n32PairRows i = true) :
    ∀ a b, boundedWord 2 wordsN32 a * boundedWord 2 wordsN32 b =
      boundedWord 2 wordsN32 (packedPairRep n32PairRows (a, b)).1 *
        boundedWord 2 wordsN32 (packedPairRep n32PairRows (a, b)).2 := by
  apply packedPairRep_sound _ _ _ ?_ hrows
  intro i j a b h
  unfold checkBoundedProduct at h
  rw [checkWordProductFast_eq] at h
  exact checkWordProduct_sound₂ wordsN32 n32Coefficients
    (checkedWordCoefficients wordsN32 n32Coefficients (by decide +kernel) hword) _ _ _ _ h

set_option maxRecDepth 12000 in
private theorem checkedReps33
    (hword : ∀ i < 16 * n33Coefficients.length, checkWordCode (wordAt33 i) n33Coefficients i = true)
    (hrows : ∀ i < 16 * n33PairRows.length, checkPairRepRow checkRepCode n33PairRows i = true) :
    ∀ a b, boundedWord 3 wordsN33 a * boundedWord 3 wordsN33 b =
      boundedWord 3 wordsN33 (indexedPairRep n33PairRows (a, b)).1 *
        boundedWord 3 wordsN33 (indexedPairRep n33PairRows (a, b)).2 := by
  apply indexedPairRep_sound _ _ _ ?_ hrows
  intro i j a b h
  rw [checkRepCode_eq] at h
  have h := checkPackedProduct_sound n33Coefficients i j a b h
  rw [checkWordProductFast_eq] at h
  exact checkWordProduct_sound₃ wordsN33 n33Coefficients
    (checkedWordCoefficients wordsN33 n33Coefficients (by rw [wordsN33, Array.size_ofFn]; decide)
      (fun i hi => checkWordCode_sound _ _ i (by simpa only [pcWordAt33] using hword i hi))) _ _ _ _ h

private def checkSquare32 :=
  checkSparseSquare rank32 complete32 3 (packedPairRep n32PairRows)

-- Certificates index the remaining negative terms as the positive terms are consumed.
-- Columns with the same index sequence share a certificate.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def pairCertificates33 : List (List ℕ) := [
[149509,0xf7806,22532,45060,0x15495710ca6b29f7f0e28d423b6492ae6dad933827,0x60a8a2b25778aae94677c019,0x10972836416dca9e0cba5d3701b,0xf63e8166c3e13a37c0e60821e3e5ea0822,0x109728227daea236f9a3ad3701b,0xa7156ea39dfd0cf814,0x61ce8d5c7c856357495a2019,0x2da11235e20cb160095a2019,0x37caba100c,0x35a69f7fcb80f,0xa1935ad880d,0x3bc949175280f],
[0x87e7272d4e80f,0x76a47148f069e012,0x56752e042d4010,0x9c8d514487e7e012,0x3d0e0cca2ec010,0x41919e1abbde5012,0x2df7f2200c,0x544bf3900c,0x11cfa47a4d2ec076f0957f8edfa2ce301214c7ab110089e27d9772b58fe67e3a6216aec88914ff62bfab8fa94021ba2a5319ea227c94cddfa427a71436e8decb65dd95b2755acd0122cb9b118ca75be6171933100a9a78afea1b53b5b61128ce5e48b42d560e8098d9b484964b4e1a0bced3759ca20558a3d9bf414dc0ef0b807e997027b9b7ec876f8fb916ab9e974d793eab74a3681a64f9104df8089faf3ea7452f5e9aac0e6912db18b7d0941953848b047330991c519b3fe159da30bb440141e07bbd0ae6c9d81e3601c9c3e6a534328ac08f8903,0x1ccef8cd9806c95e0440cb29e34d810cf8454e3b97cb757a7beafaf61e2900323ce23ec56e56ac140aac12549274e47f7689c2dd299a38bb6e22728f3025fea21480af6a6837a599d55ee0b0da881ce2d3fa84917211b044e40948160d28e2e16b0974314dd99e79bc15397bec19e3f81f0c94802f9c2b4ef553bb3955a9ac1c4c10dda10eaf547810a6307381286a99fe3fc6d52b65bbe03eb58fbc098ca,0x607d3b5610ffe75f5e9ab461136f07199a22a4c8b41212c2f53539d661921cff261f1e35a94e55c1d36f22aa3959a2eebe3d7534e8372b507e62130d64af2bcd78827791dccd6b3d199ca4ea337bb3970b080ca1d72a33943310e36329bf2771105b6726611719f4ee3dbbff16a06c834f546741d3b1b744058d89c0d7768016c443f18336a8956f97c1c452d220afbdbcb7061bc14e84efa855a49eee1de543b4ee028702c967568d6,0xbe5b9fa7f65edf7c802af9bdb9292a585b3f2f855a0dfe94c73f6b6ba06e3ffc58752c0d47baf4a359c1a4a1a106f36a041916cbade7c1abf91178d9521cf4861,0x523c7dcb6328c9f08632a78e318a57eab0131ce521a6c4b3c282b3a28b420bed6d3a95f4f52bf478547d86c8f66467ef0d9c1cd65457404acff06d553428e388798d174db9989e586b,0x839c6a21e1db68974a11ee1e8941a3d22769f404a534787190dc0e71a2be791bf021c209a6301a789506fd1909f82e8f6c0f5f1f035043add280ed691157a304fff3645aff47367f3b4d82a98663a33116876e948ca38736687f,0x1dac5b940ec5b663c78c5f844828b212e37d5cf69012948ecbdf4f05e70b210aaffa8af0305b06745957f6280e78d46ff966d857cd8ba9061a23939f6d503d5ff43dbd6e7a0d3978d7d959604489a8ef688d81025610c3b38f294cd882,0x1324203a5a98c1bdf8a57885ab1603c2f06c8c332138a6407cf1dc4001a477ae56a1ca5f145762c83a3872e91a4f893773f33150341644841df9ebcf6f0003b4eaa3ea21aa278a332e5ac558a1e49aca59975d51765d07c],
[0x50533fbd71ee36251e4b283ddae62be2156766be0a3e075665ace09d4a5de8a1c52322c07712d4953efae73789a8fc2f0c3d51d98995cfe6f18d3e3e5e043eb0ca3b93d8a6224d2a8cab67e764d122a840ccd613cd0bd33fd87f,0xbe69134f50ee9eb430291558ffdfcf3659454da5bd71a67d71df33be5dfd771c60a33b3ff981491b340cb80e402f101a652a890465512c7ce286f5ee3f3834861,0xac2524aaf9d94085f743f64e7bec2f65b77e92d304194824fb034c71546036,0x721b49136dbc5611cc05192504bbb44cac6887c1996d94879cb18f7a186f9262f6160e968758bed912b846,0x1ad78b224210b86e08abbe4f848514db460239f54b9a97d16e3adac02ae2581c0f0ddd4b3acc59c4739562ba049,0x96bb24a3194f04c4c47748f1428a9bf4888ee0b801f82deaa54f1f36325a52f45233747f03f,0x1b304f0193ed49e503c2bb835a9797020bae95797e7079cf071c5dd67d767fcfb6b2bd9bd8c37c87db64dafa049,0x11dfef6bb79791859b41de9673993115ed687b2bea0afc643b80469c43a7257cb89035bde6500842,0x226c1e16a1601827e473c4c2d8bcfa4e4b21f12c5ac31b10e96c5318355745628f08fc6d57910a4cfeb75ed2049,0xa608344cfb8b5da259346d6187acc844436025,0x4ab5ff37b8d41c7c85d8f35cef89140bf0e025,0x136009da4f21b66b898cabb5c862fbada11e4d037aecf9d3b02f,0x71b17f0aeacf1e0e0151f267d24932e3719dae37bbe4be46a646f26033,0x181b4ef0e60edd3dd6856efd9e5bef41e0021dd65029,0x6665ed28bd48a9b2bd31ae4ba8ec7b3c21cd04841029,0x6ede2f6a132ebea65fe0561a57290b5bde3051c2861d4ab1d5d541033],
[0x2d6d76bf40ca864985e917dcea07ec1b718ba4b9317b5d5c86fdc22033,0x3182fe94eed87bc074c5478db7fecacd91cc568b28d0f6ead3bf75589c0fd9a8de3aa04d89840,0x43e2a13af9eb9b6e0aa6495a37ab2c61735f4abf9d9a4e31f688af0d59d836,0x3121a8137cc199197100596a4d5b1ce6e4cc4ab2dfa22704ed4a5099517231f74206037929840,0xfbc1ad31088f2f781484056ccd96ea29a32cc29d4fc0552ff7d36f1d5d836,0x4ce2401e492fa20bad614774c5352809dbb75015f0e563ee611319d3d9199b245e55d29149840,0x13e093361468fff48082666528bcab36b70de65913fd1872a702f,0x98978169441c2dd245a452b5bf1ff9273b7c195d33661a60302f,0x368e1b3c9b2e69d2950cc8b5bcb6fe561bf599220083999fda5c216033,0x5d73d06df120c010cbe3690b7b8ecc7db474fc616591891c75f0f2e18cfac071cea93befc9840,0x71b17f0aeabdfa11ff44ef2013aad4c55ba9e99a81420c4935ac9a2033,0x1814557a2a63b0ed81d2521b862c4f4079d121875029,0x665ecf047b42fe65cdffa894678b6521abe8fcb71029,0x6ede2f6a1279c1d8cfb9ab5a724a4af6900cf94898baabc4e7dcd2033,0x63e2188878faea8cc41e5d75efe001f,0x3be682f9d8cddd4b4ca64f69aea7e820724c5826],
[0x9841405585f7058ba37e845222b081f,0x1af64c9f6484516f813c03619f0504ff5a6d8826,0xa700ef3414a0ac6245a15d365c7eb719e4eb5826,0x11fe39a389ebc93f70a49428b81e70aade52fa92fa9e78d74402f,0x44b1f660c6ff49fe82593645e8c3efaf1f7648a9828,0x1ffdf783bcd8bc1fc02947171162476304b0025,0xa44ce2eb498b50119f57e30ef0f112644df47dd828,0xb57504b0a9a40a1ba484af7eed6779ba568ae8010314e484e82f,0xe8e39037b63c4eff4804ca894219567ae9e5db049647697a802f,0x38afa55d0ab75eacc1c18d720cb9f87d7fc39c99828,0x106305207ff6cf71768e26dc04d80ac0b5306f1abf26c7482f02f,0x22b941c17e0f31bd5b2686717405e5ddf688f131828,0x982898aa78df2b4c269edc1b2be31420086ba61186d53f98702f,0x2d0c8c06a1232579432a78fc624a55950b70025,0x6a70b3036fac2a57374818,0x7f3c642fc399c24a37001551381d],
[0xf864769148b1352d64b8819,0x77d67af3763cdfe4e8fab0e9581d,0x1a2a6fa95f5087c3f9b1b1f74901d,0x53f502d228f03183c5c6c819,0x2377903318bc36d2c987791d6981d,0x2f28f5564740e2ff1ae49021abec093f022,0x24e174500a682254fe9730bcf0b01e,0x2d769d1521a70879ca8fb67359f2ee3f822,0xf1582baf1d8393ca5c4cac0b2701e,0x3ff8ed4d41b019c0c83bdbeab9fd581f022,0x28390b39d9e7b5e525aac32a72f01e,0x193a34080fa8ac9528697e81a,0x39a8541fc7da9b88f26c27b881a81e,0x4340287c2806a79dee1f927043701e,0x4673422f9bd2d30f5a298b2bc4c182df022,0xe1072d9954a52f05b5e85c199a81e],
[0xf13e170e37d19358560fda3beb02bbf022,0x8eef9009b5fa9b84678818,0x794ee137920ba3894e659e3a8f1926d4a38a6f0021299dc92aaaa2de543230d172bbedb2fbed4cfec3df908da4d71e99b1b1c7945a056e3b2ca6ea02fe72babf98de34306fb67a9e121e7bc734afec2aa05d40e674e27786cbb021cb37a9c726f486fbf6f1a71f4cccd545ac9af0438c41f55293f6bb4ebdbaba3c7f78e59148c3f1868ef1821d90b31dcdeb5c8c2748a7335bc625c4fc9b923c39795d10e05b372fbe37c621920cd64e7392480e38a06ba3c8c237c33090f10b4c7f6979c01b01c781182b162bbffc8073c5645ea037302bf02b3cb7a2d982032389bebc3209379d0f6dd01e4d8086fdf4327cde87ebccb4d5523849b9ebe15c026709c247af1cfdcd4ac129f770539bef041eabf15a31b139ffe5a2c9e8a62411b79cbc91a0cc13702a5bd337451690c0f7621344fbbc92fbda02a653e90f0a5d8e64a75ce7805a54efad0c599b8fcfbfc4625cb5ad1425eacecf9bedd2f56b30b1804f1336546e1f1afcd1e0ca3b4a9f5a0d7a9a18c9de359d0981fe630c88821c097b37fb549f08c9104f10ed36f7b8e76356062543e46149e85ad107756dcc9350a8ee87e6cbfeca1d66658a2b8b983d8d6209980ede214435d6ad51f39645b6dc9027bd9f50a693d41cbdadcbbc51b548a765688380c66733652165c8f36f58db7041bbdb9fbe30b14224e6e016523551ef53a3bd0b699b02461d40f311e9323e753dddeb43949799e3360e142aed344804a0987f0f3afd1019e038400645d2e4eb6a4af6123e53312a43d5d6b60dcdf4a4c24907134992cd693933031275e860464c58a0eed30689f0b0a33e7c959dc1850d0dc09fe575999ed3e726eef711b9b7c83bad6615f2e1bae715ac06c208ae40a488b377da9df32957efbadfb886ae0a01a80bd69b16399847e1c9e10e34580bca5c8d554ecb1a1e3bdecd219804a6c91bc1da28428a7616a497f700a866945aeb85c967f0a001345fee2412cac7e3daf348cf4bcbcabe54cb8b00c1d6240cd1b625cf1ebf9a2f1768c7bdc176aaf59170b3030f234c058aaffd68bd7760ac2b5c52bb7bda7a2f1cf061097afa9f6a82ced20bbc1003478e1e25f05cce87392d891235a922bfc29d82ecfc488bd4636f337f73d97abe04b90dc45f1bea5a24e3ae9ed22858be25abd0a3294ec645c67bf5da323a0906e0489da4176b57eea2eb5076cdf1e53f0f45e4a51975efb171d74e715b68ca27bdc353d4eac012499582e43b0dee19beb8b86ee6fddbd454e439a273985256f06bf3872955bd6e4e80ef8f6977b53ad950dc5fe0d10894729f008e13c444d20056340dcef9798615b126ed7b9d6d3d4de7ce87fb7430fc6c35a53655b890176170d38ec62b17248117b94c66203d22a3645754f76493dd4a03d1dabaf01793121b456fcb764b574c1833a3e733ba56bbbfb2c11b2412e7376cf9286f0f4d3a607a0603aa668abe33f923eb412032fdf9019f827b6373a0031ba46e4cd32dc891f2be79b2bf852df46bfe9fc9c2958b2561439c123012a7ae0cb732ea8509e4200615d3f0336fdc9eb25f923090dbf03d8694355c7f291509662c64b5cd8d2a3124ebfd8db37d1652d0f54fecff2ac21a669d2285c8a0ba2d42cce878327f48f90e0e3d8ee414a7b9a82a20ee5626892d9bbea3e1a3f3174ce3e017f80a8622f7b49a9728a9fd9630a6a4e79d3863fa0b201b7c73b35db830d9c4dc1488ff0f8dcd036f917d30f3a4b48bd610e91913165a49c44138cd1b2e91b8103a7067c5229708ad7dc2219c0ed1a2672270c6c45a8b182415c29b14ef6a69db59e828f8902c496,0x35227bc7154746682b6ca5b9021433d350994f606d164c5626db4e9dd5fc5a94c3eb7e1bb4e8b1513b7af3f18d93618eb826a8f2b34295263ec93e92481655f1ce510f872945002b862e03e73db377c5e5c14cce8e21c8ae9f086b0dc4658cf7e48d71e795f6bde8c86a9be192f5292272b5d862d19b7285fac268340700ffbc4e2b6ef6f3e17798b6830445cb0c2d198dad25c3e3d6af530a4665578116639a6a512c7c684a1381614423a0eb0c2b30c30bab72640c6ee75acfb9ec1b67b61d58fe37749dfe2786b3cf66c24f3f1603aa3b7b9c6fd955ef33cb79852a33bd3657e40c8730f2cb30b27f255066c96787a7bf9ac0ba23dfe0b6de46e0d5dadb86489a895c8ec400f4750e061cba7f68d27be9809aa50ab59ebb0f7fa310c71997bf737e69984d211d35b7cbaba343c137d74464fb7573733757322bd53bb31bfdde8e45637c41519ee5e98125a70ef1202a918aea05e8b4e030690fa1b1a3588c12ae03cfca8dfc3a3955ff324668a6df0d066d6fd60342afbeb249f2f3eaeaf638db0f4de27b7656fda94627f8cbd4dd92af3b7b070a353b9bb8b81e70286f056d457b3d2831a7106288125703ba854eb1b2126f668fd8887faa3f5842205a3feea35f0e567a8f10303b4db3a7d8da8c8c0f30aba844d077bad1de489e512ef3736745002437dc9b85b2948dce564445308d433174445a3b3eaf85a0519028d3b8cd84ec1bfd438c7e290cbcf2b3434961719b502130c8b3f2e68f94107a4cd66547508dc52ceee5e531087197c4324e5aadf923381eb560198f6cd2ac833979a99626cf5ecc851b885288d9ed52b10b0ebfd58abb85fdd1424d7ae9e7f9d94c752ae0ad5a7f48420cf1f62576eeb17a91093665c3fd831770e4c4c22d643fb47678d23e983db2684a8be20182786bad75761a3ea34d40e0c14807204eaa188f4cad749990d1adea96bb22edbad52e5c574e94087bcf2ce8015fdf8e2db76e29aa10f1111ea3ced47b92fd51b9dac6fc2304d331efbe88d57717869ce9c681ede69d780e52201790d91d97d653631e0185f6847e54ee9a9cd3c0c07b70bae66b94df314b7d91696b62a7f1898339d20834b14a062e324740aac16ac50d64d7d61e92bbbc72f46b93a29c5925e5646123295ef5c86af2eb2fdaedd3ed7e74660dfd6324e895084fc1c165ad15855c1c1bd9a5ec652ed693623a6b6cde412880cab3e46153b48c429d232bef7eea3af9a1c33922681210994b9eb2252d339214fb96ad1f3bea8865f1c9a50a40dfee0b660f0ab62a2ca07e03175426bab04168ed96083be7279ad1193fca9e4b21c28f76a510005dcc54282eeeff9531369b01e38c32ce47630c215e9b2a03c28dc7f37f11a9e5ee8a1fead0a385539cadc672d360042f91666c0642e97d003b22e4976f8b10da461858c62198ec7058a4289ad837f4c4907d7c69cb1ff978bedebdfe281fb6c532aacfcf01166d194e77cac131567b0018ffad198c9caf4b329de531609f68c31dda9c7e6a5d8757650e3eebb24971841866878984aec0f7cf2fa6dec7a6ab787933577a8027b56ce16916dae19842baaf21dab02578b91a233fe1d64d7b8fab74cb5a3a34799d8de8e7ef7ef32f73a0f4fd5c89def94e4d4df8361c42282d56d0663f666fd5c9354429ec5e0a14bef778de44ffd2e8436e2b1766e8a7964641934d99a22d07af7a3354ee6e7a8d00e3c22ba6366ef5f55bce3c4877567a065a07ebf92508d516bfe3bc7e92d72ddc4daff57242d0a678d72955e43d797c8c980f7d1a5dc44555a77e9a6e0a431d9672757b616e0df7306972c01c7f22ed21030f45c527720696efe8bd64eddbd1795deace1ba81e3797f5bef5f8a7e8f8229998488653334c54d6944e8e97789a9ba8af961fada55749a9a2170c092cdf84515babcd4,0xbe0b572ab648e6dc97c9b6da6876de2d3c7d1ecca979c9824430dd034aaff48817ef52700dd7493bee694b0615edd84c8366cb14f86debad44e5dcf2f1fc83cebb976c808e44ca8d391553c90705fd8bc4fce0ecaf68f258b75851255722aba038d12d2d1e57b11ab62a06984f150188d9a601b41327ebed7ab4b4734af2fb19e156537915732cec650a494cb7c69228772f6cc5fdd5d7bc84987b058b36639c2ce1431be373f130174c0b2ee180f1db87d8cc1a8e5067e0d50b2bcc443f5fb78c624e80e405a1508a565f8fde13654a4dfea98708079e487fbaeba8ca53364b26e51bdae925da79428cd51e838bb4233cf665ce661af9651ed22af110e9a19c30ce83a2b1e3561094a5c8c385bc994ff17ba58fee4085e58a3d3cee0a96bbdf031e459b274b80db90fe1b5ceebadab27d4cf32e54b75bafe11b6a46ebbf05c54413b8c2512bacd479c9ce5c50c52129b0ca3327353964466cf737122bff37c6cf4c01a2b95c058050c5391aa8d2f5a2fc1b6f831139b35a61da996ed7df47d176f85839d6c683dbb5c00ce8835accf01d9b023c091443c7f8d0f9a0b28cca31f9756ad942bd570b9e83b08a22d5ee7d7353d231e146feed217667b8b954aae5821a04082cfef2e3885378d44546a73cdf4ddd13429810d637082c93c17e87f1e6ba9e2c0b4b0cd022d3ed2627fb4e40fb4bb485fccc5241850f1462de6475a7b11a8246506d3ec6caa18f63f0d2682121448830f78f9268947a0270dac8d5c29cb1849c8e9d3454def038aba599b14dcc4c80a769fe20ebab190ceb965e980a6b761bc1bbbe927c75ac197927dcfa041d52ba321179faa8e6344b50d917b520cc49f42269041f1e310fb62a7980feafff6def5ed95064e10cef0014cda11dacd2a12e93c9f38873146ae0ac7bc38a3f472d5b6468a0de0cae0cf9e77da523c34de77faff528704ca5703d0bc297b5babbc84256ea960a2f652eaf4561578b3919b15cee4452c122bbd1c998aa654a194e023c1b7e1f9aca3649156d215fb0d44a34d44d5a238068b1e099d5cb5bf9f68f366f2fb5145ac1cc9992b94007b87508c5feb3bf50c32858e9a296899e9334a5cffd925d9fcaa4da9468b81f77f74cc7b00348472af1efa6ede634b7c04f817ccfb84ee1ae00bcd7c37da6aedb3028c51f330a92cbaa9fcf780cef0b3e7691a71b2830b6e0b5f36c65ef4cc702b69896fde6b7d6ea3b8cf738c37f2808454d5fddb74aaa83752b5b9066c7d0e127cb84b30944a654b2d614381a4fbc4064edc01eca5b89e7c8ed24bb9dd77dfbecd0078a01f787478e2d433aebd6700b5e78bba095f69eca2e41676d8c8e4b00a908b44db4eb6572938afb8deb71b7bf7adaf9eff5dfb309de86c9bd170eebb299f0c3bf61bb04e8cfc3e4272f11ef2214011d18d090a7714b2fbcdf7f8f7dd31a1a8d1cd9f6a2d9c6f3bb98a3debc692261b55368ccc7aa7a2a53d54afe68d8bbd246b0ca6041fa65e57039afdc467b9d22ea9a9fbbad638353f1cb26021333d4428b59298535e02c0f18cb8233329e5e2041e73a8fb40a,0x1ea7f8a89f0718f3ef4dc25c9e9a7ef3665c17786028925a709228d2b288fa76d3e3c28e9869f865ff25055ced5f9228453752687abe39346e1628028c054bcce589ee32ed40a9f312b82ceedb1db621276e9953426e049000a1325a08c2144d14e03f48e40b340c708cfb7f4c68af5091dba296a17aa45439a3f3feedeecce362bf6399e77f886eb434bd458b8965a7bdf1b2580e16ba406c6e80dfaee87a167ecedea69d5e87d1f64ec6899a8279727cb834d96d71dcbaed52285c6f35603486434ddaf2903b4a53483ab677ac8f559edbb766252cf7c4a5beb166b8b19a006ed5e830d5dcf0938741a6e9a2421cf571c3eb7476d862a7eabe4c46d05a56b42bf5a5d37f6365227a1aecf4e2c1ddceae279e008ce8f13d29155228c98aa5037e9253b7a6c00d82336eb8ff459aa9427422d60b77867bdcf722ffc62b967,0x9bd97a9f4929182570f33ad0e155d8cb28fdbc013fdcc646425017c50c9244561fec8adf0f2b975e412a0f7edb9d64a8a4313ce54a447525d4e052429162be836ba0045119698258b9351147996fe88e23a663b79e9e9e018a4a3b4b53d8f1cc5d9670f1782084964303dcdc737563a5a2f6ffb6a77f95b97870596db0e67871a11bd86650c9c68dcd2bf66cadc9b30dfccea917a2549316e2cd25f2ec4403f64d6d307b0b473b01c501b7223215c2cf7aab13c712c1e53b7ef8353858656b83479826a36b1290224bbd9ca34dbabecc6b040fa0337959d60e2fe4f4872be5bca19586670abe054a3c994e221c85feb51b5f3bd42eca026a9450688bd872cd1cb363143df826fd68318c6aa6c9d9d075e196b653798fa7659f00097865e61c5a8b1081d9c3f81a46172c0c90b54a637e5dd83d2bed99423958258243b5b3c8ebcfa613c808c5dc6ffd5f82cf87d15e47b4af500e5d170983851a3024d18a7cdf9931b771c3eee0029563bcd7772c40c21d22e7066476edc5468927fee8c7e442b2d5f1f56577c7064754a23fe8539e3b63ca4cfc2bd246c9bb,0xdfb0bdae2a0bf3c59caa16f4b4ff390f93b6a75b9bed5b656ae5a1cf78d19a0a81f5443a420e234414f41570da518edf3c422f02a2bee1c8223e0219bcffb99a8450d817a6f5937db6e01f642ede1946e8063880391542b011d79400c04e6f18f8e0f726880eb34c927d16a8df79912604f3bbbed17bb3e3105fa250012cb8fff134368d39261d9032dad43488061098e95e2668a27633606e887acecae9a572f2b78bf9c2cf55206ba6734a5fa39f8d94def06e3b5d4a2dd1d0189d7daec56c5a6db0a226d326734af8593ac252df0bfa1620ecb82314174500e8d4b6c81f5e36b826307081e9f2500bf0cfba290233c3f051dcd56ff4eebdb2d3a1b30b190e99da594ad7955ee8081e336c535ce4510bc34e7e9e5c0b8a011dd4c3e7748cff200b0669231b267f276543ee1e24664090e0eb7a989a011330fa6950712c6d1ec82a6a83b0863832fb4755a76d5633a6806ded9b21b04c7ab78cc92c0e767db5d8fb13adf5e41b8eaf6a3476f19e2a0ef56c74b8ba99473ea079991a1,0x105404273c0ccf349b9a803f32cdb6e7a3c024a8dbdf6b00a24e4d05d587628e9cc16f537a075f3666477ce79720dc6c457fd15d02de92ca88fc3dd54cbab6457c9ec389164f393ac3414b43c6c3f6ad60406d53a770306dff19661bf9d4c328835ca4ed2a3f46da7e4196fe75df5ab2679fe01b9316fa07bf7aabf1d3c1094e69e505e49c6f6c69b2d2b28285b5d4c8f1957fc4c096b9bc5fd1674d2fd019cf8d0e7e06f55a067a15db46494043f8e651a007f6bedf031a7fb4e6b6ca8c5029ad16fd28878e84b47c05820ce439491e93544d546f584016ee534d23f6d384a7dbccf47de542f18b0f49d1f158c5d866f9457bf39942957691a33679312940ca412d,0x101009ee80008892eb01756f84e5625a543b61e7060cea8843f05ede88f4f8423b12508e858d327173cbc3c1bee63d7e65e1399b26eaf93798dd2f89c625aed9414458f8884ca5eda687b7fb4f4aa57eb26192ed307bc7086b00667bd73cbc84d6c1d1b36d57f130b24ef9eeea6e40ade878f8b2c431e0c490fd5d926829159e212995eca6a0217e163a8f2f3a842cdae22a63d279082a2241d553f4054c109b2182557bfb23f31f795723814caa09e33e2bdd00d867711fa3024ddfb125cf30268646d560da522d036bc3d6e24f3da88fa70fdf76e6f30ebce58101fea3f233ed0144b72b196f46650f3f5431e464aeda17de0436ace401925,0x35ab34f1f0f1eb730d1631464446b3213d502238ceffe348b87a7d77a66c240dd643de2886cdedae147ed21515c01b299ec4d39cecd5d103207df5c1df1d85c13b641a6497fb0dc3f179a00e4b65fa32e085564362480a62254511761b10e6aad1e41d07d920a000792827107bdbbd941b1a9a95b4d2fd9669ba72e9d0be63558820ea0342d7192743324976f58b54b61f05f2702a543911eaea6febf277fc7393d875840153c32d934932afd4fd3002a03e0fcc437c42740cf76755c4cc3718c120e3b3d05343107036d5b62b0c6801d01a534f41ece0af028be64d529d12aeed577eff2ee0a66ef48bfd979f36b90ea23a5debaf6bdc57cb5ac7b9ed208989a59a18a145945f448f9797707c1edbf8369b454c82b320e9559e5ff7e5d2486c4f4dc9932b424e0a34fbb7f1320abb64eb30f0c30ced56b62f1374735e812dd12f037cb113910302ccb9dff122b2e7df2f7ffcd7a6e77628a761bcb34104fce97a534378876f5aa0abfd05d4193,0x19652293ffc8461bb68a5cc7485dde8b9a9c9315e01b0614c75c772ff7b3d4fcd53e504e35482f6c894526515529f4ccb2c20adcd2cd81dc89d460a3931db3128a4ca567bef70129457869711a6e69c36aee7a6a44526096abb1cf97badd28bb32366f0de9046b255da9f6747b5f643e2e6fc7cd691c5d506dcd3ea674f91aaa2a337b76e75e296691796ff5493e435631b500213997cd701e0e378b06e05b929d3236bc79977b12c16a1ab0c3e29c62d7545e7f663427dedd05f786016b2edfdb438f4ebfc1ce1f0bba6075c441dd2942e6c0fc0c78986007d33f38c7933ed6cd2d89eaa0533dee5a7ec7aef11a,0x4b2c75bfb6248306935d251f20b4efd40c261950cb68545d795d32bf77b4f20f6e5c6596b06c112804441bab4c65955a66534d3bd2d26a49876218b015c55ed227761048c7d802e13fa34a11b973737524b380b1ebb50cf95955e376b1227415fbbfc082c63f035e87711ff0532b5a318fae57f5b94220af904cc14431cfa17a9afb417694e5ff7b5ad5c6c4c47d721411f05498c610d8e841cd4831d1e6273d8662661949a200d3c5ffe58adb646305c24a64a3a530693c1d9b1d41cef7c4485224a7f9423f049883857f7e62554611a2ea09d03620f40d382c4bfa17c9b0d0f1e7d3915776e5bdaaf93f69289996dd6731a2473133ce54c4983814fef202603a6e57577ef55fddf7a87ab8abde98ada4dd466a2161bc7b5ada1655d7f2d924d9dacf51a414ca45efd1c7bb79f875f25e9be8c242f92709f7c6e3b1838a6a95cf1cc21b8c22a800bbdce4ed6c9b80934a7ca3fade784eda0ffddd1462106dd4237c4430c37e995781e0d6f8993,0x7d442ced025f84a001d16de16a352a7afbd4be8f7ed3d7fe86a487d65860fa091c83447014d3ee25602b0e3679764197e9ef02be7a0431fde07af1d2198407cc8166e40eb68fcd50cc04396db296821858e252baab62e66ec86c1a4a526b9cf03400773f795acb00f1ecae989d398d490b02439815e7731c61918a2fb3092ded4a9bd692ea60ddf62eed1563b415622177887a9791506ed762eaa5887f5c166d53d86f4059f0918238646882a423a9e7333504881e2c29c74ee56e166fbc820887a9bb33cddc41d81d341ed7470f7df7e649da16318684b60a2575db030a460e862c0eeadcaa9a832fecbae1f792ff427e1eb1d80c60bd946977927,0x4eb028c872638502b65a2768aaedbe72212fed67b52706ac907f8a5461de5d1bb5dc3e594d7b52300deab9ec1e12b9d94184f7c7854126741ca32179ade91bf42f89c389ae4bf898ed2bab5190a145f134ab3e05fc88d2c568295c5f5f90e828c65daefa5c1404da508cb7350c5bc07e8ba769a2ae041f5fd03baba1500906a41286a46a9faf0713e9f46abcbf2100cd208b260672f628376ee2317108dd93123b192d640b886575964efec873056b1b3ef34db97435cd84996bb74f03980c571d5ed16f376e68d40eca3ca8751519e0e5dfde1abc37b40c5374ead0640376cdfbef32efcbf107b58010ed3ff19284d2adbb4080e6556d419b4b1e5c8aba427b8bc8ee820a1fc0b7b763967fd83d1e6cc0f57ffc98acadaea1b5315093d641685a6ee07565d93994ff5a3f64a52b9a1c09f6c85a5b54110894a409173664153a94a2d821e20a346d072759dee31e261cc8b4757306124fdee68dd165919a114b7dbbf9aaa7b15335f23c3d4993,0x77abcf56262f49f81fb32ad6c6d8db3797f50fe70ba2505fd6372cd04204721b62915ca34dd491cbb28f993c3f393550056e2969b0b1012a38b12acbf3066ea152197c3786ad175a7d9f6d85b7159fc905f7ce220a2f01faad81d84dcb5b5fca2db6c4733291760add488f5edda580b723b16f83a5d9d229b29de4cec96fec36089542ed2096b0a199d0296159e0ccf3c98f73665c88cd6fc90c76b43d50bf485e4e4de35e5ab1dfce86fba597e8070ae2b9c3fd8812e62ec9f1dfa6041d28c5ba673534e424085428a81d9a62371795fe022cd7ac3a184426a681cad33ce6e046603d4792d2b5cde98209d6872bcc3956c59acda3e1118d832da7d877ff9595bb64579301721aebfa410bf938],
[0x33225da63e07597e705ddd39588bb3a47023aee872f22a38f6a9b8b1f8d80bdb796476e7da27805eb5ee4539964e77cc9b0d550bbf5b71976d898cb3231adc70d444cd3f5ed7ed698766db52f40c75beeda78a710603359708a962284e42591c173168f54dd449037e6e985e23bb062083835efefd031b6210f70f5480063b763f521ae1950ef1a948594389970802fae40f7f5f020918587568a36a67b2657aaf2735e456866e1ed1480eb7b1665475ad468df,0x17db7b94d891268ffe9df0fcebba325786cd91f76edb46b70969e5127d2a1a89324a8f9174923fd334560a4bae14d3e343c2c7fc974f2f40ea58f547e390f28fae5c4656de8793704cbd2db0707dd9bef3241f82d3cb8b885dfd137dcee26fe8f4ce74d1b8a308c338928b2db610cb40e87a4dded68a78b6eaf8d0783894f43ccc92ba68b10d4a981d1230021598ab1e0de5ecefac19403b2491b22a49591fbee421e8cf,0x154f9a1b4079f423780f5e20ea8617afa86804b0dd7d4ab7772cec28976e456f857ea75633ad70f5510f8abb48876e5c1568ebe151048984b6520c26184f64d5dca42e3e9dabc3697bcb24edf8152d9fa07afae6dee69d76fa8cdecfce6e05d46f758f8d3c816b3c4c682b002637072c33f35d6c9f9d7c022bbee62b90e7e2cb2e60fc2678c8fb870329914fcf447442d6d10ca906b1bb1ace051c1cbeb41b12131ff7b705f0528a2ca272fed7572d2ff0ca71915050e3,0x4556f76350d90ba04e3264242b6145ef92414387ba944c2020fa5725cb6b3ae7d9ee7ccfa856a19e338d27101bfbc32821a7f54bd53136b25600789b689a5276da337a94f2f06ef3f46bc87307bcff45d529c3cb647c613d9d76631a8a1b295d4fa2f55afdee90c57b51936de6cc573895d975480b2dfb57cb976eea41326913cb6a8c9684d1eb4c5e0cf7f811643594cb20fb64996dc21015263b3755f04788c32a55e19e56f5b27146aad708f4c90e44bb75676a96877cc56f9a0826676fbbe8de2111fd5d22409eb15a05362e5a276c58a22283285af79e7147001a1e65f7110e,0x1e742a364a05f8bb513c375ab81029a5af3897a72ac0ef284d406a2f779ed3b0c3475582d4128430459004118dccfa8773d773ee163256693f5167d799966caec1527dfb5fce1d4fe90295c36aeac4f48b7e584ace664d8af0867960180d40a2225e69004d93bc340d890866076a95d052ad8791f4027f2513d1b9ff1745fe002ec27df1991040bb3b19e8a56079d9fd9f0d68e39649b96cf3220020d1e953697582652d144fa73c157219a358ec66da4f29f9001fa985860a9bbb40d94a35b3c9be500dd77cf981787f5df08e812799547b66d09b685de0fdcd3af411239672a4492d5fa62da2e0f3c3b69b0d5874aef176509f580cc50850c055c556ceb94dfe7f4dbf3e97ee39acd3d8138,0x2f35ccd236b1c785e6992a6254bd9664b0ede823381264eb2e63a8527d67d3e1bd53a38b51fe9d751e1b7719d773e354551a21407b57a5bba41bb2eb045fb6375301b2c2ddc4e29e8179695b1d5f3c47d2659f67f43db551b1b49f491e953ea2f82cf72844febf17df6c9ebf0ceaa5b1bbd4b75ada0b4f93d16d09c77fd58761c9b223891e90f4d40148b7cf057e3485e1b279d331d1eb49004187e215a65ed83a2e49f6bf7a8562b5cf66a8c37547e5b9a50ae158c247e134f32e8122d434a39e5549de5cd6e912105a0b3913bd764f316b73b6da2e82c4fe8ef6481ec528edfc450098ff3ce4745f5c48bedc0b49bb0196783487580ff12c891f2c6aec7af2ff8f46da385ee57fc4760e1265c5cbf81342c868bc3f8f52ef9696cd397a7b42594c,0x80d632c1e7e4acaf3f2819c9e14ef17000fdb954eec584047f472e3460a3730a78a77c15683e40c64613d6471a289ef5ceb1f76367bbdcba170ca75b3d12f36781c5977ef4db796ea380aa3f278b0dda51e25b515eb127e51f592fc8c80048baa10694f9948b55dd556eb924b6cbd1acdfccfaafb169bfd6a9ab30c31c94ab76dd1ea46db55d6200b9f7a1ae11a5da9ea5158837867db656c9b4664cd73b5bd0d05b3bdfbf4349468d2cdb38b9b02db8bbab000dd13a70082913236cfe1daf30d885e68d509164502ee539bd363a0c33b1c7b87b41de143328dc2f1a9bdc38a10d,0x2f36219a661fe2d9b387b7faf856587f1a54f91c615c374db24159b4afa666200586201b6a84f86dbba84d5b2be9a0f0f015d6e0b6bc97fb9c335425706555eb6090aea71fd953b09a485e962815a386bae7ce24c410a26e08c2a1c29f6ddcd08de1e4bdf69dce78681713eb5664480b816eb139372764a7749b106ea17bc0a28a28e8f87f1343e07f2e4a11c78d900adcf876c68476cfb924a999a7cade6401a1742547946920bc11e876a2e12675389eaab85fef56fec68e8c3174cafe70a67e04203c80c651bab014d7fae1261b64ca79ea789410caafb215abba3a7c03d477ecd685fbd5250873572c139b0c72b96f04badc4461613d819e35be37b28a642a31a844cdc0bd665258739128c0927e046ef22f893e72cc3c600b62fcecb972514c,0x1a3707535a238447ac2398e20a55dbafc113548b7dcd35717e15910d86623a9812dcb82cc9d489586ba6f0d4a44eed1f41a7ce626cd9c415fc5b56fb4dbc5480538a4218f0d3ee2e51b48809cdb647a43fc0b98c2c3d5bb96a55aa9bfa69092bdb3d986740c74f355b2398992b998601e7f19948f86479ae39609178b5154240a36e58dadbbe1656ef38f5d801057b204739d45c8973d3ec8a810fcc92b8c1d747e4cb5061d48daa48f8c908d9520a17fbb3f10e0,0x1a59afc1613c0c1fad3374e67e459a33a213911cdb874a862441bb28c027de06d92b00a71546a392707a5d248add184d135264618c3f7b334436f8e91758b0ee111fb42b61debeb179dae78e9254dfc067776a9589764f2a530e0bed6b224723076be94aabf9d439d09cdc47e338ad485874d703ac42a8a140b9776ddd87b38d9ff54be730cbf3490cb96b5e7d7fa1f353a63f1f7733e70002c8a985e98f7764207bec2528cc7dfceaef7c6d94c97024173c58c39b3b72342742a6f151b77105e818ef,0x3935578cd2840b5eb5d031e513e2be13639f9768fa74678276e2212c56546c0898e55f94e08f88ead806630933d12d36559a5a461df203c5ee3eb95988828ef4d73a82de59255d3603f52e135c3b9031d3c4b66181c704626debbd793aaa82e6eea7989df9fe52ff9261d77f24535120aad3d0a5e4670c6042f9af91f85ebf978c1bf094a140ee98619604ec44dc7d6545192c1e4e9da12218e9e4841bac1d2eb551c2fc00f1729d6d281e08a8e81349ece6104b85b5569c2afc0a9e6bd990de0f0ef,0x35698b29c371e655d672fe7d5c47fa7a10ca42bebbb66682501377eacee31d8247eabd0184ea123e6bd78926bd5c20a8e8a3e8ac445c2667c58ba8699d62a3aaacc8b39d04e8fe306b,0x304f5b6ba0e6331d7c6ebd95fabde6c0c97d30de23756d616339c7ab6b846c44ae656dc1609c4be9b24c558c4b36015f6a85a17eac1724ab10dc5461c17c36db15b33d3affa23e806b,0x73bbc23fa592bde454d5180d9ef70ee4f75f0b8ff4db282b4056af7f3399f97160d4a403e9b4de1858b13428f51c2cda8ccd3cda232f7c02f81278d311539a53bf36d7221e49bc285e98a86f,0x1fd12aa2d4184609d26143ea58b784cbf84540b573af3cb9719d769fb76251222528c9843a7740846ca181b20d9660baa53755fd7f8f5663cd09e6871854b7f45309b0197c514bd84af6206f,0x117446089008cdd27468b5ed543bbd3828c22a651e9c2485ddc62a57a5bccc867c3484116a09ae157162f7568e871547fd1b0f35afc6bc5c86eb9acd6a49416efa4c8741e72af87b48e9995d5761bb9816daeb746a712b0298a383e63c9f5dfed62f41435f2d03f66cdefdf17895],
[0x70acfb105e2f238e9e24e0d148d336ba1b2de2a4abce38e08aef17db20cc274d7c688e1ec100957135d8c8f9e41325af4f1c3ae356f48a7be24ec8e53d06821ed4493e2be251345440725ccb5a92bf36840a94c2389bd5b6aae47f62b03f199539814ea1f3b71ebab6b481ec895,0x27417efeb50927d6749fd67c1516f252ab7ebc39905735180cdca788a4d6fbe43505210fe43dc5468842694eccaaca62bf7de7d69da73e39e1875783fdf48179c16a6e00d1c556ea44a5efb83cb9393dcdf7f89e4d41647cfc0dcabe48a82da474d88f5fac02b42ccc39336d309005b8831cc745a1339a8551433c0a5,0xa3101e3d6ae6ec1e18db561e52148774b9d354ad99cf07a6490d85dbe48447d37f8589591d32a921f56594bf17679bff229fead69e25d816ae87052919bea14c281053d0d1d45d684785632beb7473974f9822267287b,0x938fd9243b83d8f3cba358f12671c349029d41d56680fe5cd6444673b06aadefe1e45a2c7350a1bdca087a11f369d2c0f014d17183cd84680089e60fb32a488a20009332a4f003d033d1ad0bb631be556f12e08f5f87b,0xc12294afe35f59e8195933dd42869631fbd30fca603f9cfa854e0ddd87c7531766584d18762cc3a0d071630a461f99defe637fc5630f4562e504f6b9d7a3ae995ce033ea667ce6c0fd55087a8ae677da48446057dfa89ff52b4f255f3665d6410d6900b15ad6cd40edcf6d1addaa6da0072a74199cb3e6d6a2fbc0a5,0x29392a10c01efdc52df2f846ec0a3ae45ac1690e247d1f14b4c373f2499b6d01596cc1919b65f4845186ffda54947b019ef78415a031da379471c67f710ee34501166c80d782e38ca06456fde3c06449383ad48f6007b,0xb553dcdb601a05b10934242650ecb02377f71442d5729ecb0239036b5279030d280ef73b66738b092a2ac81e4daa4f76135fe2d36f50b2945b05b08c604a7732b49151e0ee5e8cc7646914fed0fe8e2707e0cd03787b,0x1deaf984a1b72018cf4529d2c494b7aaf26198cdea92cd4ebd8a6eb75c628219982817dd09b2c161292a022cafdb519f40193a2e79c5cc77976b5d27c67f5894b2e393bb5be736f95a26b67013b6c4b3dc7709737545b6f08e4a511e0d3e5f3ac78bbcede463701a712b693eff5a3dfefbcda29002c776f90099bb0a5,0x11980d3920842fb9bb0f39cda6de6ec93bcf50c4d8627e7ccf24db93d53e6b7bfc575a3fe12045c552a7490b1e2cc136de5983811a0a881a800bd177acb9ea6dc2f298233f86dbcb4436d992d3a391c0f93e088d79aa241249459fa2fb64000c58480e5a135ab1e1090,0x3c248cac915d00cc80a1c440c4c974a4cc56f0261cd25595b9db0047005067411b1631dd7ca5404b0f5690267471861040789b98d85951448eca5c3a35244c50961e7f663b95833f69f2742ae5200d777ffa764736c5ea75c93a1f694c4b115cadac0e99b67ef309587750e7c0e9a9cceec80164948c9fd74b85a1b29fc77de43fbd07d7f880351f7eb50acf9a5b0f0ca43b829052bf290c3,0x2982dd86679f6b28cea04655afe522c7d233e3956434d49b6e0bd0a1b3db613f404aefaed93110c489ef3481eea5cc5533c1bc18e560a5b65e75218bed31f674c97c58dd889aa3fa963e410d83e0f68cb7d9fd3a86cdd3c88ca27f5b2bdb76737e997d9b08c,0x2b52ca227005068fe8da1dddd486e276690fdbcac9e15ccf16209361d8ac29135b4ae51297c15b7fae51373f83dd4cbc5ecdf3132243a734579d11edbf7f29ebb083c2476dc2aa135a8c274a1b8fabd75732c182b6d271458674a5352629e01b7c1aff79ee31adfbc9549de08fa17f013120c1609d,0x9edffaafdbd748d6ef9e7eb22d8ae103fc17be3e80335d969b68306318294a538a74cefc44bafbc4254eeb58713641624040c8fcb9dd96f7490011a2d06bab03f73065722ed9f0174980a63f65b987b024d4cdea390246e0564a3b1ee08fc6f5088,0x31c88af87f1360b5b4e09606452573aefd08dd6acc63eaf1b77290eb09d6f468168c0aab8ffa73727c3ebbe2eae919ec385fbfb7dc5d18772c635b37d833e90835ce5497907dbb2856079d8528cdeec6ca45c15bb4fac5ab242558e1741f9dd856564f6fbbaf9d19bd548dccfb95f4570615af89d,0x1bb7e95d4ba723e92463460595ebebd97fa02ebcbc3a7a42442b3a6434af8350c9abc370262d9ebf391063a4c861435829ed439425a03ab4ef1d73d4922bf006a4191cf4fbc994b3dd1786a737fa24851e15c08d19f306808acd1f269a1ee5ce0746bcd27a8f6695daa0bf43007e052769d466e701d92d80facc9a7805b7ca183464ad0b5b6a6abdb6309166a1626c303a972e43c300260c3,0xcd535586c9f106af46983ca323cd8b94a889a2717165b03f18e6ec5b267ecd70b2c2973acb91266a49ec1c56e301c78ee33a457d4ce673e36489b6e7d9c3f0d9096d608357ee2fc6c3a79eb81e9d210af711f0426f8b542a9f1a30a64c11929e0d1f9877b13c4ab1757f8e8d895],
[0x13cf2920ea171f98d93c955ae6e6b9cfe5bc2495f41860def46fb06b9644545d7157408176639feb2e682d33d96d8c8172dd2b22744e03bbdf9e7a8e6bdead6fa200bc20a94ed21797fc3deab74681cde0d7c8e4f184a39a345ca461b6154a13870ba7dd6ff8b2979417eb2808cbb89e1e85e840776583fc5daccacf6ba43ce019c2b5752985b20d1c16d7573bff063bd76b84b3f5adfc745af226158c8,0x1cef72e7c47370adcc80760309705af914165c3fe5c49782c55228c12c7662c821aaa22671b34233183d929b744a354e8b05ec71f26096842ca902fb88e8e4da4ca76ed79a79d4ae8490e9602ea29ae7267ed6136ea08e23bf3e9445cf0a985cdbcaf53c10edad290b9a119514dcaa1baee65478289e,0x5ec6549694380afbbe4123bd4fbfd4b47455414532b3e802839edf644f48fb9c0723972d0eccca54342802fb2b99c578459fe086d865fb8ac656b79287fcc49ad0d6859d301512bf6dd2854211e4b97a7035c62cc1cc746a0765c7313d00ba878e43eac9246668bff151958bd8a4b36f20db0fccbdee7358a9b8f1db7a13e3ff50ab26529ac31e5aa83a843a5025bfe67d5b32281f85369c6a323f58c8,0x998caf6ad0dc93cfe32804577984ca1bbd8a62c9c8c609354a81c645b78f2bd05a02f4238db383a6d96dcc267ff1deef44e0f4bd2e572e71e5e79e9368c60963888c098b2b1f070966fcdb74bda4a8a2c26937b0f52d89ea956d081,0x233678da96756c465914028e793fedd4baa36a613b500ba5460a50968c8c4b1de95bc287293094c5d412f05037f92c504cee8c95f1f2f6576dbee816c0fb0c2ba508cfa9a7a88f071eb6024e89bdc57cad5e35f24fa809bb8ff8add51009cffc3f207c9c491e4e7c19b083c12518970784fe3efe585bae9cc0d8d89d068336bbe14d0813ab822cb28386c4bba1b07952fe26f85ebece4a7775c5ed18c8,0x4f4dc8fd3f72e0a8897daa548acef78c8039fb77f855ba9009d6d3a0296f3958c7686fa360cc81056255b1b930ba876804847d94f9a64f5dae0b7fa3e4c664efd9f548c7a7f5d15e1298b56e04061945e6bc144b3a67298bc1579de6fe8c55d691932fdf3f65932e091,0x16e6e9938ab1a0005463eb1de8bc0eab83e8c37fb2b9cffed1b72583e9964198cddb357d00007bf52dac1b17069acf266874a429bc0c2a2d9312f2cfed6c2119e0b90a8dbee04b14022449687fc7edb96d854d8a1626774670895c39776ca9a8fa9437bb9860b9c6a3b839a84895,0x178bd0d89f6bd040246ae1d5f3f81932467770ddf8f7211b0883c06f1331b62af5e2d999311bff870ce9142f6d2c5aecf2df23d1cc2e3a9e0af55257643b64d7d41be9d816a05d7e40740ddbf3d7502012deae1c1c6515e968ab377aa2375b3098ed2ca9dd21dc4b60e7212ac895,0x260b2f1618c9e84cfb87a943ea30f06c7d23de5a35218afe942fb8e8824f183f582fd404fa56c8b16484d7eccf78e51504941ad5886c27c94a6e291e8440ecd05a018fbf3b2fb07d0b50ee64617e3cd0087bb31971a387696f59ab110d974ba901fbe1672ec3846e9425c022095,0xdd38abff175fe9a0b9451a9997e51c28a9c9c853172b6961cea1cece79abc9ac38155316b5276897b8fc436ba5d5eabfe39f4cf28aaa7406b53d16d7d8977a5e313ec1a3fbd0a8c394f34f0519edf3f885f96bb08ea9a54598a29439fdde61d7d6782123a8760792ffce9ca1011fdf4b784f102491de61a998653452e1c89aa33d3565323edf90e0b6c88814e56d37a078b08be,0x34edd69367451cd987d487198f0346ea3c2a63812815b27e6f53f905d483dff21cea369c99607e95ac6406ed10049fefde5c0c941aa71f08c3b24cf0cae9e1aea59236e077f644d256dd253c75161ab0949038a7078ca76d349b68a04fe716d5a5239193ffaca9104ffe8093,0xe58f208abfdc445dd547074d98e9d4ef8d70f439bd55b0be5629af8359651566cbbcf0c096c0ecaf6e23dffb2ddb841f6721a838055b48b1f0e37b60bc755301992acc5def502071549d46494e4cf4bff63be3742b5e7661162bfd5f195aadb0065ae04471941bdaa8b80f27965f6748b05177b610d2c72165143acfb63965930f3cf56b74ed4caf0e404ac7b64acd610ad88be,0x2ebbba4cc6877f00e7615a61558acfa78f9163a4c1a630c213641316c4a271cfec14d52cd45c202cb8aad17876edb67177c8564df7f4deab606c68a054b15cdb1836df2efa3ad8797c51dcfee84e8104ed14d0facb485170287f,0x288fc89a4ab02cfc9f5d900913b9c9fb7401aa5e3abdfd4577aef6405116f88000951fd05ae94b7c73743c9a0f172443ac7f242e108e7436ac3f061c8905183fdd2ba0248d0171f801437b11d5ae3433969e7cbd6c54bc14b475e40c085d42408c0fdd9952d9e88f,0x167049b8387f5e75d8a3f3cd8436020926aa8d6d5992a6cfbeda2944529577b8aaf98ad78638d8bfb7953d6a2b77dbc081b28a257e4a0f4a8c023c6683e10b280def5770a6c8373807ddcdbf65df14dd8ed681ec7f5d87c67370db939dbc73c2cb672407c342c535bb0248894,0xadc6bb3c439cb8ad077a6f78d49beafc3907bfd2003c8fc65ce4fb103121ed51c7199075de06cfd7185d0b43b9136be8798306f2d9f12edce76477c618bfda85172c580cd16e2edec160641be968fe454dfc38864b6cda481d875f6715739dab79ff8ea1e8532328a4bb39b1350304da3a82135a6f154395b95f8f128c5f92cd76e4d710d3225b60ccf8bf67b00956611828be],
[0x39941b1418d8bb6a8e4e3c06519090a5586deef8357fd3171fd479c1c32443697096ec86c1f2f1bd177dacd970d3a01e5590bc8aa78c658e8aca1ad6a1e6800f686489e6464e03010ff0298f0456003f33047f23446ed0f04d10a97f5d1e1031fada35811dc4c7be414e553cf2fb34052dec64380470925c89d900737006bb3e8025d4ced8b159c255d1bf7a0456c08c2569ac83abf7a90c3,0x12f325f721894fa33622f2e867e02001642c5e2fcaca439e4098ebdb74cf282007b6302a39771ea73c9219c1fbc0df71a6e71995416948a9a5928694b9ed64fb2c4d63e3213cfc517ef8a8c61c486d909910514f6658cae07db94930a096f18b521d68879601c461090,0x39946ef859041581331a2474494f79834f3e95bd54f1c8fc3b4d74f3d6ee086d82dc2b7169697eeaf26e5dec3f4df77cdf7c5de1ba9624b901fe4bc1bbf507a120191999ebeb090b02ba45de9cc42000a704f23a7fb41a6b3701e073a9d5206cbf1f6caeb097354d517a98f391ba2cde5d534b621bd598db997b07565608869689614c7bf94cea45d6a44a44b1e8a34d6e6d90232670e90c3,0x6942280776c37c0dd9327363d97d88b2b79cdd523bb43ce7b7eb78a3e7b45324eb189bb62fca4c92d2c2fc74a8e1fbd96b0953a630f268ae0af9a01b0a7f2bd37d110351b07edd4d3880634f9d520f3f4c06d2b56528386e372661190af79d784f61130d2a8453bb5cf08a32e638d027691f38489d,0x3a7955f7ed8f82bb20ff7b7a7873f371aee64a2a9bffdecaa2abe458390df0adfe64b2272f93626bf6f746d31c36903d1d97c0f8e1a5c1e615f620b5a85e0a9d69ba2f6ac7b3d91c46247d1df56e6acb700b3ca61b1723f5b06490b1778785237dd1c49083a0610df59758d1629c4359b0819dedc63d201fd68582d202109282907669913af9d9341a3743a7ae920aa605d61efb3555290c3,0x1abce5d298ddf80bbff35640bd315f72880148de7f6b086f54a1fe100d714ef192354a9738866de5f7298f42c6f91e3845880125e95b4e96002d23c69197aa67ae49830778dcea0d71f6f14e4fd6c32d26ecb20ad4ea12f741915ac18c107f0fd21060930f50a5d537f745d8872e1fc1ec91a4889d,0x84ab6e18adaf231a48c7322f9a0509e2c3fc311dbdeb63da959aef600d347edf9023ebdfa275da0ff4cdbbfb218b3f8cfb40fd7115ea2087e5a7e777c5d5a405295c97dd05427d3da8c2883242f39b91239a3597de30c5a923c01664c17161070578efb08c,0x8b0ee373d382dec75c69d46e2cec345374a8abb6b84e817f61f8130032cb595a3b247c752a3e1022faa6ad6990c5f159eb643532644e764f60f793cba2ef8672dd51196dd095751d3e26c5c114c40c17a6e31a6dea048a7242ac74c73f52b26f5088,0x16e6ea107e17ce8294217748a5a971404d78e1020b03f33f116339f35d7cd2dc24ef418a1975757c5fcb103936c3d172205fbcc2cfbdf84fe3ea64c7a6b180823fb2b1ef49f2ed33b060750bc1dcf8f1f4829b72d408ba0afbffec3a598318b19658558c8a0ff43f0ad95f884895,0x1cbb1293c93a1b61f8ea63d6a76b6061dc8c2005b52f6226f88abd994887992dd9f111febf45b85d53d3b27cd4190f84f6c031cd47bfd83df722828eb27a6d28972ca094831447b656445b06f,0x193f569a0d648d82809a43c8aa6ff17519e6f9c80a5dcf642cd8d8f5844dc31bf392218c334422bc4c98c608b9ac20c11e6c3c0053682e261dd3c64c7a22a4339dd0404bcb35de4111a38606f,0x70acfb105e307b0bf1ed5fa271f484010fa2ba8fec3859798025e3c94ccf98a005a548d5bf091c4ca7ff55ed3c6a7a0d3691de75f921b7beca67b1a8e49b88e717133d0faf59574f0b74265fa4ed6c0d115c4957db3c2b594229123caf240025d7f8ca7cbb385e2f1a49e46c895,0x10ab6613e03c2324048e1dd6aa863a35f99035a9793c9d9b21bbbfe4b2b18dc53ba7128e206e1a4e520a24ccbf6dc96f53310e4a8ae9d1dd8387585028690ed448c892d6a60dfe886b,0x20aa91e1da7cfdce6fdebf81d8386abc734dc4fba9635c0ea4c1835490b650ed77e832466957d319c922873b33d30e15282fed7c40cdd0c1d61079574fb20143b3a7129f1cda0006b,0x790e3638fe41f32410901d4212c9308a52346dd01c53e49f559c4373e23757bc18d845cce9840,0x2fee35fb0b65d93c758285ccb276f5c5a84338e0673ffc6b0375addf1a299ad9e0724aae02b7136a0890e64ff473f5398284e75ac054],
[0x4e9859556c62baff2cbb5c0975d0580ed89c1a773d696e67dd9798b0bc9c6fd242dec88309840,0xc8901bb641a072677b6f0a227f7cb178ba7ae5c33936e0801be974378c24660793ac575a854b6a9ff04ab451af252dee6ba78c50054,0x71daa21bfcca8dcb2f0fb944335552a799fa2469e97d19f38c2305a0e93af0d64995fc7cca040,0x541fce194d6b2aadd1dbfba43e7e713b6e1545ac1dc4eafc719c0fe3489e1808d299390f0efff0445d8efcee58f6af9b72fccf390054,0x8eaab0be752cdc6c10306c316c05164314be8cf1e5b5900c90a0ed802b1614369a0762499214354428f4ab048805507bb943110ec054,0x25d555b73ad6d119b2d99054fcbbdf3d9585800d155802ab78952d9fa05dd89851039c7bcd8611212681f4226d7a559caf3a037f67e7823c8247e53a274f0bdd938d8d920aefa451e06c,0x1dbfe02de9061d1f431dda24b487e1918cd6684db37b00cfcf4973925a6232834c2d7b029d8c488b15f203235de3f264c75ed259b53b5a07858,0xa7c90ca54a1f3c85c35c938307765b2e8df294ea143a9f4e530f4e6d2ddc63bb624c3725fe2aba12d8135eeac88678cf584f,0x285cd4cfb1fced7f54fe1fb37c89d18b6608749fa0d66f92015d032dcc958071bc0c8488d76963eb9310c727859f9965fc3c84bc082c990058,0x180b6621ce5bf76dab94a7242905e9e94dff56001ab657be95b64f481b132a21e9a7a626ad37cbe27b6b21a175be9d8dcca8209b66d20e547adc7f17b0b58c454fc38f56de2fef8ca86c,0xa06398f0b705324fa1d25fca1131beb057a1f71edc60e94e7652dae9e0396dca8afb799beafe03bf196aa8774a1b8f4d104f,0x84066ff956119bc82c005aed4de547fb507463566a4100b0b286b82c7684e22e9049e893844df712f6e3378e5dace57327525bab7bfea6d9e984d7489802a4d5f6db61f86c17ba63ea92606f,0x80cc483d7f31ae744dff280e8c460666fcf713dfff3a18725e5e257665b30891f3a89bdf3798b32137d5d58647cd126e2c8951b82327d89f01325a6fdc85f,0x8474ddd5194ee4f74f9c7243e930ec08ab3f0b01425c24923c47df218a762c00be589012c06a619ed8e7405597ecf32ec327c59393d0dad9eed0992366f85c0aae65e80635f956df5be0986f,0x2bf01393db9c625dd8d4860ee9b799655d4558c12b735a6dd3aba2553db622b0ffa426cbcb70d89fb3f3f9512dd62c24fab698d8880abd27b09b24a0526cd93ec6b064,0x1338128a1341bd80c0c2799ab8deaffca48abe2809c9353c0a0628e5948290c8c4a290b6c5dbd046a988c3a3f7fda8bd0523a762e3d073c7f008ab5ca2acba72e2daf2780439cc2889c8d686f],
[0x7e7ffce705c7294cf042ef080610d5116ff33b0a6bf48dc9df1b2f4ad07832194d240e89d0a86817c2a4ac6386792ef1197d7c26437998b878e4f00b8385f,0x53d7a46b6f54fb14bbe535bfd6919c7c9c0be14982f78ef0691e7f50c8aa580a08108cdc7bd5558634b2aedfa00d5da3d823570b1854,0x1406df0216cc168fc1352fc031afa703329fa3f5be64ef3e2e50361ca44a1c95988f8586b0f2cf4936344ab773988829553e96cc3ad20d6f6e096eb88e085f,0x49470413f965cbf9e5a030f6915fabb00e44a07d926db7c68d4a4a02dfda9a0fdc057f5497f5b9d4945ed9774904fad5758532bb66e395e8a7fd953d6c1c33d1eb064,0x1334f6eb5e58b97473f0ff140a9e1aebd4571e4d984a6dd6c17f01ab7c4ffd8de8e0ce2900e71ae5d558b50de5ea98cc99e4192fc7fc2a44f7c0bd407a42df33ca50de9857671779bd8dda86f,0x49470413f965cbf9e5a030f6915fabeeb86789e245fd5a8ece6c0e92cd645612da296f2ccafc8f95b1ba9ff130f711a54ab3e5716ff2a6b18f6d4b71fed53ccfeb064,0x1cccc51477889f1e03511da1134b1a17f2a5a3c8be3c3e87b146048b77f6a6a8e116351392486904a829c0a18566230540e199af3592599ff01a6612c438dadf056ecaf7a3331bea89819686f,0x17cdb467893b395634fad59c72655332fcd507f78ad57182d,0x137d4ddcb1fc8650546e80b2f7095acf599c5b9f372762d031050bae7b38dd1839,0x1f2f0f1b886e30a7f1203ca3384fdea3f4e2407741ca59ac941042a9cd916301839,0x21a2d774abeb8f5f6a309297127f78ff2141dcd8f8d463f8784e72135faf5bd030efb09625760d6db3d1a468849,0x5996bc7806d46319f106901c081e6320cacc97d150cedccd3e7d7888965224a719e3830a282e09819ab8afd62f3b605e984f,0x1125ca6a40a22492118ddda7a682336609892de37e54003eeedf82b8fad261a3551fe16e303f,0xb02d573080c18391c08a8c5f47b63f4a6a097aa2de8b6e7f6749ff4a3765cc330f1bfa8f83f,0x7cc55d5fb88c09425dc0e0b0061bf22af3ab9b9f3569abe662d13ecff84ce963a57f6763d7ad9f6a589e35ebe9a1a17b984f,0x447cd62f6792a3ef1cc062c516ae75eb71f890f0fd1fb83e2744b6833],
[0xde13e7b2c37416b512f748beca4776ca925fd5cb4556aaa71a22a013bd9eedc007f57b283f,0x16331a88a57d7ab6f0a443f8a0cf9de9ceeed16abaaae8d35c02d5be19175879558b63e4283f,0x61f58add534b871f8bca059948a3dacc2ef61c9a713a00413175659a8329a98b0abb8a7cb529ebef1bbeea908dfb17e0484f,0x114eb3747dcefd35df6da32955ec19c81dd1ed99d5011e1a9bc9bf046284d520156a7daecd6e537b6f3bd332b0f65384d,0x24066c9e4fc592cecb1f57ba0f7016b91fa62ba1f426fb949e20cbd50b0380d2c7a84fbdd39041,0x114d12f2d7ac69512137ffd63522a2c919af71ede570e50bbf036e9a4a710ac717e35d41d80574d4225fa2f8c7b2e504d,0xe1878932efc0901f8fd51c9e0a9a3772b2ee2939209f785a546f94c863f74a6d1d88eb57b9041,0x2ba763375f6ee3018a03af62b9407f3ddb8f357a2bfb19650b8d46c5479c9a87105309c0111d348809a956657978ab84d,0x94437b31feb5269e9bbfb0bda9ffabd6ef7f58ffbdca0789d639c321ca7738fef2c219801de6f4653e4a705f45611465b96dc81abe96fd19e7cb6652bdb8eab862,0x9767cb1af6586daebf39e9f6abf9561a52107ec463bc4b208b0afd164c817c8ea6fd5636e6c85dfe6dc457483b762eb2ad32c852,0x9fb9467e1588cbb1ec155a928658afcc5f558a1ecac4a645ed956f30e4b3b8716bebe536672c2c7c0024d49c3b1886ede51344f0d5c0599e91975eb0ff611ab062,0x2c7c812047c0a1df5acaefe6a99eb08d031a7763d3732cadfc4c93d6c0c2056f129d2d11d00b8ccc1a5d56604ddcbc15dca8c852,0x213b866993e58b0a092b2d76bc47b7420fc5d2a712f58ac65b14aa20fe56a0e75c2a6673a20a26e7a67d37703cc64c32c49b2eae8212c4c3b81de544ee7d6a4b862,0x977b8625a3ba9f59d273c6ddcf07113835f2e896be3388fcf43e7d49c0a1ed841e5c9128897b896d50efb4f5a9e448a93892b852,0x5d00f00f404678b45e6d4f16597e2d19ef362ffab764640c0f80fc821dc0e7a33dce6115da4ad042,0x21ea3d85e7d04867a4d3320d63670ddbef9aea492962ca765e8c9bc8f7ae9bb029823ebee4c920de7c1078ac1e0deef65a4abc052],
[0x12fa1d032cde27341e3939900e1fda7d3bd999580a7cc9f10395cdb8dd4a32cf5fd05d0d91af019415e6b6bdfa5f33dfe80f7c852,0x2024aeba503a05b13eca42db47a952f5daf3bc04a500611be9945467d1dd784b90b03a4a2b846abb1cd5a364fac53b7f875bb77940a6007652234807d7ccd4eb862,0x39e3376bdd99b946a656c243c83255ef360ad069acc8ade45071bdfaaaf8414e2d7b7f9397c0328e3a0b02f4638438c1a4abc052,0x2257a751ee678e052d91c5646a198188fe42d207eb3173e067a9b8901135e49ddca5db702ed5f42128c08d1d6efc0bbd1a20a5583ddb1c678ed365d636493cb862,0x1ec312ba3aa38d0aea8cf1db2d2a83ec27270c5ff9926eb91cbba419b9428c0eaa88907b7e31cae70c15fd59849,0x18165491acab16d1e59e26129f697d41c4b244932ff4c7f0a14e5261b01f66a7039,0x2927a33b9c8c39497260c7f13b151fb5adbfaac2c3b05814330b6a93bce971e2b9861d37f8fca2ed04a23731049,0x8002bef2d296b38128700580dc379ea36d9cf69b91131ebe5fde5cf91dc8ee2839,0x2ad7ab0c095cf39c20207a089fdb886fdbb858d0114d01f8532808b9bfdc7556d839da3c802343f97b514764849,0x54bd9fbf127efe0ac32248444ffc58b4e88e952f02bfe32c70bc2ab4a8e93fe039,0x1f319e8acd13f954b15f01a863b7e4c3a869ccae6d3fbd9f16cae9f7679231ba839,0xbac27260c0cd88f54cd36a12ef49e63eb99b0deab11a5e005379a453509601cac3a094fbed7c985c0858f64849,0x77db27940f6bc6bbc7d3f13371f36d456baf8777c04315f01b31509bb9c10a64df54bf3ed706fec93b915ade9b093e36104f,0x3c53f68b6ebbb60c8db76fa209ddffc3355cc7388459e2e2b1ec1135aa55578bbb1f294203f,0x1634ed21bc6651e14beaa41082ee4c0b6792206e9c4c87202a910f390a59e4d46d07860db83f,0x107689a656ab566b3fee23a1c9e9a11fb9e41c1f14730d2124933a5b370977de1894c63654ac310c4ad286bd0fdd3084d],
[0x3a270427089f5a3c6c007187b296fe93053784120be50117f6bbd3c30dcae0a15b303469adec567b14f43821912ac71a224b0d8affece733938c34356d09bfab862,0x348c616a223a0f4cd344ca86ccfd017cd0c4bbb1ead9302824d014b379232f013bcf5b022d4cc52829b16ef932cb601d7be45c852,0x396dd3522aa64f7298bce4e92cc79b0cd694f8ed011c33d5ccf3a058cfe351363ba9d06ca7fe9e8206e928185d9a57a38395c091860f6afa1e416b20d381b1ab062,0x3f3a1b701e8c470ecec2d1ec6d533c6f07e190681378319f1c3e565692bda480a7fa9343ff607256c9363cd4767d97795e3c0c852,0x4c5265fc5772a32c820150f020b35cf92f0a7b1ae7a69ed713f366642543faaa3cff1f2509f85fdaf5a17dd5782d61010c78aa3d54eff8602d2d63152fab9b4b862,0x5996bc7806d4631938b75a85e69491e91a9f844d6803f458a1ef7b1cd5162334c3a6d0ae3d1a31acc175ca1cef992f4bd04f,0x1125c5e977925d80aa183ffe8902e09b32bfc6d9abc5a8f290ce2c9de438fec09bbeb687283f,0xb02d0e3a1e3468866b719e76af87248c2484847245211834ce93ebd659b6d86c1b846bd303f,0x7cc55d5fb88c0941e3c93cdf5a68da1fbbf3043c02085182db2e155f6c1e71285fd7edc051cf43472c668e3b807ebc54904f,0x3f08e5d7b9c70845c147efff63be5f28d04f5ee1e23f641fbdc0be6033,0xde0f4c02e42fd0dc1f57bda7ac4a62345fb170eb3cb57ebed13d4703263900cd4128c8203f,0x163310d799e786e94aeec4b48978d2004da45ebba6266410bb35491cfe5824491e6f9cfae03f,0x61f58add534b871ed335b0153fa62008a021b6b5a39486809cababef03760c6a114416db88a21b917f9c02fff6f96e8bc04f,0x7dfe9118566dd79a082da47ebaf76db8624978e068ae715fc8d8831,0x625c0152e3b7c9e57469f07652165de16a97e5f45782a,0x25ab6979ae58643f34289c0614bab74efd71e651081de10893f0831],
[0x6371c4464f2d30b77178972594cf04943484a4efc5ba8c9776e1031,0x31bd1d331aa4e87fb96ab72792e87ecb840f9bc8c8a242dfba181d26d446afac191603c,0x63b50f796c17e7e3b488209d79d1f51f783025dd180813031f20831,0x4953cb8a7b27465bd4df82fe4f498dc713c3e2c5feb21dcfa3a42ef5228b7132970c03c,0x14b8e1b0ec26520b668d52f3dd6484d34a7be759ad92702ac3d875dfdaef1eee2f1003c,0x42ea4bbd1f95df1f5899f9248e7b41f6f62a34fbecddd5e37bc1d137612dd5bf748003c,0x7dfe916cfdef0d7d335843f5dc119821cf0a630cd55a63dd2409031,0x57167237a6cf3206ab9e97ef7bc5fd408b036961422a9d3b818f19349087f633807c03c,0xaa750fe2148a06d7418ae09791159c1c7dc5358e6ba0be334d11031,0x628f565bd1e71cc8301cd8b3b1ec5f732ece0b1cf93d13c4ec5135fa1bfb45dfeb6603c,0x1d30c94c5f86602f0360df9adb77cb72afe08603b42d73f9352e31e12c0829e17cabe8ac497f870332e3b3e1849,0x3fe7849310485959fc50a11cf6129358ecc48b5dc5ff272099c1e055976cb6dde10f06283e,0x1c9bb9d2353e9a81c0e6beac63cabed04491e618a85200e5d3379335ca5c30f7839,0x5b01195d07efc5301802f96619633bf32e5dead2cdb41db6c74a511c305118737b8b0b203e,0x34cab4640b5baf85434ed00aefa3e09b167faaae17ed43eef3fd360d680c94fa07efbcf3e3aa8275d1ed7b3e049,0x16d19acd1d1211516d82d6ce9b144d1767982efd3d4d6b62c1e71b832],
[0x177396c8c4a98326be32404984afe51416b22bcb205ae8309ae0386833,0x4445730b467403371cf170e31f110b4d08b86be145cc1b41d31824b8a68c04d0b8613a583e,0x13795d04ba1849549a6815252da5b446afc4137a6474ff3848a82b832,0xff2832b947b229cd5e4a2b5aff5a2938c392dfbbcdaeada376c691249721587039,0x44c93971bc227bc62530d3e56df98811c2cc3b94ab648c231963918b704697fcfa2768683e,0x219fb9e3b472502a6e884eb642215304e25fb7da0ba5fa2441d0249375f958d7e6a857f66c13932470bf39d2049,0x1b1c878b6a30c642db82da11c195b95e7ecf4a48fd0122e86fd0f94f6542e6d2cb5f1cbd27b7b91695d19a6a049,0x3aae70142a07e8e04f6fbf64881c5a543681fe8c90f1189c90260b732fb2f2b615d0cb303e,0x1af28ef66764c3e1a49860a9c4c31d838db0349291d1849b2758163503ec11a86fce2f77b30c9ed357dfbee2049,0x1531a5e10e55b5588bcfc231d366b03ad905dd4c250467b8b441d207ef95fb80efcf68703e,0x27f0c7434d6b09731deca918d3798a1a3ce26a75e270a58c39e99d00d5390ac30403ad7e2827e1413481177a049,0xf8a66862490d3053835023c44aa82d2727252f00847815c8171da7dc886bfe8039,0x3ab02a6dd39424b681c4c14895ab63e62c58aa43c6143a25ee9bb8ea70cea7c9ed22e0683e,0x4e705b92f0dd0a0d44e8d7df72cc2f90c6cbf5e36cdd8fa12d4b8ab833,0x5363a91f79a6877f71d33a39bebada56de5b25220e6a8abd85a817937249029a99dfee283e,0x76a881cc3c2118ee2d7426cf7d187c41b167479454a6db9a268fc032],
[0x55096754d6ddd818acb9769a5dfaeb094e3415357072c7ea7cdb0016e660a38f076b2b303e,0x2927a24eea460e62aa5213a6ee7fc0d67a7161f4f36ec8191a3078cbef09e90f73e0d44f9b46319907a98442049,0xff2818d54e0b9aa49b1c61af96db613b881385d5f92f0cf422f0779f3cc7d50039,0x1436ad72db322f3eef3471392070cc22a0e6937bed6583db40e243b7e246cd08c893ee283e,0x136c38550acef2144160af6c0ff14516a010b571a413e7576228fc032,0x21211f146ebad6d1ed8b1ebfa3e02bdbcb2b75c31aaa4750a5638af19349b960039,0x21d3f8eed9a58c507f446aca6b0ca1ca34fcdf2028,0xc0a0c199b5d7ca3d1305c3d210737df311adc55090fe8e5382f,0x623efb6fbbedb4934404b7fa344afd499deae659d829,0xc709220a4cfc959492c5c3da50fdb4087a15b144c58d6b2b02f,0x88af6d790037c21e8335e6984a7762f69e8f6347a829,0x79d9f7fbf5868978b4de5a822366c3484e46cb5ff40e23fb782f,0x628963db9c9d5d624f8fa5bd1bd35fdabae8f95b2829,0xb13c5d710d7490459dac1eeca2da5e24516561a631d22cf2f82f,0x35a40ac1c3b6117bd6adb924f9629e38af4639a06ae1dec6b02f,0x26b3b84d778123e93f4884eedbe21fd02c121d67020ebdb6fb51953db98836],
[0x802927bbe1653436c73f57a35178ea0071f7f4bf1525748847830,0x269a37af3fe9bab83bad26207edf38cf30815ccc62288478b8382bbb1d1036,0x2584b7f059c7fabab1e023dafe9fe8b0bae584734b05752657830,0x6093d942670635697ef11e6c9913e9bd949e7caec66b2fe322aea87c854836,0x882e25280728b38a680375d6c8ed046455d9484133b512bb07830,0x102a8a6207b1d152210d706a31076cf992f7820d50002a,0x1578f13c4a6b61ce7496de6f3d773b31fc685734124eed44bd7030,0xcbabe84fa1920f215c1686999613495f30e0e3ec351fec07d7830,0x5f91a25c68bca0b596c50239c91660a4635812899902ab4955cbf2f893c836,0x26abca4ce4d1d2bb4710071c6db45dcbc4516372048a3e2bd7030,0x8c2bf0709bdd9930a98504db7eb36b2507973324a8b9fe577da81356844836,0x101e554054d411f5b197cc22a0c2b060d54b04ff4ea82a,0x15fcc7ecffaff0881e1db6a344a5d97e716bb8435a6e85b0bbe830,0x101e554054d4710d43d512534b179e4ebb64cb76d2a02a,0x203411379aa6735300df57f08fd047d31e80d1365f16c6b93ae830,0x2151bb776907a41286583a14f402ebe39fdf85f53666ede8106830],
[0x8f827cc10d58479ef8b53623f9283f0ec82d2a40d22cb0dcf5884c35244036,0x255268f6cd2222737b4757b6b557cd1c4e2ddd0030e42b93ae830,0x203d5edcd46042fada70539ead4d5614403fb82028,0x21a12688d2a6e79ff883a89690fba2f0a9bb232028,0x29c4925143d303fc1d0b7ca35bb121eb4b2e212028],
]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def pairCertificateBlocks33 : List (List ℕ) := [
[0x18080402000000200000000000000000000,0x180c06030180c06030180c06030180c0603,0x100804020100804020100c06030180c0603,0x10080402010080402010080402010080402,0x80402010080402010080402,0x48241209048240a08038180a07030180a04,0x68341a0d068341a0d068341a0d06024160a,0x783c1e0e068341a0d068341a0d068341a0d,0x804020100783c1e0f0783820100783c1e0f,0x704020100783c1e0f0783c1c100783c1c10,0x904422110783820100804020100783c1e0f,0x804020100783c1e0e0804020100a8542813,0xb0582c160b0582c160b0582c16070402010,0x6030180c0b0582c160b0582c160b0582c16,0x6030180c06030180c06030180c06030180c,0xb85c2e170b85c2e170b85c2e170b85c2e17],
[0x6030180c06030180c06030180c0b85c2e17,0x6030180c06030180c06030180c,0x1208c4422108803e1b0f074381b0d8683218,0x160ac562b158ac562a148a05027130944824,0x180bc5c2d160b0582c160bc5e2f178b85a2c,0x160ac562b150dc52361b0d46a34198c86231,0x1d0d46a34198c862301c8b8702d160b0582c,0x1f0a852361b0d86c361b0f47a3d1e0ec743a,0x2110482401f8fc7e3f1f104824120904803f,0x211048241209007e3e2110482401f8fc7c42,0x21904803f1f8f8844221104803f1f8fc7e3e,0x21134984b2512490482411c8e46229108643,0x279389c4e271389c4e271007e3f1f1088442,0x2793c9e4f2793c9e4f2793c9e4f2793c9e4f,0x28944a25128944a05028140a0502813c9e4f,0x29144a25128944a25128944a25128944a251],
[0x28140a0502a150a8542a14ca8542a150a853,0x29948a45229144a25128944a25128944a250,0x2a14ca4542a14ca4522a150a65229148a854,0x28140a8542a150a85429944a0502a150a654,0x28944a25128944a25128944a25128140a050,0x2a150a85429948a8542a150a65229144a251,0x29144a25128944a25028140a0542a150a853,0x29948a4522a14ca45229148a85329148a452,0x2c15cac552a940a8532a14ca45429948a454,0x2e16cb4592c960ae562c964b0572b154b259,0x29148a8542a14ca45229180be5f2f178ba5c,0x28140a0542a150a6542a150a6522a150a853,0x29948a45229148a65229148a45229144a251,0x2714ca65229948a45329148a45329148a452,0x271389c4e271389c4e271389c4e271389c4e,0x30984c26130984c26130984c261309389c4e],
[0x30984c26130984c26130984c26130984c261,0x271389c4e27184c26130984c26130984c261,0x4e271389c4e271389c4e,0x379bcdc6e369b0d66a349a0ce6632990c662,0x3e1ecf4793c1dcec753a9d4e874399c8e270,0x40a04fe7e3ea0100803e1ecfe7f3f9fcfc7d,0x4823d1c8e46a31168a44a210e8642a110682,0x4d264fc983e9f12e7b4b2592a9449a492290,0x542a14ea652a9146a250a813e9f4f275389b,0x572d166b3592c562b057ab95aac55aa952a8,0x5daed74b95c2dd6cb55aad566b258ac560af,0x5fafd7cbd5e2fd7ebe5eaf176bf5faf97abc,0x6432190c86431d8cc562b1188c36130982c0,0x6532994ca6532994ca6532592c964b2592c8,0x6733598ce673399ccd6632d94ca6532994ca,0x69349a4d268b45a2d168341a0d067b399cce],
[0x65b399acc65b2d96ce66b3196cb65b2da4d2,0x69b4da2d067b399acc6733598cb6733598cb,0x6e371b6da6cb71b8db6d365b0d76bb59aad4,0x743a1cee672b91c6e271385c2e06fb7dbcdd,0x75badd6ea6432190c774ba1d0e873b99cae8,0x65b2d96cd7633196cb65b2d94ca6532592c9,0x76b35d8cc66bb198cb66bb198cb65b35d8cc,0x6cb5daed66ab51a6f47a3cde4f1783bddccf,0x7abd5c6e271385c2e06fb7dbcdd6e371b6da,0x7c3e1f0f77b3e1f0f87bbd9eaf87c3e1eef6,0x72b91c8e472391f8fc7e3edf6fb7d3e9f4f9,0x73b95c8e473b95c8e47239dcae472391c8e7,0x80c0600ff7fbfdfeff7f3f58ee772b9dcae4,0x81c0e070381c0e07038140a0502814060301,0x8240603008241208ff7fbf9fafd7ebf60703,0x83416070281406030080c06010480c060104],
[0x7fbfdfcfd7ec26130883c1e0d0984c220f07,0x84c26130883c1a070281406030080c060104,0x8140a050280c060301803fdfeff7fbf9fb09,0x7ebf5fb098441e0f0783c1a070381c0e0703,0x80406010480c02090480c020904823fdfcfd,0x83426110783c1a0b098441e0f0682c160501,0x8542a05018040601047fbf9fafd84c220f07,0x8743a1b0c85c3a1d0d8642e150e87436190b,0x8d46631178b45a2b148a44e271288c46210f,0x8fc7a3b1c8dc6a33188bc6e35198c45e2d1b,0x834160b0883c1e0d0582c164b2491c8a4320,0x823f9fafd8441e0f068441e0f0682c220f07,0x9349a4d269349a4d269349a4d269349a0100,0x93c9e4d269349a4d269349a4d269349a4d26,0x93c9e4f2793c9e4f2793c9e4f2793c9e4f27,0x944a25128944a25128944a24f2793c9e4f27],
[0x94ca6532994ca25128944a25128944a25128,0x94ca6532994ca6532994ca6532994ca65329,0x95caa532994ca6532994ca6532994ca65329,0x96cb65b2d96cb65b2c964b2592c95cae572b,0x96cb65b2d96cb65b2d964b2592c964b65b2d,0x94ca65329944a25128944a25128944a25b2d,0x95caa5d2e95cae552e974ba532994ca65329,0x95cae552e974b6592c95cae552b95caa5d2b,0x95caa572b954ba5b2c964ae572a95cae552e,0x964b2512d964b25b2c964ae572a96cb2592b,0x96cb65b2d96cb65b2d96cb65b2d964b2592c,0x944a25128944a25128944a25128944b65b2d,0x94ca6532994ca6532994ca6532994ca65128,0x95cae572a95cae572b954ba532994ca65329,0x95cae572b954b65b2d96cb65b2c964b2592b,0x96cb6592c964b25b2d96cb65b2d964b2592c],
[0x974ba532994ca65128944a2512896cb65b2d,0x95caa5d2b954ba5d2b954ba5d2e95caa5d2e,0x954ae552e95caa5d2e95caa5d2e974b2572a,0x954ae552e964ae552b954ba572a974ba592b,0x99cca633099cce6531984be592c95caa592b,0x99cce6531984ea73399c4e26f369b4d66933,0x9c4de6d369acd275399cce271379b4da6b34,0x974ba83409fcfe7d3d9ecf2793b9d4e67338,0x964b2592b95cae552b95cae552e95cae572a,0x96cb2592c95cae572a95cae572a974b65b2d,0x96cb2592c96cb65b2c964b2572b95caa5b2d,0x974ba5d2e954ba5d2e974ba5328944a25b2d,0x954ba5d2e974aa552e954ba5d2a974ba5d2a,0x974ba552e974ba552a974aa5d2e954ba5d2e,0xa150a552a954ba552a974aa5d2e954aa5d2a,0xa150a8542a150a8542a150a8542a150a8542],
[0xa1d0e8743a1d0e8743a1d0e8542a150a8542,0xa1d0e8743a1d0e8743a1d0e8743a1d0e8743,0xa25128944a25128944a1d0e8743a1d0e8743,0xa25128944a25128944a25128944a25128944,0xa1d0e8743a1d0e8944a25128944a25128944,165699],
]

private def pairCertificateIndices33 : List (List ℕ) := [
[0x40303020100],
[0xf0f0e0e0e0e0e0d0c0b0a0908070605,0x110e0e100f0f0f],
[0x1d1d1d1d1d1c1b1a1918171615141312,0x2d2c2b2a292827262524232221201f1e,0x313030303030303030302f2e2e2e2e2e,0x322e2e2e2e2e2e2e2e2e2e2e2e2e2e],
[0x4241403f3e3d3c3b3a39383736353433,0x5251504f4e4d4c4b4a49484746454443,0x5e5e5e5e5e5d5c5b5a59585756555453,0x696867666564636261605f5e5e5e5e5e,0x797877767574737271706f6e6d6c6b6a,0x807f7f7f7f7f7f7f7f7f7f7e7d7c7b7a,0x83838382818181818181818181818181,0x8581818184838383838383838383],
]

private def squareCertificate33 (n j : ℕ) : ℕ :=
  let indices := ((pairCertificateIndices33[n]?.getD [])[j / 256]?).getD 0
  let block := tableBlock 0 pairCertificateBlocks33 (packedDigit 8 indices (j / 16 % 16))
  tableBlock 0 pairCertificates33 (packedDigit 9 block (j % 16))

-- Packed signed keys for the relative correction columns used in differential products.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private def relativeCorrectionKeys33 : List (List (List ℕ)) := [
[[0x12c081,393345,196737,0x580000000081,0x500000000081,0x480000000081,0]],
[[0x30020400800000000018002002580000000182,0x40014c0100000000000c004002580000000182,0x4000800080000000000c002000c00000000182,0x30012c0000016018004f006000000000000103,0x40012c0000014020004d008000000000000103,0x50012c000001202c004c00a000000000000103,0x2000600000016018001c004000000000000103,0x3000600000014020001a006000000000000103,0x400060000001202c0019008000000000000103,0x12000880100030000001601c0010002000000000000183,0x2000300000014020000e004000000000000103,0x300030000001202c000d006000000000000103,0x800160000000002000000000028102,0x1000160000000004000000000024102,0x800140000000002000000000024102,0x2580000000081],[0xc00000000081,0x600000000081,180353,163969,147585,0]],
[[0x3a0040019001b2024008100a00100020000000800300000000078008083400368150015a03800a301a005480c0028c03800a6008004b00200000000003038a,0xfc008b05000460270022c0800038018004b00600000000002c0b8009e0180000006000c00000000384,0x26001080a80085052004201200068060010201c004b0080000000000280c8009a01c0000008000c00000000404,0x2c001040b400830580041015000640680102020004b00a0000000000240e00098020000000a000c00000000404,0x100005d062002f82e001740880020020004b00400000000002c21000bc0cc006003c00278130004405800a60200000004000600000000388,0x1300056064002b83000158090001c024004b006000000000028100009a0240000006000600000000384,0x2c000a80d40055066002a0150003406800a6028004b00800000000002411800980280000008000600000000404,0x114002a0700016036000a80c0002001c001800800000000002c23800560e8002d03c000e01a00044058004001c0000008000600000000388,0x27800460e40024070001181900038040003001400000000005020000680600040020000000a000600000000385,0x1600021078001103b000840e0001a024001800c0000000000241180032024000000c000600000000384,0x2c0013c0480000004000b000000003d00144130009a024004b002000000000028205,0x340013c0500000008000b0000000040001401480098028004b004000000000024205,0x35001340500000004000a000000004a001381800098028004b002000000000024205,0x2a000700300000004000b00000000410007812000340180018002000000000028205,0x32000700380000008000b000000004400074138003201c0018004000000000024205,0x33000680380000004000a000000004c0006c170003201c0018002000000000024205],[0xa4001000600000010002c00000001300015090000a02b00044110001c00c000c002000000000028207,0x140001306200080040000001000160000000096000903300044128001a010000c004000000000024286,0x31000380200000004000a000000004d0003c160001a010000c002000000000024205,0x400058010000000000120080000002000500000000183,0x80012c00000000600081010000000000060103,0x100012c00000000800053020000000000030103,0x80006000000000800020010000000000030103,0xc00000000000003000258000002c102,0x180000000000000bc004f03000258000002c103,0x310013410000000000000040002580000028182,0x360013410000000000000040002580000028182,0x10000000000000040002580000028102,0x200000000000000e8004d040002580000028103,0x340013014000000000000050002580000024182,0x390013014000000000000050002580000024182,0x3d0013014000000000000050002580000024182],[0x400013014000000000000050002580000024182,0x420013014000000000000050002580000024182,0x14000000000000050002580000024102,0x2800000000000010c004c050002580000024103,0x280007008000000000000020000c0000002c182,0x8000000000000020000c0000002c102,0x100000000000000b4001c020000c0000002c103,0x2a000680c000000000000030000c00000028182,0x2f000680c000000000000030000c00000028182,0x33000680c000000000000030000c00000028182,0xc000000000000030000c00000028102,0x180000000000000d8001a030000c00000028103,0x2d0006410000000000000040000c00000024182,0x320006410000000000000040000c00000024182,0x360006410000000000000040000c00000024182,0x390006410000000000000040000c00000024182],[0x3b0006410000000000000040000c00000024182,0x3c0006410000000000000040000c00000024182,0x10000000000000040000c00000024102,0x200000000000000f00019040000c00000024103,0x440008008000000000000090001101000060000002c183,0x4e00080080000000000000a4001101000060000002c183,0x5600080080000000000000b4001101000060000002c183,0x80000000000000c0001101000060000002c103,0x1000000000000019000220b8001001000060000002c104,0x80000000000000b8001001000060000002c103,0x6600088080000000000000b8001001000060000002c183,0x230003808000000000000020000600000028182,0x280003808000000000000020000600000028182,0x2c0003808000000000000020000600000028182,0x2f0003808000000000000020000600000028182,0x8000000000000020000600000028102],[0x100000000000000c4000e020000600000028103,0x26000340c000000000000030000600000024182,0x2b000340c000000000000030000600000024182,0x2f000340c000000000000030000600000024182,0x32000340c000000000000030000600000024182,0x34000340c000000000000030000600000024182,0x35000340c000000000000030000600000024182,0xc000000000000030000600000024102,0x400000000000a010000580000000102,0x8000000000009020000580000000102,0x4000000000009010000500000000102,0x12c081,393345,196737,0x580000000081,0x500000000081],[0x480000000081,0]],
[[0xa7802fc4dc00da26a008e920005f48e001b8468017621e00b09040057882002b83f8015a1d0006e8e20036462001162b0005e12800150890038040802301fc01000f20070077003642e80118170008b0a2003003f000b01e80054074001c03200088130028c06800a601c004b008000000100030000001653c015d26a006c922005f88e002ee46800db230006c90f0057483002c0418015f20000ad8fc0038479802623a800de1d000958e400368710023a2a8005d12c00158870037c42801ba21000d9102008087f0045c3e802201f001000f2006d0770037c3a801ba1d000d909e002f84c00174208005a090004f02e000800b00080038000001000180020000000000010a7,0x58801402b8008095800400928027a42401001e400678f2002ac7700152344008413c0011887004003b8015a17c00850bc0042040000901f8004607c001a02000408080012c0280000008000c0000005158002a497002844ac014025400a0927004f8930015449400a9224008290f0041c858020242400ad1da00648b600158448020222000ac10e0055886002a440001901fc00c70fc0063078002b03b801561d800a90a0002b84e00158130009a060000e026005480c0008004000000140018004000000000000b21,0x5ac00e62ca00609320048c988024445c00e622c0073915003987d8014c3e800a41ea00618f4003087980182374008214e0010889003683f8015a18800830c20041043000882100042088001902600518110020404800960180000006000600000024b58014859c00e32cc00709320029498801484b4011f258008f12b004748a8015044400e4220007190f0038461000a822c00a711400530890029043801b220c00b01040057881002b43d8014e1e800a60f200520530015428800a80a4004c036000680f0014c04800000180018006000000000000da0,0x2900049139002507d8011639c00961cc004a8e10024c700012424c001e0e800460730022c258009e0b8001a0180000009000600080016000000026800499330024876001082a0005108a0026834000700600096024000000200000000002880a,0x2a800469450023c8b801163a800911d200480e400238718011a258001d0f8004607b0022c298009e0c4001901a000000a000600100016000000026e0047136002347c001042ac0050090002603c000700680096028000000400000000002480a,0x16300218ae8011048c00841e400450f100224770010e3b4008613c000d87d002143e00108150004d070000c8110020406800000280018002000500000000ac0010e55c008622600410b5001383c001061dc008209e002603d000680680096028000000200000000002488c,0x26e0035136001a087000e0428006f20e00370fb001b07d000ba3e4006813c000a89a000503a000ae1c800560c0002783500044160001c030000000c00060010002c0000000560006e2a8003413f001a49d800d84e0006b20a00368fc0017875000ac30400510b40026833000400600096018000000200000000002898f,0x588006128600321430018c8b000ba434006621600328fe001887e000c22740012106002f880001743b800aa1d400540d0002783d00044178001a034000000e00060020002c00000004f8006227800309180017889000ce3d8005418800280a20004c42800c0174004c076000800f0014c068009601c0000004000000000024a0f,0x2c8002c15b0016890800ac43c005c21a002d9080016483000b027c000f106002b88100158348009a0d8000d01a000000700030008001400000002b2002c9570016088800a8338004e0c8002603b00038068009601c000000200000000002480a,0x127000f0920007448c003b234001c119000d87e800542dc0015166000a082000b43c800481e000230bc000e04a00044208001c0300020012000000600030008001600000002b6001d14b000dca4000723fc002b1d600118c50007840000581f8002a0b0000d048000400480030018000000200000000002898e,0x2c00017150000c0a780062538003024c0019925000c88e8005e470002e23200150b6000483e000441ec00210cc000e05200044220001a028000000e00060020002c000000059000302940017949000b8958006a4a8003423600158f400084640003a2ec00130b6000c85000040050003001c000000400000000002498f,0x2c4001295f0009c940005249c002824a00131240009491000462e0000f106001108200084338003412c000d014000000700030008001400000002b8001315b000948780042340001b0c4000c85000038050003001c000000200000000002480a,0x43c00511ca0027074001340480096008000b00200000000002499000a43d800500f4002786f0013004800000080000002000500000000388,0x44c001e1ce000d872000680300030008000b002000000000024a18003e3e8001d0f0000e06d0006403000000080000002000500000000388,0x4780015234000a1060004c740001e1e400110e00007003000300100016004000000000049590005caa0002c40400120ee000806b0003401800000080000002000500000000509,0x1080040476001b433800ad0e00051868002a430001460e00053020002580800000000001841801001d4006c8480020414000400400000010000c00000000507],[0x10d0040478801b434c00ad0e00051868002a430001460e00053020002580800000000001842c01001de006c8480020414000400400000010000c00000000507,0x111004047a801b435c00ad0e00051868002a430001460e00053020002580800000000001843c01001e6006c8480020414000400400000010000c00000000507,0x22800808f80036838001461a000a90c000518380014c0800096020000000000060480020414000400400000010000c00000000485,0x1160040489002003e800da1ec006c8700028c340015218000a307000298100012c0400000000000c1b400568480020414000400400000010000c00000000586,0x44801001ec006c8700028c340015218000a307000298100012c0400000000000c1b400568480020414000400400000010000c00000000486,0x112004007b001b21c000a30d000548600028c1c000a6040004b0100000000000308b802023ec00da1b400568480020414000400400000010000c00000000488,0x1800000060001800000000cc002303c000380c0004b03000000000002c185,0x65801160c00000030000c00000000498009e0c0004b03000000000002c204,0x344008c196004587d0007018000000600018000000011e0022c498009e0c0004b03000000000002c305,0x4a8009a0e00000040000c000000009300108338008519a004207a0006830001020e0004b040000000000028208,0x4d0009a0e00000040000c000000009a0010834c00851a4004207f0006830001020e0004b040000000000028208,0x3800000100003000000001ae00428830006830001020e0004b040000000000028186,0xd6002101c000000800018000000009e0013430001020e0004b040000000000028205,0x6d0010a358008410c000d0380000010000300000000280004209e0013430001020e0004b040000000000028306,0x4c000981000000050000c00000000990010434400831a0004107d000643400102100004b050000000000024208,0x4e800981000000050000c00000000a00010435800831aa0041082000643400102100004b050000000000024208],[0x50800981000000050000c00000000a48010436800831b20041086000643400102100004b050000000000024208,0x52000981000000050000c00000000a70010437400831b80041089000643400102100004b050000000000024208,0x53000981000000050000c00000000a80010437c00831bc004108b000643400102100004b050000000000024208,0x4000000140003000000001c0004188c000643400102100004b050000000000024186,0xdf0020820000000a0001800000000a7001303400102100004b050000000000024205,0x700010637c0082118000c84000000140003000000002a000410a7001303400102100004b050000000000024306,0x39000600e800088580014c2000000040000c00000000e20017c3900020100004b02000000000002c305,0x460005d1d200300df001743c8002216000530800000010000300000000468005e1ce002f8a70013c3b80020100004b02000000000002c407,0x470005d1da00300df001743e8002216000530800000010000300000000478005e1d6002f8a70013c3d80020100004b02000000000002c407,0x78000c037c005d10000088580014c2000000040000c000000012100178538009e100004b02000000000002c385,0x3c800601dc002f8df0017441000221f800100b000298400000008000180000000246002f11f00174538009e100004b02000000000002c486,0x77000be37c005d0fc00080580014c2000000040000c000000011f00174538009e100004b02000000000002c385,0x490005e1dc002f8df001743f000201600053080000001000030000000047c005d1e600300a70013c4180022100004b02000000000002c407,0x2a4004d090000001800030000000047c00561c6002b8e100158398001c120004b030000000000028207,0x2b8004d09000000180003000000004b400561d0002b8e6001583c0001c120004b030000000000028207,0x2400000060000c00000000ec0015c3e0001c120004b030000000000028185],[0x4e400561d4002b048000000c0001800000001de002b8b2001343f8001c120004b030000000000028286,0x75000ac1200000030000600000000590009a120004b030000000000028204,0x3c400571d4002b081000382400000060000c000000013b00158590009a120004b030000000000028305,0x5600098140000004000060000000095800a839800551c8002a0760003434000a6140004b040000000000024208,0x588009814000000400006000000009c800a83ac00551d2002a07b0003434000a6140004b040000000000024208,0x5a800981400000040000600000000a1000a83bc00551da002a07f0003434000a6140004b040000000000024208,0x5c000981400000040000600000000a3800a83c800551e0002a0820003434000a6140004b040000000000024208,0x5d000981400000040000600000000a4800a83d000551e4002a0840003434000a6140004b040000000000024208,0x5000000100001800000001ea002a8850003434000a6140004b040000000000024186,0xa4800a83cc00540a000000200003000000003d4005517600260850003434000a6140004b040000000000024287,0xf3001502800000080000c00000000bb0013034000a6140004b040000000000024205,0x44c002b1f000168a000070440002216000200700000020000300000000444002a1ec00160f4000a843000200e0001804000000000002c407,0x3f4002d11a0008858000801c00000080000c00000000fb000b045800200e0001804000000000002c305,0x48c002a20200168f9000a8488002216000200700000020000300000000494002b1fe00160a50007047800200e0001804000000000002c407,0x820005a3e4002a1280008858000801c00000080000c0000000128000ac52800380e0001804000000000002c385,0x418002d20400160f9000a84b0002224800100b0001003800000100001800000002540015926000a852800380e0001804000000000002c486],[0x81000583e4002a1240008058000801c00000080000c0000000126000a852800380e0001804000000000002c385,0x4ac002b20400160f9000a8490002016000200700000020000300000000498002a20e00168a5000704b800220e0001804000000000002c407,0x51000341800020080000002800030000000046c00231ee00120f60008c438001c1000018050000000000028287,0x5380034180002008000000280003000000004a400231f800120fb0008c460001c1000018050000000000028287,0x5580034180002008000000280003000000004c8002320000120ff0008c480001c1000018050000000000028287,0x600008020000000a0000c000000010300090498001c1000018050000000000028205,0x1020008c3000040100000005000060000000057000341000018050000000000028284,0x8280048408002312a00070600008020000000a0000c00000001390008c57000341000018050000000000028385,0x2940019090000003000030000000049000211f400110f900084450001a1200018060000000000024207,0x2a8001909000000300003000000004c800211fe00110fe00084478001a1200018060000000000024207,0x2b8001909000000300003000000004ec0021206001110200084498001a1200018060000000000024207,0x2c400190900000030000300000000500002120c0011105000844b0001a1200018060000000000024207,0x2cc0019090000003000030000000050800212100011107000844c0001a1200018060000000000024207,0x2d00019090000003000030000000050800212120011108000844c8001a1200018060000000000024207,0x24000000c0000c0000000109000884c8001a1200018060000000000024185,0x840004212000000600006000000005a000321200018060000000000024204],[0x2d4004d09000258080000000000141200000010000580000000203,0xcf0013c5d0009a120004b01000000000002883800a21200000010000580000000284,0x33c004f09000258080000000000141200000010000580000000203,0x10b00144678009e120004b0100000000000285f0009a1200000010000580000000284,0x2e0004c0a000258100000000000121400000020000580000000203,0xeb0013c5e80098140004b02000000000002485000a01400000020000580000000284,0xeb0013c6080098140004b02000000000002487000a01400000020000580000000284,0xeb0013c6200098140004b02000000000002488800a01400000020000580000000284,0xeb0013c6300098140004b02000000000002489800a01400000020000580000000284,0x3ac004f0a000258100000000000121400000020000580000000203,0x11400140758009e140004b02000000000002463800981400000020000580000000284,0x108001386600098140004b010000000000024728009a1400000010000500000000284,0x116001386880098140004b010000000000024750009a1400000010000500000000284,0x354004c0a000258080000000000121400000010000500000000203,0xee001346c00098140004b010000000000024910009c1400000010000500000000284,0xee001346d00098140004b010000000000024920009c1400000010000500000000284],[0x3b8004d0a000258080000000000121400000010000500000000203,0x12500138770009a140004b0100000000000246d800981400000010000500000000284,0xf1000784f000340c000180100000000000285c000380c00000010000580000000284,0x28c001a060000c0080000000000140c00000010000580000000203,0xbd0007053800340c00018010000000000028818003c0c00000010000580000000284,0x2f4001c060000c0080000000000140c00000010000580000000203,0x106000785e800380c0001801000000000002855000340c00000010000580000000284,0xf40007450800320e000180200000000000246a000380e00000020000580000000284,0x2980019070000c0100000000000120e00000020000580000000203,0xd90007055000320e00018020000000000024830003a0e00000020000580000000284,0xd90007056800320e00018020000000000024848003a0e00000020000580000000284,0xd90007057800320e00018020000000000024858003a0e00000020000580000000284,0xd90007058000320e00018020000000000024860003a0e00000020000580000000284,0x364001c070000c0100000000000120e00000020000580000000203,0x10c000746c800380e0001802000000000002458000320e00000020000580000000284,0xf50006c5a800320e0001801000000000002467000340e00000010000500000000284],[0x1030006c5d000320e0001801000000000002469800340e00000010000500000000284,0x10c0006c5f000320e000180100000000000246b800340e00000010000500000000284,0x3040019070000c0080000000000120e00000010000500000000203,0xda0006861800320e0001801000000000002489800360e00000010000500000000284,0xda0006862000320e000180100000000000248a000360e00000010000500000000284,0x368001a070000c0080000000000120e00000010000500000000203,0x1140006c6d000340e0001801000000000002462000320e00000010000500000000284,0x39c00151c6000a0a400044438001c060000c01000000000002851000200600000010000580000000384,0x3d400151e2000a0a900044460001c060000c01000000000002853800200600000010000580000000384,0x3f800151f4000a0ad00044480001c060000c01000000000002855800200600000010000580000000384,0x10300054580002224c000e03000060080000000000140600000010000580000000303,0x59000222b8001003000060080000000000140600000010000580000000283,0x101000505700020060000c0100000000000284a8001c0600000010000580000000284,0x4180015202000a0ae000400c00018020000000000050b3000444a8001c0600000010000580000000305,0x3980012180000888a000341000018040000000000048eb0004c5f000200800000020000580000000305,0x3d0001218a000888f000341000018040000000000048f90004c61800200800000020000580000000305],[0x3f400121920008893000341000018040000000000049020004c63800200800000020000580000000305,0xcc000444b0001a080000c02000000000002483800260800000020000580000000284,0x33800111940008098000341000018040000000000049090004c82000240800000020000580000000305,0xca000404c8001a080000c02000000000002482800240800000020000580000000284,0x42400131940008099000341000018040000000000049050004867800220800000020000580000000305,0x6500020080000c02000000000002467800220800000020000580000000204,0xe10003c4f0001a080000c0100000000000245b8001c0800000010000500000000284,0xef0003c518001a080000c0100000000000245e0001c0800000010000500000000284,0xf80003c538001a080000c010000000000024600001c0800000010000500000000284,0xfd0003c550001a080000c010000000000024618001c0800000010000500000000284,0x2b0000d04000060080000000000120800000010000500000000203,0xc500038568001a080000c010000000000024800001e0800000010000500000000284,0x314000e04000060080000000000120800000010000500000000203,0x200000008000280000000040000b010000000000024183,0x54002040e000000000018038002580000000182,0x700014c1c00000000000c070002580000000182],[0x70000800e00000000000c038000c00000000182,0x2a00096000000b0a8000000000000102,0x540012c0000016284004f0a8000000000000103,0x700012c00000142a0004d0e0000000000000103,0x3800096000000a0e0000000000000102,0xac001343800096000000a0e0000000000000182,0xb5001343800096000000a0e0000000000000182,0x700012c00000142e8004d0e0000000000000103,0x8c0012c00000122ac004c118000000000000103,0x8c0012c00000122bc004c118000000000000103,0x8c0012c00000122c8004c118000000000000103,0x8c0012c00000122d0004c118000000000000103,0x46000960000009118000000000000102,0xb50013046000960000009118000000000000182,0x8c0012c00000122e0004c118000000000000103,0x8c0012c00000122ec004c118000000000000103],[0x8c0012c00000122f4004c118000000000000103,0xbe0013046000960000009118000000000000182,0x8c0012c0000012300004c118000000000000103,0x8c0012c0000012308004c118000000000000103,0xc30013046000960000009118000000000000182,0x8c0012c0000012310004c118000000000000103,0xc50013046000960000009118000000000000182,0x1c00030000000b070000000000000102,0x8b000701c00030000000b070000000000000182,0x38000600000016250001c070000000000000103,0x54000600000014234001a0a8000000000000103,0x54000600000014244001a0a8000000000000103,0x2a00030000000a0a8000000000000102,0x94000682a00030000000a0a8000000000000182,0x54000600000014268001a0a8000000000000103,0x9d000682a00030000000a0a8000000000000182],[0xa2000682a00030000000a0a8000000000000182,0x54000600000014290001a0a8000000000000103,0x7000060000001224000190e0000000000000103,0x7000060000001225000190e0000000000000103,0x7000060000001225c00190e0000000000000103,0x7000060000001226400190e0000000000000103,0x7000060000001226800190e0000000000000103,0x380003000000090e0000000000000102,0x9a00064380003000000090e0000000000000182,0x7000060000001227400190e0000000000000103,0x7000060000001228000190e0000000000000103,0x7000060000001228800190e0000000000000103,0x7000060000001228c00190e0000000000000103,0xa300064380003000000090e0000000000000182,0x7000060000001229400190e0000000000000103,0x7000060000001229c00190e0000000000000103],[0x700006000000122a000190e0000000000000103,0xa800064380003000000090e0000000000000182,0x700006000000122a400190e0000000000000103,0x700006000000122a800190e0000000000000103,0xaa00064380003000000090e0000000000000182,0xa900064380003000000090e0000000000000182,0xe6000881c0003000000161c40010038000000000000183,0xee000881c0003000000161d40010038000000000000183,0x7a000440e00018000000b038000000000000182,0xf80008878000400e00018000000b038000000000000202,0x78000400e00018000000b038000000000000182,0xf0000801c0003000000161f40011038000000000000183,0x100000881c0003000000161f80010038000000000000183,0x83000440e00018000000b038000000000000182,0x10a0008881000400e00018000000b038000000000000202,0x81000400e00018000000b038000000000000182],[0x102000801c0003000000162180011038000000000000183,0x88000440e00018000000b038000000000000182,0x1140008886000400e00018000000b038000000000000202,0x86000400e00018000000b038000000000000182,0x10c000801c00030000001622c0011038000000000000183,0x8c000440e00018000000b038000000000000182,0xe00018000000b038000000000000102,0x1c0003000000162340011038000000000000103,0x1c0003000000162200010038000000000000103,0x3800060000002c46800222200010038000000000000104,0x118000881c0003000000162200010038000000000000183,0x380003000000141c8000e070000000000000103,0x380003000000141d8000e070000000000000103,0x380003000000141e4000e070000000000000103,0x1c00018000000a070000000000000102,0x7b000381c00018000000a070000000000000182],[0x380003000000141fc000e070000000000000103,0x38000300000014208000e070000000000000103,0x84000381c00018000000a070000000000000182,0x3800030000001421c000e070000000000000103,0x89000381c00018000000a070000000000000182,0x8b000381c00018000000a070000000000000182,0x3800030000001422c000e070000000000000103,0x540003000000121d4000d0a8000000000000103,0x540003000000121e4000d0a8000000000000103,0x540003000000121f0000d0a8000000000000103,0x540003000000121f8000d0a8000000000000103,0x540003000000121fc000d0a8000000000000103,0x2a0001800000090a8000000000000102,0x54000300000012208000d0a8000000000000103,0x54000300000012214000d0a8000000000000103,0x5400030000001221c000d0a8000000000000103],[0x54000300000012220000d0a8000000000000103,0x54000300000012228000d0a8000000000000103,0x54000300000012230000d0a8000000000000103,0x54000300000012234000d0a8000000000000103,0x54000300000012238000d0a8000000000000103,0x5400030000001223c000d0a8000000000000103,0xe000160000000038000000000028102,0x1c000160000000070000000000024102,0xe000140000000038000000000024102,0x2580000000081,0xc00000000081,0x600000000081,180353,163969,147585,0]],
]

private def repeatedKeyUnit (len : ℕ) : ℕ :=
  ((1 <<< (29 * len)) - 1) / (keyRadix - 1)

private def cachedCorrectionKeys33 (n j : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let (index, offset) := correctionIndex33 n j
  let data := tableBlock 0 (relativeCorrectionKeys33[n]?.getD []) index
  let posLen := data &&& 127
  let negLen := (data >>> 7) &&& 127
  let posBits := packedDigit (29 * posLen) (data >>> 14) 0
  let negBits := data >>> (14 + 29 * posLen)
  let s := offset * 262144
  let ps := repeatedKeyUnit posLen
  let ns := repeatedKeyUnit negLen
  ((posBits + s * ps, ps), (negBits + s * ns, ns))

private def appendPackedKeys (l r : ℕ × ℕ) : ℕ × ℕ :=
  let step := (keyRadix - 1) * l.2 + 1
  (l.1 + step * r.1, l.2 + step * r.2)

private def packedFaceKeys (shift : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0, _, p, n, ones => ((p,ones),(n,ones))
  | fuel + 1, code, p, n, ones =>
    if code == 0 then ((p,ones),(n,ones))
    else
      let face := code &&& 4095
      let row := (shift + (face >>> 5)) * 262144
      let axis := (face >>> 1) &&& 15
      let u := p * keyRadix + row
      let v := n * keyRadix + row
      let next := packedFaceKeys shift fuel (code >>> 12)
      let ones' := ones * keyRadix + 1
      bif face &&& 1 == 0 then next (u + axis) v ones' else next u (v + axis) ones'

private def packedVerticalAux (faces : List (List ℕ)) (j : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ)
  | [] => ((0,0),(0,0))
  | (endCol, startRow, width, rowWidth) :: blocks =>
    if j < endCol then
      packedFaceKeys (startRow + j / width * rowWidth) 5
        ((faces.headD [])[j % width]?.getD 0) 0 0 0
    else packedVerticalAux faces.tail (j - endCol) blocks

private def packedVertical33 (n j : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  packedVerticalAux faceTable33 (j - topRank33 n)
    (if j < topRank33 n then [] else verticalBlocks33 n)

private def cachedColumnKeys33 (n j : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let (vp,vn) := packedVertical33 n j
  let (cp,cn) := cachedCorrectionKeys33 n j
  (appendPackedKeys vp cp, appendPackedKeys vn cn)

private def checkCachedColumnKeys33 (n j : ℕ) : Bool :=
  cachedColumnKeys33 n j == packedColumnKeys (rank33Fast n) (complete33 n j)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cachedColumnKeys33_checked (n : ℕ) (hn : n ≤ 3) (j : ℕ)
    (hj : j < rank33Fast (n + 1)) :
    cachedColumnKeys33 n j = packedColumnKeys (rank33Fast n) (complete33 n j) := by
  apply beq_iff_eq.mp
  change checkCachedColumnKeys33 n j = true
  interval_cases n
  · exact ((checkedBlocks (f := checkCachedColumnKeys33 0) 0 16 1 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj
  · exact ((checkedBlocks (f := checkCachedColumnKeys33 1) 0 16 6 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj
  · exact ((checkedBlocks (f := checkCachedColumnKeys33 2) 0 16 23 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj
  · exact ((checkedBlocks (f := checkCachedColumnKeys33 3) 0 16 63 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj

private def columnProductsWithKeys {I : Type} (keys : I → (ℕ × ℕ) × (ℕ × ℕ))
    (row : ℕ → I) (upper : List SparseTerm) : ℕ × ℕ :=
  upper.foldr (fun (r,a,z) (ps,ns) =>
    let (loPos,loNeg) := keys (row r)
    let w := a % 512 * 512
    bif z == 1 then (shiftProductKeys w loPos ps, shiftProductKeys w loNeg ns)
    else (shiftProductKeys w loNeg ps, shiftProductKeys w loPos ns)) (1,1)

private theorem cachedColumnProducts33_eq (n : ℕ) (hn : n ≤ 3) (j : ℕ) :
    columnProductsWithKeys (cachedColumnKeys33 n) (fun i => i % rank33Fast (n + 1))
        (complete33 (n + 1) j) =
      packColumnProducts (complete33 n) (fun i => i % rank33Fast (n + 1))
        (rank33Fast n) (complete33 (n + 1) j) := by
  unfold columnProductsWithKeys packColumnProducts
  congr 1
  funext t acc
  obtain ⟨r,a,z⟩ := t
  dsimp only
  rw [cachedColumnKeys33_checked n hn _ (Nat.mod_lt _ (by interval_cases n <;> decide +kernel))]

private def checkSquare33 (n j : ℕ) : Bool :=
  if j < rank33Fast (n + 2) then
    let (ps,ns) := columnProductsWithKeys (cachedColumnKeys33 n) (fun i => i % rank33Fast (n + 1))
      (complete33 (n + 1) j)
    let data := squareCertificate33 n j
    checkPackedPairs (compareProductKeys 8 (indexedPairRep n33PairRows)) 1500 ps ns (data % 2048) (data / 2048)
  else true

private theorem checkedPairsSquare33 (n : ℕ) (hn : n ≤ 3)
    (hprod : ∀ a b, boundedWord 3 wordsN33 a * boundedWord 3 wordsN33 b =
      boundedWord 3 wordsN33 (indexedPairRep n33PairRows (a, b)).1 *
        boundedWord 3 wordsN33 (indexedPairRep n33PairRows (a, b)).2)
    (hc : ∀ j < rank33 (n + 2), checkSquare33 n j = true) :
    (diff33 n).comp (diff33 (n + 1)) = 0 := by
  apply liftColumns_comp_eq_zero
  intro i
  rw [col33_eq (n + 1) (by omega) i, show col33 n = _ from funext (col33_eq n (by omega))]
  have hlt : i.val < rank33Fast (n + 2) := by
    rw [show rank33Fast (n + 2) = rank33 (n + 2) by interval_cases n <;> decide +kernel]
    exact i.isLt
  have hcheck := hc i.val i.isLt
  unfold checkSquare33 at hcheck
  rw [if_pos hlt] at hcheck
  rw [cachedColumnProducts33_eq n hn] at hcheck
  change checkSparsePairs (complete33 n) (fun i => i % rank33Fast (n + 1))
    (rank33Fast n) (complete33 (n + 1) i.val) 8 (indexedPairRep n33PairRows)
      (squareCertificate33 n i.val) = true at hcheck
  have hr : rank33Fast (n + 1) = rank33 (n + 1) := by interval_cases n <;> decide +kernel
  have hs : rank33Fast n = rank33 n := by interval_cases n <;> decide +kernel
  rw [hr, hs] at hcheck
  exact freeLift_eq_zero_of_sparsePairs _ _ _ _ (boundedWord_mod 3 wordsN33)
    _ (rank33_pos n (by omega)) (by interval_cases n <;> decide +kernel)
    (fun i => by simp only [numberedRow, Nat.mod_mod])
    _ (fun j => complete33_signs n j.val) (complete33_signs (n + 1) i.val)
    8 word33_central (indexedPairRep n33PairRows) hprod _ hcheck

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem solution_of_numeric_checks
    (hW32 : ∀ i < 16 * n32Coefficients.length, checkWordCoefficients wordsN32 n32Coefficients i = true)
    (hW33 : ∀ i < 16 * n33Coefficients.length, checkWordCode (wordAt33 i) n33Coefficients i = true)
    (hR32 : ∀ i < 16 * n32PairRows.length, checkPairRepRow (checkBoundedProduct n32Coefficients 13) n32PairRows i = true)
    (hR33 : ∀ i < 16 * n33PairRows.length, checkPairRepRow checkRepCode n33PairRows i = true)
    (hS32 : ∀ n ≤ 4, support32 n) (hS33 : ∀ n ≤ 4, support33 n)
    (hQ32 : ∀ n ≤ 4, ∀ j < rank31 (n + 1), compareQuotient32 n j = true)
    (hQ33 : ∀ n ≤ 4, ∀ j < rank32 (n + 1), compareQuotient33 n j = true)
    (hD32 : ∀ n ≤ 3, ∀ j < rank32 (n + 2), checkSquare32 n j = true)
    (hD33 : ∀ n ≤ 3, ∀ j < rank33 (n + 2), checkSquare33 n j = true) :
    type_of% @OMA.S_mo_288986.main := by
  refine solution_of_checked_differentials (concrete_exact_zero
    (hS32 0 (by omega)) (hS33 0 (by omega)) (hQ32 0 (by omega)) (hQ33 0 (by omega))) ?_
  intro n hn
  apply concrete_exact_succ n hn
    (fun m hm => hS32 m (by omega)) (fun m hm => hS33 m (by omega))
    (fun m hm => hQ32 m (by omega)) (fun m hm => hQ33 m (by omega))
  · exact checkedSparseSquare rank32 complete32 _ (boundedWord_mod 2 wordsN32) 3 word32_central
      _ (checkedReps32 hW32 hR32) n (rank32_pos n (by omega)) (rank32_pos (n + 1) (by omega))
      _ _ (col32_eq n (by omega)) (col32_eq (n + 1) (by omega)) (hD32 n hn)
  · exact checkedPairsSquare33 n hn (checkedReps33 hW33 hR33) (hD33 n hn)

private theorem checkedRange (m : ℕ) (f : ℕ → Bool) (h : (List.range m).all f = true) :
    ∀ j < m, f j = true :=
  fun j hj => List.all_eq_true.mp h j (List.mem_range.mpr hj)


private def degreeEnds33 (n : ℕ) : List ℕ :=
  [[1], [6,14], [15,63,91], [20,140,308,364], [15,175,595,931,1001],
    [6,126,686,1526,1946,2002]][n]?.getD []

private theorem rowBlockStart33_mono (n : ℕ) : Monotone (rowBlockStart33 n) :=
  fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem degreeEnds33_get (n : ℕ) (hn : n ≤ 5) (q : Fin (n + 1)) :
    (degreeEnds33 n)[q.val]? = some (rowBlockStart33 n (q.val + 1)) := by
  interval_cases n <;> fin_cases q <;> decide +kernel

private def fastDegree33 (n j : ℕ) : ℕ :=
  n - (degreeEnds33 n).findIdx (fun upper => decide (j < upper))

private theorem fastDegree33_eq (n : ℕ) (hn : n ≤ 5) (j : Fin (rank33 n)) :
    fastDegree33 n j.val = quotientDegree 8 rank32 n j := by
  let q := (finSigmaFinEquiv.symm j).1
  let p := (finSigmaFinEquiv.symm j).2
  have hp : p.val < rowBlockSize33 n q.val := p.isLt
  have hj := congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply j)
  rw [finSigmaFinEquiv_apply] at hj
  change (∑ t : Fin q.val, rowBlockSize33 n t.val) + p.val = j.val at hj
  rw [Fin.sum_univ_eq_sum_range] at hj
  change rowBlockStart33 n q.val + p.val = j.val at hj
  have hlen : (degreeEnds33 n).length = n + 1 := by interval_cases n <;> decide +kernel
  have hget (t : ℕ) (ht : t < (degreeEnds33 n).length) :
      (degreeEnds33 n)[t] = rowBlockStart33 n (t + 1) := by
    have hh := degreeEnds33_get n hn ⟨t, hlen ▸ ht⟩
    rw [List.getElem?_eq_getElem ht] at hh
    exact Option.some.inj hh
  have hq : q.val < (degreeEnds33 n).length := hlen.symm ▸ q.isLt
  have hidx : (degreeEnds33 n).findIdx (fun upper => decide (j.val < upper)) = q.val := by
    apply (List.findIdx_eq hq).mpr
    constructor
    · simp only [hget, decide_eq_true_eq]
      have hsucc : rowBlockStart33 n (q.val + 1) = rowBlockStart33 n q.val + rowBlockSize33 n q.val :=
        Finset.sum_range_succ _ _
      rw [hsucc]
      omega
    · intro t ht
      simp only [hget, decide_eq_false_iff_not]
      have h := rowBlockStart33_mono n (show t + 1 ≤ q.val by omega)
      omega
  change n - _ = n - q.val
  rw [hidx]

private def supportThreshold33 (n p : ℕ) : ℕ :=
  if p == 0 then rank33Fast n
  else if n < p then 0
  else ((degreeEnds33 n)[n - p]?).getD 0

private theorem supportThreshold33_eq (n : ℕ) (hn : n ≤ 5) (p r : ℕ) (hr : r < rank33Fast n) :
    Nat.ble (supportThreshold33 n p) r = decide (fastDegree33 n r < p) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.ble_eq, decide_eq_true_eq, supportThreshold33]
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    omega
  split
  · unfold fastDegree33
    omega
  rename_i hp hpn
  have h : n - p < (degreeEnds33 n).length := by
    have hl : (degreeEnds33 n).length = n + 1 := by interval_cases n <;> decide +kernel
    omega
  rw [List.getElem?_eq_getElem h, Option.getD_some]
  have he : n - p < (degreeEnds33 n).findIdx (fun d => decide (r < d)) ↔
      (degreeEnds33 n)[n - p] ≤ r := by
    have hsort : (degreeEnds33 n).Pairwise (· ≤ ·) := by interval_cases n <;> decide +kernel
    constructor
    · intro hi
      have he := List.not_of_lt_findIdx (p := fun d => decide (r < d)) hi
      simpa only [decide_eq_false_iff_not, Nat.not_lt] using he
    · intro ht
      apply List.lt_findIdx_of_not h
      intro i hi
      have hi' : (degreeEnds33 n)[i] ≤ (degreeEnds33 n)[n - p] := by
        rcases lt_or_eq_of_le hi with hlt | rfl
        · exact List.pairwise_iff_getElem.mp hsort _ _ _ _ hlt
        · exact le_rfl
      simpa only [decide_eq_true_eq, Nat.not_lt] using hi'.trans ht
  rw [← he]
  unfold fastDegree33
  have hpos : 0 < p := by
    by_contra hp'
    exact hp (beq_iff_eq.mpr (by omega))
  omega

private def checkFastSupport33 (n j : ℕ) : Bool :=
  if j < rank33Fast (n + 1) then
    let lo := supportThreshold33 n (fastDegree33 (n + 1) j)
    (rawCorrection33 n j).all fun t => Nat.ble lo (t.1 % rank33Fast n)
  else true

private theorem checkFastSupport33_eq (n : ℕ) (hn : n ≤ 4) (j : ℕ)
    (hj : j < rank33 (n + 1)) :
    checkFastSupport33 n j = checkCorrectionSupport 8 rank32 n rawCorrection33 j := by
  have hr := rank33_pos n hn
  have hfast : rank33Fast n = rank33 n := by interval_cases n <;> decide +kernel
  have hh : j < rank33Fast (n + 1) := by
    rw [show rank33Fast (n + 1) = rank33 (n + 1) by interval_cases n <;> decide +kernel]
    exact hj
  rw [checkCorrectionSupport, dif_pos hj, dif_pos hr, checkFastSupport33, if_pos hh]
  apply congrArg ((rawCorrection33 n j).all)
  funext t
  rw [supportThreshold33_eq n (by omega) _ _ (Nat.mod_lt _ (hfast.symm ▸ hr)), hfast]
  change decide (fastDegree33 n (numberedRow hr t.1).val < fastDegree33 (n + 1) (⟨j, hj⟩ : Fin _).val) = _
  rw [fastDegree33_eq n (by omega), fastDegree33_eq (n + 1) (by omega)]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem support33_checked (n : ℕ) (hn : n ≤ 4) : support33 n := by
  intro j hj
  rw [← checkFastSupport33_eq n hn j hj]
  interval_cases n
  · exact ((checkedBlocks (f := checkFastSupport33 0) 0 16 1 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj
  · exact ((checkedBlocks (f := checkFastSupport33 1) 0 16 6 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj
  · exact ((checkedBlocks (f := checkFastSupport33 2) 0 16 23 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj
  · exact ((checkedBlocks (f := checkFastSupport33 3) 0 16 63 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj
  · exact ((checkedBlocks (f := checkFastSupport33 4) 0 16 126 (by and_intros <;> decide +kernel)).ofLt (by decide)) j hj

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem solution_after_class_three_checks
    (hW : ∀ i < 16 * n33Coefficients.length, checkWordCode (wordAt33 i) n33Coefficients i = true)
    (hR : ∀ i < 16 * n33PairRows.length, checkPairRepRow checkRepCode n33PairRows i = true)
    (hD : ∀ n ≤ 3, ∀ j < rank33 (n + 2), checkSquare33 n j = true) :
    type_of% @OMA.S_mo_288986.main := by
  refine solution_of_numeric_checks ?_ hW ?_ hR ?_ support33_checked ?_ ?_ ?_ hD
  · exact checkedRange _ _ (by decide +kernel)
  · exact checkedRange _ _ (by decide +kernel)
  all_goals
    intro n hn
    interval_cases n <;> exact checkedRange _ _ (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem wordChecks33 : CheckedInterval (fun i => checkWordCode (wordAt33 i) n33Coefficients i) 0 416 :=
  checkedBlocks 0 16 26 (by and_intros <;> decide +kernel)

private def checkRepresentatives33 : ℕ → Bool :=
  checkPairRepRow checkRepCode n33PairRows

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem pairChecks33 : CheckedInterval (checkRepresentatives33) 0 416 :=
  checkedBlocks 0 16 26 (by and_intros <;> decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareChecks0 : CheckedInterval (checkSquare33 0) 0 96 :=
  checkedBlocks 0 16 6 (by and_intros <;> decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareChecks1 : CheckedInterval (checkSquare33 1) 0 368 :=
  checkedBlocks 0 16 23 (by and_intros <;> decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareChecks2_first : CheckedInterval (checkSquare33 2) 0 16 :=
  checkedBlocks 0 1 16 (by and_intros <;> decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareChecks2_rest : CheckedInterval (checkSquare33 2) 16 1008 :=
  checkedBlocks 16 16 62 (by and_intros <;> decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareChecks3_first : CheckedInterval (checkSquare33 3) 0 128 :=
  checkedBlocks 0 1 128 (by and_intros <;> decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareChecks3_rest : CheckedInterval (checkSquare33 3) 128 2016 :=
  checkedBlocks 128 16 118 (by and_intros <;> decide +kernel)

private theorem checkedSquare33 (n : ℕ) (hn : n ≤ 3) :
    ∀ j < rank33 (n + 2), checkSquare33 n j = true := by
  interval_cases n
  · exact squareChecks0.ofLt (by decide)
  · exact squareChecks1.ofLt (by decide)
  · exact (squareChecks2_first.join squareChecks2_rest).ofLt (by decide)
  · exact (squareChecks3_first.join squareChecks3_rest).ofLt (by decide)

end OMA.Mo288986

open OMA.Mo288986

set_option maxRecDepth 18000 in
theorem OMA.solution : type_of% @OMA.S_mo_288986.main :=
  solution_after_class_three_checks (wordChecks33.ofLt (by decide))
    (pairChecks33.ofLt (by decide)) checkedSquare33
