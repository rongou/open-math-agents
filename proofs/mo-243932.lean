import OMAStatements.S_mo_243932
import Mathlib

namespace OMA.Mo243932

open Set

def modulus (n : ℕ) : ℤ := ((n + 4).factorial : ℤ)

lemma modulus_pos (n : ℕ) : 0 < modulus n := by
  unfold modulus
  exact_mod_cast Nat.factorial_pos (n + 4)

lemma index_le_modulus (n : ℕ) : (n : ℤ) ≤ modulus n := by
  unfold modulus
  exact_mod_cast (show n ≤ (n + 4).factorial from
    (Nat.le_add_right n 4).trans (Nat.self_le_factorial _))

lemma modulus_dvd {i n : ℕ} (h : i ≤ n) : modulus i ∣ modulus n := by
  unfold modulus
  exact_mod_cast Nat.factorial_dvd_factorial (Nat.add_le_add_right h 4)

lemma modulus_grows (n : ℕ) : 4 * modulus n ≤ modulus (n + 1) := by
  unfold modulus
  rw [show n + 1 + 4 = (n + 4) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  have h : (4 : ℤ) ≤ (((n + 4).succ : ℕ) : ℤ) := by omega
  exact mul_le_mul_of_nonneg_right h (modulus_pos n).le

/-- The representative in the interval centered at zero. -/
def residue (x : ℤ) (n : ℕ) : ℤ :=
  (x + modulus n / 2) % modulus n - modulus n / 2

lemma residue_eq_iff (x y : ℤ) (n : ℕ) :
    residue x n = residue y n ↔ modulus n ∣ y - x := by
  unfold residue
  rw [sub_left_inj]
  change Int.ModEq (modulus n) (x + modulus n / 2) (y + modulus n / 2) ↔ _
  rw [Int.modEq_iff_dvd, show y + modulus n / 2 - (x + modulus n / 2) = y - x by ring]

lemma residue_eq_self {x : ℤ} {n : ℕ}
    (hl : -(modulus n / 2) ≤ x) (hu : x < modulus n - modulus n / 2) :
    residue x n = x := by
  unfold residue
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

lemma residue_injective : Function.Injective residue := by
  intro x y h
  let n := 2 * (x.natAbs + y.natAbs) + 4
  have hn : (n : ℤ) = 2 * ((x.natAbs : ℤ) + (y.natAbs : ℤ)) + 4 := by
    dsimp only [n]
    push_cast
    ring
  have hmod := index_le_modulus n
  rw [hn] at hmod
  have hx : residue x n = x := residue_eq_self (by omega) (by omega)
  have hy : residue y n = y := residue_eq_self (by omega) (by omega)
  exact hx.symm.trans ((congrFun h n).trans hy)

structure OrderedInt where
  val : ℤ

lemma val_injective : Function.Injective OrderedInt.val := by
  intro x y h
  cases x
  cases y
  congr

instance : Countable OrderedInt := val_injective.countable

instance : Nonempty OrderedInt := ⟨⟨0⟩⟩

noncomputable instance : LinearOrder OrderedInt :=
  LinearOrder.lift' (fun x : OrderedInt => toLex (residue x.val))
    (fun _ _ h => val_injective (residue_injective (congrArg ofLex h)))

lemma lt_iff_residue (x y : OrderedInt) :
    x < y ↔ ∃ n : ℕ, (∀ i < n, residue x.val i = residue y.val i) ∧
      residue x.val n < residue y.val n := Iff.rfl

/-- Every integer has neighbors on both sides with any prescribed initial residues. -/
lemma neighbors (x : OrderedInt) (k : ℕ) :
    ∃ a b : OrderedInt, a < x ∧ x < b ∧
      (∀ i ≤ k, residue a.val i = residue x.val i) ∧
      (∀ i ≤ k, residue x.val i = residue b.val i) := by
  let n := 2 * x.val.natAbs + k + 4
  have hk : k ≤ n := by dsimp [n]; omega
  have hn : (n : ℤ) = 2 * (x.val.natAbs : ℤ) + k + 4 := by
    dsimp only [n]
    push_cast
    ring
  have hmod : 2 * (x.val.natAbs : ℤ) + 4 ≤ modulus n := by
    have h := index_le_modulus n
    rw [hn] at h
    omega
  have hg := modulus_grows n
  have ha : ∀ i ≤ n, residue (x.val - modulus n) i = residue x.val i := by
    intro i hi
    apply (residue_eq_iff _ _ _).2
    convert modulus_dvd hi using 1
    ring
  have hb : ∀ i ≤ n, residue x.val i = residue (x.val + modulus n) i := by
    intro i hi
    apply (residue_eq_iff _ _ _).2
    convert modulus_dvd hi using 1
    ring
  have hneg : residue (x.val - modulus n) (n + 1) = x.val - modulus n :=
    residue_eq_self (by omega) (by omega)
  have hzero : residue x.val (n + 1) = x.val :=
    residue_eq_self (by omega) (by omega)
  have hpos : residue (x.val + modulus n) (n + 1) = x.val + modulus n :=
    residue_eq_self (by omega) (by omega)
  have hp := modulus_pos n
  refine ⟨⟨x.val - modulus n⟩, ⟨x.val + modulus n⟩, ?_, ?_,
    fun i hi => ha i (hi.trans hk), fun i hi => hb i (hi.trans hk)⟩
  · exact (lt_iff_residue _ _).2 ⟨n + 1, fun i hi => ha i (by omega), by
      change residue (x.val - modulus n) (n + 1) < residue x.val (n + 1)
      rw [hneg, hzero]
      omega⟩
  · exact (lt_iff_residue _ _).2 ⟨n + 1, fun i hi => hb i (by omega), by
      change residue x.val (n + 1) < residue (x.val + modulus n) (n + 1)
      rw [hzero, hpos]
      omega⟩

instance : NoMinOrder OrderedInt :=
  ⟨fun x => by
    obtain ⟨a, _, ha, _, _, _⟩ := neighbors x 0
    exact ⟨a, ha⟩⟩

instance : NoMaxOrder OrderedInt :=
  ⟨fun x => by
    obtain ⟨_, b, _, hb, _, _⟩ := neighbors x 0
    exact ⟨b, hb⟩⟩

instance : DenselyOrdered OrderedInt :=
  ⟨fun x y h => by
    obtain ⟨k, heq, hlt⟩ := (lt_iff_residue x y).1 h
    obtain ⟨_, b, _, hb, _, hs⟩ := neighbors x k
    refine ⟨b, hb, (lt_iff_residue b y).2 ⟨k, ?_, ?_⟩⟩
    · exact fun i hi => (hs i hi.le).symm.trans (heq i hi)
    · rwa [← hs k le_rfl]⟩

noncomputable instance : TopologicalSpace OrderedInt := Preorder.topology OrderedInt

instance : OrderTopology OrderedInt := ⟨rfl⟩

def progression (a b : ℤ) : Set ℤ := {x | b ∣ x - a}

abbrev furstenberg : TopologicalSpace ℤ :=
  TopologicalSpace.generateFrom {S | ∃ a b : ℤ, 0 < b ∧ S = progression a b}

lemma progression_open (a b : ℤ) (hb : 0 < b) :
    @IsOpen ℤ furstenberg (progression a b) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨a, b, hb, rfl⟩

lemma lt_of_agree_left {x y z : OrderedInt} {k : ℕ}
    (heq : ∀ i < k, residue x.val i = residue y.val i)
    (hlt : residue x.val k < residue y.val k)
    (hz : residue x.val k = residue z.val k) : z < y := by
  refine (lt_iff_residue _ _).2 ⟨k, ?_, by rwa [← hz]⟩
  intro i hi
  have hd := (residue_eq_iff _ _ _).1 hz
  have h := (residue_eq_iff _ _ _).2 ((modulus_dvd hi.le).trans hd)
  exact h.symm.trans (heq i hi)

lemma lt_of_agree_right {x y z : OrderedInt} {k : ℕ}
    (heq : ∀ i < k, residue x.val i = residue y.val i)
    (hlt : residue x.val k < residue y.val k)
    (hz : residue y.val k = residue z.val k) : x < z := by
  refine (lt_iff_residue _ _).2 ⟨k, ?_, by rwa [← hz]⟩
  intro i hi
  have hd := (residue_eq_iff _ _ _).1 hz
  exact (heq i hi).trans ((residue_eq_iff _ _ _).2 ((modulus_dvd hi.le).trans hd))

lemma open_preimage_Ioi (a : OrderedInt) :
    @IsOpen ℤ furstenberg ((fun x : ℤ => OrderedInt.mk x) ⁻¹' Ioi a) := by
  let _ : TopologicalSpace ℤ := furstenberg
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨k, heq, hlt⟩ := (lt_iff_residue a ⟨x⟩).1 hx
  refine ⟨progression x (modulus k), ?_, progression_open _ _ (modulus_pos _), by
    change modulus k ∣ x - x
    simp⟩
  intro y hy
  exact lt_of_agree_right (z := ⟨y⟩) heq hlt ((residue_eq_iff _ _ _).2 hy)

lemma open_preimage_Iio (a : OrderedInt) :
    @IsOpen ℤ furstenberg ((fun x : ℤ => OrderedInt.mk x) ⁻¹' Iio a) := by
  let _ : TopologicalSpace ℤ := furstenberg
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨k, heq, hlt⟩ := (lt_iff_residue ⟨x⟩ a).1 hx
  refine ⟨progression x (modulus k), ?_, progression_open _ _ (modulus_pos _), by
    change modulus k ∣ x - x
    simp⟩
  intro y hy
  exact lt_of_agree_left (z := ⟨y⟩) heq hlt ((residue_eq_iff _ _ _).2 hy)

lemma mk_continuous :
    @Continuous ℤ OrderedInt furstenberg inferInstance OrderedInt.mk := by
  let _ : TopologicalSpace ℤ := furstenberg
  change @Continuous ℤ OrderedInt furstenberg (Preorder.topology OrderedInt) OrderedInt.mk
  rw [Preorder.topology, continuous_generateFrom_iff]
  rintro s ⟨a, rfl | rfl⟩
  · exact open_preimage_Ioi a
  · exact open_preimage_Iio a

/-- A common initial segment of the residue sequences defines an order-convex set. -/
lemma agree_of_between {a x b z : OrderedInt} {k : ℕ}
    (ha : ∀ i ≤ k, residue a.val i = residue x.val i)
    (hb : ∀ i ≤ k, residue x.val i = residue b.val i)
    (haz : a < z) (hzb : z < b) : residue x.val k = residue z.val k := by
  by_contra hne
  have hex : ∃ i, residue x.val i ≠ residue z.val i := ⟨k, hne⟩
  let i := Nat.find hex
  have hi : i ≤ k := Nat.find_min' hex hne
  have hdiff : residue x.val i ≠ residue z.val i := Nat.find_spec hex
  have heq : ∀ j < i, residue x.val j = residue z.val j := by
    intro j hj
    exact not_ne_iff.mp (Nat.find_min hex hj)
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · have hbz : b < z := (lt_iff_residue _ _).2 ⟨i,
      fun j hj => (hb j (hj.le.trans hi)).symm.trans (heq j hj), by
        rwa [← hb i hi]⟩
    exact (lt_asymm hbz hzb)
  · have hza : z < a := (lt_iff_residue _ _).2 ⟨i,
      fun j hj => ((ha j (hj.le.trans hi)).trans (heq j hj)).symm, by
        rwa [ha i hi]⟩
    exact (lt_asymm hza haz)

lemma val_continuous :
    @Continuous OrderedInt ℤ inferInstance furstenberg OrderedInt.val := by
  rw [furstenberg, continuous_generateFrom_iff]
  rintro s ⟨a, b, hb, rfl⟩
  let k := b.toNat
  have hk : (k : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hdvd : b ∣ modulus k := by
    rw [← hk]
    unfold modulus
    exact_mod_cast Nat.dvd_factorial (show 0 < k by omega) (Nat.le_add_right k 4)
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨l, r, hl, hr, heql, heqr⟩ := neighbors x k
  refine ⟨Ioo l r, ?_, isOpen_Ioo, hl, hr⟩
  intro z hz
  have h := (residue_eq_iff _ _ _).1 (agree_of_between heql heqr hz.1 hz.2)
  change b ∣ z.val - a
  change b ∣ x.val - a at hx
  convert Int.dvd_add (hdvd.trans h) hx using 1
  ring

noncomputable def intHomeomorph : @Homeomorph ℤ OrderedInt furstenberg inferInstance := by
  letI : TopologicalSpace ℤ := furstenberg
  exact
    { toFun := OrderedInt.mk
      invFun := OrderedInt.val
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x; rfl
      continuous_toFun := mk_continuous
      continuous_invFun := val_continuous }

end OMA.Mo243932

theorem OMA.solution : type_of% @OMA.S_mo_243932.main := by
  let _ : TopologicalSpace ℤ := OMA.Mo243932.furstenberg
  obtain ⟨e⟩ := Order.iso_of_countable_dense OMA.Mo243932.OrderedInt ℚ
  exact ⟨OMA.Mo243932.intHomeomorph.trans e.toHomeomorph⟩
