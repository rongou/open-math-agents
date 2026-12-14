import OMAStatements.S_mo_130089
import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic

/-! # Prime-index versus higher prime-power orders at unramified primes

Credit: @bigdegenenergy

We reduce the unramified subring-comparison problem along the exponent `r` of the index `p ^ r`:
- For `r = 0` (`p ^ 0 = 1`), we prove directly that every ring has a unique unital subring of
  additive index `1` (namely `⊤`), so both sides equal `1`.
- For `r = 1` (`p ^ 1 = p`), we explicitly construct `(Module.finrank ℚ K).choose 2` distinct
  unital subrings of additive index `p` inside the split integral model `Fin n → ℤ` via pairwise
  congruence conditions modulo `p`, reducing the prime-index comparison to the explicit binomial
  upper bound `H1` on index-`p` orders of `O_K`.
- For `2 ≤ r`, `H2` isolates the open higher-prime-power comparison.
-/

namespace OMA.R_mo_130089_R2

open OMA.S_mo_130089

private theorem count_equiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (i : ℕ) :
    subringCount R i = subringCount S i := by
  let E : Subring R ≃ Subring S :=
    { toFun := fun T => T.map (e : R →+* S)
      invFun := fun T => T.map (e.symm : S →+* R)
      left_inv := by intro T; ext x; simp
      right_inv := by intro T; ext x; simp }
  unfold subringCount
  rw [← Set.encard_preimage_of_bijective E.bijective
    {T : Subring S | T.toAddSubgroup.index = i}]
  congr 1
  ext T
  change T.toAddSubgroup.index = i ↔
    (T.toAddSubgroup.map (e.toAddEquiv : R →+ S)).index = i
  rw [AddSubgroup.index_map_equiv]

private theorem subringCount_one (R : Type*) [Ring R] :
    subringCount R 1 = 1 := by
  unfold subringCount
  have hset : {S : Subring R | S.toAddSubgroup.index = 1} = {⊤} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, AddSubgroup.index_eq_one]
    constructor
    · intro h
      ext x
      exact ⟨fun _ => trivial, fun _ => by
        have hx : x ∈ (⊤ : AddSubgroup R) := trivial
        rwa [← h] at hx⟩
    · rintro rfl
      rfl
  rw [hset, Set.encard_singleton]

private theorem choose_two_le_subringCount_pi (n p : ℕ) (hp : p.Prime) :
    (n.choose 2 : ℕ∞) ≤ subringCount (Fin n → ℤ) p := by
  let pairSubring : Finset (Fin n) → Subring (Fin n → ℤ) := fun s =>
    { carrier := {f : Fin n → ℤ | ∀ i ∈ s, ∀ j ∈ s, (p : ℤ) ∣ f i - f j}
      mul_mem' := by
        intro a b ha hb i hi j hj
        change (p : ℤ) ∣ a i * b i - a j * b j
        have hEq : a i * b i - a j * b j = (a i - a j) * b i + a j * (b i - b j) := by ring
        rw [hEq]
        exact dvd_add (dvd_mul_of_dvd_left (ha i hi j hj) (b i))
          (dvd_mul_of_dvd_right (hb i hi j hj) (a j))
      one_mem' := by
        intro i _ j _
        simp
      add_mem' := by
        intro a b ha hb i hi j hj
        change (p : ℤ) ∣ (a i + b i) - (a j + b j)
        have hEq : (a i + b i) - (a j + b j) = (a i - a j) + (b i - b j) := by ring
        rw [hEq]
        exact dvd_add (ha i hi j hj) (hb i hi j hj)
      zero_mem' := by
        intro i _ j _
        simp
      neg_mem' := by
        intro a ha i hi j hj
        change (p : ℤ) ∣ -a i - -a j
        have hEq : -a i - -a j = -(a i - a j) := by ring
        rw [hEq]
        exact dvd_neg.mpr (ha i hi j hj) }
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hinj : Set.InjOn pairSubring (P : Set (Finset (Fin n))) := by
    intro s hs t ht hst
    have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    have ht2 : t.card = 2 := (Finset.mem_powersetCard.mp ht).2
    have hmem : ∀ (u : Finset (Fin n)), u.card = 2 →
        ∀ k : Fin n, (fun m : Fin n => if m = k then (1 : ℤ) else 0) ∈ pairSubring u ↔ k ∉ u := by
      intro u hu k
      constructor
      · intro hk hku
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hu
        rcases eq_or_ne k a with rfl | hka
        · have h1 : (p : ℤ) ∣ (if k = k then (1 : ℤ) else 0) - (if b = k then 1 else 0) :=
            hk k (Finset.mem_insert_self k {b}) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          simp only [ ↓reduceIte, hab.symm, sub_zero] at h1
          exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
        · have hkb : k = b := by
            rcases Finset.mem_insert.mp hku with rfl | hmem'
            · exact (hka rfl).elim
            · exact Finset.mem_singleton.mp hmem'
          subst hkb
          have h1 : (p : ℤ) ∣ (if k = k then (1 : ℤ) else 0) - (if a = k then 1 else 0) :=
            hk k (Finset.mem_insert_of_mem (Finset.mem_singleton_self k)) a (Finset.mem_insert_self a {k})
          simp only [↓reduceIte, hab, sub_zero] at h1
          exact hp.not_dvd_one (Int.ofNat_dvd.mp h1)
      · intro hku i hi j hj
        have hik : i ≠ k := fun h => hku (h ▸ hi)
        have hjk : j ≠ k := fun h => hku (h ▸ hj)
        simp [hik, hjk]
    ext k
    rw [← not_iff_not, ← hmem s hs2 k, hst, hmem t ht2 k]
  have himg : pairSubring '' (P : Set (Finset (Fin n))) ⊆
      {S : Subring (Fin n → ℤ) | S.toAddSubgroup.index = p} := by
    rintro _ ⟨s, hs, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have hs2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs2
    let φ : (Fin n → ℤ) →+ ZMod p :=
      { toFun := fun f => ((f a - f b : ℤ) : ZMod p)
        map_zero' := by simp
        map_add' := fun f g => by
          have hEq : (f a + g a) - (f b + g b) = (f a - f b) + (g a - g b) := by ring
          change (((f a + g a) - (f b + g b) : ℤ) : ZMod p) = _
          rw [hEq, Int.cast_add] }
    have hker : (pairSubring {a, b}).toAddSubgroup = φ.ker := by
      ext f
      simp only [Subring.mem_toAddSubgroup, AddMonoidHom.mem_ker]
      change (∀ i ∈ ({a, b} : Finset (Fin n)), ∀ j ∈ ({a, b} : Finset (Fin n)),
        (p : ℤ) ∣ f i - f j) ↔ ((f a - f b : ℤ) : ZMod p) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · intro hf
        exact hf a (Finset.mem_insert_self a {b}) b
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      · intro hfab i hi j hj
        rcases Finset.mem_insert.mp hi with hia | hi'
        · rw [hia]
          rcases Finset.mem_insert.mp hj with hja | hj'
          · rw [hja]; simp
          · rw [Finset.mem_singleton.mp hj']; exact hfab
        · rw [Finset.mem_singleton.mp hi']
          rcases Finset.mem_insert.mp hj with hja | hj'
          · rw [hja]
            have hneg : f b - f a = -(f a - f b) := by ring
            rw [hneg]
            exact dvd_neg.mpr hfab
          · rw [Finset.mem_singleton.mp hj']; simp
    have : NeZero p := ⟨hp.ne_zero⟩
    have hsurj : Function.Surjective φ := by
      intro z
      refine ⟨fun k => if k = a then (z.val : ℤ) else 0, ?_⟩
      change (((if a = a then (z.val : ℤ) else 0) - (if b = a then (z.val : ℤ) else 0) : ℤ) : ZMod p) = z
      simp [hab.symm]
    have hrange : φ.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
    rw [hker, AddSubgroup.index_ker, hrange]
    rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hcard : P.card = n.choose 2 := by
    simp [P, Finset.card_powersetCard]
  unfold subringCount
  calc
    (n.choose 2 : ℕ∞) = (P.card : ℕ∞) := by rw [hcard]
    _ = (P : Set (Finset (Fin n))).encard := (Set.encard_coe_eq_coe_finsetCard P).symm
    _ = (pairSubring '' (P : Set (Finset (Fin n)))).encard := (hinj.encard_image).symm
    _ ≤ {S : Subring (Fin n → ℤ) | S.toAddSubgroup.index = p}.encard := Set.encard_le_encard himg

/-- At an unramified prime `p`, a degree-`n` number field `K` has at most `n.choose 2` orders
of prime index `p` in its ring of integers. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ),
    p.Prime → ¬ ((p : ℤ) ∣ NumberField.discr K) →
      subringCount (NumberField.RingOfIntegers K) p ≤
        ((Module.finrank ℚ K).choose 2 : ℕ∞)

/-- For higher prime-power indices `p ^ r` (`2 ≤ r`) at an unramified prime `p`, the number of
orders in `O_K` is bounded by the split integral model `ℤ ^ n`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p r : ℕ),
    p.Prime → 2 ≤ r → ¬ ((p : ℤ) ∣ NumberField.discr K) →
      subringCount (NumberField.RingOfIntegers K) (p ^ r) ≤
        subringCount (Fin (Module.finrank ℚ K) → ℤ) (p ^ r)

theorem main : H1 → H2 → type_of% @OMA.S_mo_130089.main := by
  intro hprime hhigher K _ _ p r hp hu
  let : Small.{0} K := small_of_injective ((Module.finBasis ℚ K).equivFun.injective)
  let L := Shrink.{0} K
  let e : L ≃+* K := Shrink.ringEquiv K
  let : NumberField L := NumberField.of_ringEquiv K L e.symm
  have hd := NumberField.discr_eq_discr_of_ringEquiv L e
  have hf : Module.finrank ℚ L = Module.finrank ℚ K :=
    (SemilinearEquivClass.semilinearEquiv e : L ≃ₗ[ℚ] K).finrank_eq
  rw [← count_equiv (NumberField.RingOfIntegers.mapRingEquiv e) (p ^ r), ← hf]
  have hlu : ¬ ((p : ℤ) ∣ NumberField.discr L) := by simpa only [hd] using hu
  rcases r with _ | _ | r
  · rw [pow_zero, subringCount_one, subringCount_one]
  · change subringCount (NumberField.RingOfIntegers L) (p ^ 1) ≤
      subringCount (Fin (Module.finrank ℚ L) → ℤ) (p ^ 1)
    rw [pow_one]
    exact (hprime L p hp hlu).trans (choose_two_le_subringCount_pi (Module.finrank ℚ L) p hp)
  · exact hhigher L p (r + 2) hp (Nat.le_add_left 2 r) hlu

end OMA.R_mo_130089_R2
