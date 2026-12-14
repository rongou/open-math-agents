import OMAStatements.S_mo_51222
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_51222

theorem deg_low51222 {r : ℕ} (deg : Fin r → ℕ) (hodd : ∀ i : Fin r, deg i % 2 = 1)
    (S : Finset (Fin r)) (h : hdeg deg S ≤ 2) : hdeg deg S = S.card ∧ ∀ i ∈ S, deg i = 1 := by
  have hall : ∀ i ∈ S, deg i = 1 := by
    intro i hi
    have h1 : deg i ≤ hdeg deg S := Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
    have h2 := hodd i
    omega
  refine ⟨?_, hall⟩
  unfold hdeg
  rw [Finset.sum_congr rfl hall]
  simp

theorem deg_pos51222 {r : ℕ} (deg : Fin r → ℕ) (hodd : ∀ i : Fin r, deg i % 2 = 1)
    (S : Finset (Fin r)) : S.card ≤ hdeg deg S := by
  unfold hdeg
  have : ∀ i ∈ S, 1 ≤ deg i := by
    intro i _
    have := hodd i
    omega
  calc S.card = ∑ _i ∈ S, 1 := by simp
    _ ≤ ∑ i ∈ S, deg i := Finset.sum_le_sum this

theorem part1_51222 {r : ℕ} (deg : Fin r → ℕ) (hodd : ∀ i : Fin r, deg i % 2 = 1) :
      (∀ S : Finset (Fin r), hdeg deg S = 0 ↔ S = ∅) ∧
      (∀ S : Finset (Fin r), hdeg deg S = 1 ↔ ∃ i : Fin r, S = {i} ∧ deg i = 1) ∧
      (∀ S : Finset (Fin r), hdeg deg S = 2 ↔
        ∃ i j : Fin r, i ≠ j ∧ S = {i, j} ∧ deg i = 1 ∧ deg j = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S
    constructor
    · intro h
      have := deg_pos51222 deg hodd S
      exact Finset.card_eq_zero.1 (show S.card = 0 by omega)
    · rintro rfl
      simp [hdeg]
  · intro S
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := deg_low51222 deg hodd S (by omega)
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
      exact ⟨i, rfl, h2 i (by simp)⟩
    · rintro ⟨i, rfl, hi⟩
      simp [hdeg, hi]
  · intro S
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := deg_low51222 deg hodd S (by omega)
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (show S.card = 2 by omega)
      exact ⟨i, j, hij, rfl, h2 i (by simp), h2 j (by simp)⟩
    · rintro ⟨i, j, hij, rfl, hi, hj⟩
      simp [hdeg, Finset.sum_pair hij, hi, hj]

theorem reg_init51222 {n : ℕ} {B : Type*} [CommRing B] (f : Fin (n + 1) → B)
    (hf : IsRegularSeq f) : IsRegularSeq (fun i : Fin n => f (Fin.castSucc i)) := by
  intro k a h
  exact hf (Fin.castSucc k) a h

theorem reg_h1_51222 : ∀ (n : ℕ) {B : Type*} [CommRing B] (f : Fin n → B),
    IsRegularSeq f → KoszulH1Zero f := by
  intro n
  induction n with
  | zero =>
    intro B _ f _ c _
    exact ⟨fun _ _ => 0, ⟨fun _ => rfl, fun _ _ => by simp⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro B _ f hf c hc
    unfold IsKoszulCycle at hc
    rw [Fin.sum_univ_castSucc] at hc
    obtain ⟨b, hb⟩ := hf (Fin.last n) (c (Fin.last n))
      ⟨fun i => -c (Fin.castSucc i), by
        show c (Fin.last n) * f (Fin.last n) = ∑ i : Fin n, -c (Fin.castSucc i) * f (Fin.castSucc i)
        simp only [neg_mul, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right hc⟩
    have hb' : c (Fin.last n) = ∑ i : Fin n, b i * f (Fin.castSucc i) := hb
    set f' : Fin n → B := fun i => f (Fin.castSucc i) with hf'
    set g := f (Fin.last n)
    have hcyc : IsKoszulCycle f' (fun i => c (Fin.castSucc i) + b i * g) := by
      unfold IsKoszulCycle
      simp only [add_mul, Finset.sum_add_distrib]
      have : ∑ i : Fin n, b i * g * f' i = c (Fin.last n) * g := by
        rw [hb', Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [this]
      exact hc
    obtain ⟨A', hA', hA'c⟩ := ih f' (reg_init51222 f hf) _ hcyc
    let A : Fin (n + 1) → Fin (n + 1) → B :=
      Fin.snoc (α := fun _ => Fin (n + 1) → B)
        (fun i => Fin.snoc (α := fun _ => B) (A' i) (-b i))
        (Fin.snoc (α := fun _ => B) b 0)
    have Acc : ∀ i j, A (Fin.castSucc i) (Fin.castSucc j) = A' i j := by
      intro i j; simp [A]
    have Acl : ∀ i, A (Fin.castSucc i) (Fin.last n) = -b i := by
      intro i; simp [A]
    have Alc : ∀ j, A (Fin.last n) (Fin.castSucc j) = b j := by
      intro j; simp [A]
    have All : A (Fin.last n) (Fin.last n) = 0 := by simp [A]
    refine ⟨A, ⟨?_, ?_⟩, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => exact All
      | cast i => rw [Acc]; exact hA'.1 i
    · intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rw [All, neg_zero]
        | cast j => rw [Alc, Acl, neg_neg]
      | cast i =>
        induction j using Fin.lastCases with
        | last => rw [Alc, Acl]
        | cast j => rw [Acc, Acc]; exact hA'.2 i j
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.sum_univ_castSucc, All, zero_mul, add_zero, hb']
        apply Finset.sum_congr rfl
        intro j _
        rw [Alc]
      | cast i =>
        rw [Fin.sum_univ_castSucc, Acl]
        have : c (Fin.castSucc i) + b i * g = ∑ j, A' i j * f' j := hA'c i
        simp only [Acc]
        have e : c (Fin.castSucc i) = (c (Fin.castSucc i) + b i * g) - b i * g := by ring
        rw [e, this]
        simp only [f']
        ring

theorem part4_51222 {n : ℕ} {B : Type*} [CommRing B] (f : Fin n → B) (g : B)
    (h : KoszulH1Zero (Fin.snoc (α := fun _ => B) f g)) :
      (∀ a : B, (∃ b : Fin n → B, a * g = ∑ i : Fin n, b i * f i) →
        ∃ b : Fin n → B, a = ∑ i : Fin n, b i * f i) ∧
      (∀ c : Fin n → B, IsKoszulCycle f c →
        ∃ c' : Fin n → B, IsKoszulCycle f c' ∧
          IsKoszulBdry f (fun i => c i - g * c' i)) := by
  constructor
  · rintro a ⟨b, hb⟩
    obtain ⟨A, hA, hc⟩ := h (Fin.snoc (α := fun _ => B) (fun i => -b i) a) (by
      unfold IsKoszulCycle
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_mul, Finset.sum_neg_distrib, hb]
      ring)
    refine ⟨fun j => A (Fin.last n) (Fin.castSucc j), ?_⟩
    have := hc (Fin.last n)
    rw [Fin.sum_univ_castSucc, hA.1] at this
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero] using this
  · intro c hcyc
    obtain ⟨A, hA, hc⟩ := h (Fin.snoc (α := fun _ => B) c 0) (by
      unfold IsKoszulCycle
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      exact hcyc)
    have hl := hc (Fin.last n)
    rw [Fin.sum_univ_castSucc, hA.1] at hl
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero] at hl
    refine ⟨fun i => A (Fin.castSucc i) (Fin.last n), ?_, ?_⟩
    · unfold IsKoszulCycle
      have : ∀ i, A (Fin.castSucc i) (Fin.last n) = -A (Fin.last n) (Fin.castSucc i) :=
        fun i => hA.2 _ _
      simp only [this, neg_mul, Finset.sum_neg_distrib]
      rw [← hl, neg_zero]
    · refine ⟨fun i j => A (Fin.castSucc i) (Fin.castSucc j),
        ⟨fun i => hA.1 _, fun i j => hA.2 _ _⟩, ?_⟩
      intro i
      have := hc (Fin.castSucc i)
      rw [Fin.sum_univ_castSucc] at this
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at this
      show c i - g * A (Fin.castSucc i) (Fin.last n) = _
      rw [this]
      ring

theorem prefix_snoc51222 {n : ℕ} {B : Type*} (f : Fin n → B) (m : ℕ) (hm : m < n) :
    prefixTuple f (Nat.succ_le_of_lt hm) =
      Fin.snoc (α := fun _ => B) (prefixTuple f (Nat.le_of_lt hm)) (f ⟨m, hm⟩) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; rfl
  | cast i => rw [Fin.snoc_castSucc]; rfl

theorem part5_51222 {n : ℕ} {B : Type*} [CommRing B] (f : Fin n → B)
    (hN : PrefixH1Nakayama f) (hH : KoszulH1Zero f) : IsRegularSeq f := by
  have key : ∀ d m (hm : m ≤ n), m + d = n → KoszulH1Zero (prefixTuple f hm) := by
    intro d
    induction d with
    | zero =>
      intro m hm hmd
      subst hmd
      exact hH
    | succ d ih =>
      intro m hm hmd
      have hlt : m < n := by omega
      have h1 := ih (m + 1) (Nat.succ_le_of_lt hlt) (by omega)
      rw [prefix_snoc51222 f m hlt] at h1
      exact hN m hlt (part4_51222 _ _ h1).2
  intro k a ha
  have h1 := key (n - (k.val + 1)) (k.val + 1) (Nat.succ_le_of_lt k.isLt) (by omega)
  rw [prefix_snoc51222 f k.val k.isLt] at h1
  exact (part4_51222 _ _ h1).1 a ha

theorem sol51222 : type_of% @OMA.S_mo_51222.main := by
  refine ⟨fun deg hodd => part1_51222 deg hodd, ?_, fun f hf => reg_h1_51222 _ f hf,
    fun f g h => part4_51222 f g h, ?_⟩
  · intro r deg S
    exact ⟨Finset.sum_add_sum_compl S deg, compl_compl S⟩
  · intro n B _ f hN
    exact ⟨part5_51222 f hN, reg_h1_51222 _ f⟩

end OMA.S_mo_51222

theorem OMA.solution : type_of% @OMA.S_mo_51222.main := OMA.S_mo_51222.sol51222
