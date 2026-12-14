import OMAStatements.S_mo_487059
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Ext
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open OMA.S_mo_487059
namespace OMA.P_mo_487059
open Finset

def gm {n : ℕ} (m : Fin n → Fin n → Fin n) (i : Fin n → Fin n) (e : Fin n)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (b : ∀ x, m e x = x) (c : ∀ x, m (i x) x = e) : Group (Fin n) :=
  letI : Mul (Fin n) := ⟨m⟩
  letI : Inv (Fin n) := ⟨i⟩
  letI : One (Fin n) := ⟨e⟩
  Group.ofLeftAxioms a b c

def ma (x y : Fin 16) : Fin 16 :=
  Fin.ofNat _ (((x.val % 4 + y.val % 4) % 4) + 4 * ((x.val / 4 + y.val / 4) % 4))
def ia (x : Fin 16) : Fin 16 :=
  Fin.ofNat _ ((4 - x.val % 4) % 4 + 4 * ((4 - x.val / 4) % 4))
def mq (x y : Fin 16) : Fin 16 :=
  Fin.ofNat _ ((x.val % 4 + (if x.val / 4 % 2 = 0 then y.val % 4 else 4 - y.val % 4) +
    2 * (x.val / 4 % 2) * (y.val / 4 % 2)) % 4 +
    4 * ((x.val / 4 % 2 + y.val / 4 % 2) % 2) + 8 * ((x.val / 8 + y.val / 8) % 2))
def iq (x : Fin 16) : Fin 16 :=
  Fin.ofNat _ ((if x.val / 4 % 2 = 0 then 4 - x.val % 4 else x.val % 4 + 2) % 4 + 4 * (x.val / 4))
def ms (x y : Fin 16) : Fin 16 :=
  Fin.ofNat _ ((x.val % 4 + (if x.val / 4 % 2 = 0 then y.val % 4 else 4 - y.val % 4)) % 4 +
    4 * ((x.val / 4 + y.val / 4) % 4))
def is (x : Fin 16) : Fin 16 :=
  Fin.ofNat _ ((if x.val / 4 % 2 = 0 then 4 - x.val % 4 else x.val % 4) % 4 +
    4 * ((4 - x.val / 4) % 4))
def mt (h : Bool) (x y : Fin 27) : Fin 27 :=
  Fin.ofNat _ ((x.val % 3 + y.val % 3) % 3 +
    3 * ((x.val / 3 % 3 + y.val / 3 % 3) % 3) +
    9 * ((x.val / 9 + y.val / 9 + if h then x.val % 3 * (y.val / 3 % 3) else 0) % 3))
def it (h : Bool) (x : Fin 27) : Fin 27 :=
  Fin.ofNat _ ((3 - x.val % 3) % 3 + 3 * ((3 - x.val / 3 % 3) % 3) +
    9 * ((3 - x.val / 9 + if h then x.val % 3 * (x.val / 3 % 3) else 0) % 3))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def ga : Group (Fin 16) := gm ma ia 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def gq : Group (Fin 16) := gm mq iq 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def gs : Group (Fin 16) := gm ms is 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def gt (h : Bool) : Group (Fin 27) := gm (mt h) (it h) 0
  (by cases h <;> decide +kernel) (by cases h <;> decide +kernel) (by cases h <;> decide +kernel)

def ord {G : Type*} [Group G] [DecidableEq G] (n : ℕ) (x : G) : ℕ :=
  if x = 1 then 1 else if x*x = 1 then 2 else n
lemma ord_eq {G : Type*} [Group G] [DecidableEq G] (n : ℕ) (hn : n = 3 ∨ n = 4)
    (he : ∀ x : G, x ^ n = 1) (x : G) : orderOf x = ord n x := by
  have hd := orderOf_dvd_of_pow_eq_one (he x)
  have hl := Nat.le_of_dvd (show 0 < n by omega) hd
  have ho : orderOf x ≠ 0 := by intro h; rw [h, zero_dvd_iff] at hd; omega
  have h1 := @orderOf_eq_one_iff G _ x
  have h2 : orderOf x ∣ 2 ↔ x*x = 1 := by rw [orderOf_dvd_iff_pow_eq_one, pow_two]
  rcases hn with rfl | rfl <;> interval_cases hh : orderOf x <;> simp_all [ord] <;> omega

def hist {α : Type*} (s : Finset α) (f : α → ℕ) : Multiset ℕ := s.val.map f
lemma hist_count {α : Type*} (s : Finset α) (f : α → ℕ) (d : ℕ) :
    (hist s f).count d = (s.filter fun x => f x = d).card := by
  rw [hist, Multiset.count_map]
  simp [Finset.card, Finset.filter_val, eq_comm]

lemma freq_ord {G : Type*} [Group G] [Fintype G] [DecidableEq G] (n : ℕ)
    (hn : n = 3 ∨ n = 4) (he : ∀ x : G, x ^ n = 1) :
    orderFreq G = fun d => (hist (univ : Finset G) (ord n)).count d := by
  classical
  funext d
  rw [hist_count, orderFreq]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, ord_eq n hn he x]

def cs {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  univ.image fun y => y*x*y⁻¹
def classes {G : Type*} [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  univ.image cs
lemma cs_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    cs x = (by classical exact (univ.filter fun y => IsConj x y)) := by
  classical
  ext y
  simp [cs, isConj_iff]
lemma cfreq {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    conjClassSizeFreq G = fun d => (hist (classes (G := G)) Finset.card).count d := by
  classical
  funext d
  rw [hist_count, conjClassSizeFreq]
  congr 2
  ext C
  simp [classes, cs_eq]

def sq {G : Type*} [Group G] [Fintype G] [DecidableEq G] : Finset G :=
  univ.image fun x => x*x
lemma sq_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    squareCount G = (sq (G := G)).card := by
  classical
  unfold squareCount sq
  congr 1
  ext x
  simp

lemma abinv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    isAbelian G ↔ isAbelian H := by
  constructor
  · intro h a b
    simpa using congrArg e (h (e.symm a) (e.symm b))
  · intro h a b
    exact e.injective (by simpa using h (e a) (e b))

lemma invs {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H] (e : G ≃* H) :
    Fintype.card G = Fintype.card H ∧ (isAbelian G ↔ isAbelian H) ∧
      orderFreq G = orderFreq H ∧ conjClassSizeFreq G = conjClassSizeFreq H ∧
      squareCount G = squareCount H := by
  classical
  let E := e.toEquiv.toEmbedding
  have hc (g : G) : (cs g).map E = cs (e g) := by
    ext y
    simp only [cs, mem_map, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp [E]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨e.symm x, rfl⟩, by simp [E]⟩
  refine ⟨Fintype.card_congr e.toEquiv, abinv e, ?_, ?_, ?_⟩
  · funext d
    unfold orderFreq
    rw [← Finset.card_map (f := E)]
    congr 1
    ext y
    simp [E, ← e.orderOf_eq (e.symm y)]
  · rw [cfreq, cfreq]
    funext d
    rw [hist_count, hist_count]
    apply Finset.card_nbij (Finset.map E)
    · intro C hC
      change C ∈ (classes (G := G)).filter _ at hC
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hC
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hm
      change (cs g).map E ∈ (classes (G := H)).filter _
      rw [hc]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨e g, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [← hc]
      simpa using hd
    · exact fun _ _ _ _ h => Finset.map_injective E h
    · intro C hC
      change C ∈ (classes (G := H)).filter _ at hC
      obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hC
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hm
      have h := hc (e.symm g)
      simp only [e.apply_symm_apply] at h
      refine ⟨cs (e.symm g), ?_, h⟩
      change cs (e.symm g) ∈ (classes (G := G)).filter _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨e.symm g, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [← Finset.card_map (f := E), h]
      exact hd
  · rw [sq_eq, sq_eq, ← Finset.card_map (f := E)]
    congr 1
    ext y
    simp only [sq, mem_map, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp [E]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨e.symm x, rfl⟩, by simp [E]⟩

def grRel (a b : Σ n : ℕ, Group (Fin n)) : Prop :=
  Nonempty (@MulEquiv (Fin a.1) (Fin b.1) a.2.toMul b.2.toMul)
def grSetoid : Setoid (Σ n : ℕ, Group (Fin n)) where
  r := grRel
  iseqv := by
    constructor
    · intro a
      exact ⟨@MulEquiv.refl _ a.2.toMul⟩
    · intro a b ⟨e⟩
      exact ⟨@MulEquiv.symm _ _ a.2.toMul b.2.toMul e⟩
    · intro a b c ⟨e⟩ ⟨f⟩
      exact ⟨@MulEquiv.trans _ _ _ a.2.toMul b.2.toMul c.2.toMul e f⟩
lemma complete : ∃ f : ∀ (k : ℕ), Group (Fin k) → List ℕ,
    ∀ (k₁ k₂ : ℕ) (g₁ : Group (Fin k₁)) (g₂ : Group (Fin k₂)),
      f k₁ g₁ = f k₂ g₂ ↔ grRel ⟨k₁,g₁⟩ ⟨k₂,g₂⟩ := by
  classical
  letI (n : ℕ) : Countable (Group (Fin n)) :=
    Function.Injective.countable (f := fun (g : Group (Fin n)) => g.mul) (fun _ _ h => Group.ext h)
  letI := grSetoid
  obtain ⟨f, hf⟩ := exists_injective_nat (Quotient grSetoid)
  refine ⟨fun k g => [f (Quotient.mk grSetoid ⟨k,g⟩)], ?_⟩
  intro k l g h
  simp only [List.cons.injEq, and_true]
  exact hf.eq_iff.trans Quotient.eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma aq : @orderFreq (Fin 16) ga _ = @orderFreq (Fin 16) gq _ := by
  have ha := @freq_ord (Fin 16) ga _ _ 4 (Or.inr rfl) (by decide +kernel)
  have hq := @freq_ord (Fin 16) gq _ _ 4 (Or.inr rfl) (by decide +kernel)
  rw [ha, hq]
  have h : hist univ (@ord (Fin 16) ga _ 4) = hist univ (@ord (Fin 16) gq _ 4) := by decide +kernel
  rw [h]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma qs : @orderFreq (Fin 16) gq _ = @orderFreq (Fin 16) gs _ := by
  have hq := @freq_ord (Fin 16) gq _ _ 4 (Or.inr rfl) (by decide +kernel)
  have hs := @freq_ord (Fin 16) gs _ _ 4 (Or.inr rfl) (by decide +kernel)
  rw [hq, hs]
  have h : hist univ (@ord (Fin 16) gq _ 4) = hist univ (@ord (Fin 16) gs _ 4) := by decide +kernel
  rw [h]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma tt : @orderFreq (Fin 27) (gt false) _ = @orderFreq (Fin 27) (gt true) _ := by
  have ha := @freq_ord (Fin 27) (gt false) _ _ 3 (Or.inl rfl) (by decide +kernel)
  have hb := @freq_ord (Fin 27) (gt true) _ _ 3 (Or.inl rfl) (by decide +kernel)
  rw [ha, hb]
  have h : hist univ (@ord (Fin 27) (gt false) _ 3) = hist univ (@ord (Fin 27) (gt true) _ 3) := by decide +kernel
  rw [h]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cq : @conjClassSizeFreq (Fin 16) gq _ = @conjClassSizeFreq (Fin 16) gs _ := by
  rw [@cfreq (Fin 16) gq _ _, @cfreq (Fin 16) gs _ _]
  have h : hist (@classes (Fin 16) gq _ _) Finset.card =
      hist (@classes (Fin 16) gs _ _) Finset.card := by decide +kernel
  rw [h]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma sqn : @squareCount (Fin 16) gq _ ≠ @squareCount (Fin 16) gs _ := by
  rw [@sq_eq (Fin 16) gq _ _, @sq_eq (Fin 16) gs _ _]
  decide +kernel

end OMA.P_mo_487059
open OMA.P_mo_487059

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_487059.main := by
  have ha : @isAbelian (Fin 16) ga := by unfold isAbelian; decide +kernel
  have hq : ¬ @isAbelian (Fin 16) gq := by unfold isAbelian; decide +kernel
  have hs : ¬ @isAbelian (Fin 16) gs := by unfold isAbelian; decide +kernel
  have ht : @isAbelian (Fin 27) (gt false) := by unfold isAbelian; decide +kernel
  have hu : ¬ @isAbelian (Fin 27) (gt true) := by unfold isAbelian; decide +kernel
  refine ⟨fun ⟨e⟩ => invs e, ?_, ?_, ?_, complete⟩
  · refine ⟨Fin 16, Fin 16, ga, inferInstance, gq, inferInstance, by simp, by simp, aq, ha, hq, ⟨?_⟩⟩
    intro e
    exact hq ((@abinv (Fin 16) (Fin 16) ga gq e).mp ha)
  · refine ⟨Fin 27, Fin 27, gt false, inferInstance, gt true, inferInstance, by simp, by simp, tt, ht, hu, ⟨?_⟩⟩
    intro e
    exact hu ((@abinv (Fin 27) (Fin 27) (gt false) (gt true) e).mp ht)
  · refine ⟨Fin 16, Fin 16, gq, inferInstance, gs, inferInstance, by simp, by simp, hq, hs, qs, cq, sqn, ⟨?_⟩⟩
    intro e
    exact sqn ((@invs (Fin 16) (Fin 16) gq _ gs _ e).2.2.2.2)
