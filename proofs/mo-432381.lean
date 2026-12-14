import OMAStatements.S_mo_432381
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

open OMA.S_mo_432381

namespace OMA.P_mo_432381

/-! ### Helper arithmetic and unit lemmas -/

private lemma nat_div_add_mod_assoc {m : ℕ} (hm : 0 < m) (a b c : ℕ) :
    (a + b) / m + ((a + b) % m + c) / m = (a + b + c) / m := by
  have h1 := Nat.div_add_mod (a + b) m
  have h2 := Nat.div_add_mod ((a + b) % m + c) m
  have h3 := Nat.div_add_mod (a + b + c) m
  have hmod : ((a + b) % m + c) % m = (a + b + c) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hmul : m * ((a + b) / m + ((a + b) % m + c) / m) = m * ((a + b + c) / m) := by
    rw [Nat.mul_add]; omega
  exact Nat.eq_of_mul_eq_mul_left hm hmul

private lemma nat_div_add_mod_assoc_right {m : ℕ} (hm : 0 < m) (a b c : ℕ) :
    (b + c) / m + (a + (b + c) % m) / m = (a + b + c) / m := by
  have h1 := Nat.div_add_mod (b + c) m
  have h2 := Nat.div_add_mod (a + (b + c) % m) m
  have h3 := Nat.div_add_mod (a + b + c) m
  have hmod : (a + (b + c) % m) % m = (a + b + c) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hmul : m * ((b + c) / m + (a + (b + c) % m) / m) = m * ((a + b + c) / m) := by
    rw [Nat.mul_add]; omega
  exact Nat.eq_of_mul_eq_mul_left hm hmul

private lemma nat_mod_add_mod_assoc (m a b c : ℕ) :
    ((a + b) % m + c) % m = (a + (b + c) % m) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  symm
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma unit_pow_mul_inv_pow {R : Type*} [CommRing R] (ε : Rˣ) (n : ℕ) :
    (ε : R) ^ n * (↑ε⁻¹ : R) ^ n = 1 := by
  rw [← mul_pow, Units.mul_inv, one_pow]

private lemma unit_inv_pow_mul_pow {R : Type*} [CommRing R] (ε : Rˣ) (n : ℕ) :
    (↑ε⁻¹ : R) ^ n * (ε : R) ^ n = 1 := by
  rw [mul_comm, unit_pow_mul_inv_pow]

private lemma schoofMul_assoc_aux {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a b c : SchoofAlg R m) (i r : Fin m) :
    schoofMul ε (schoofMul ε a b) c i r =
      ∑ j : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if (j.val + l.val + s.val) % m = r.val then
          (ε : R) ^ (i.val * ((j.val + l.val + s.val) / m)) * (a i j * b i l * c i s)
        else 0 := by
  unfold schoofMul
  trans ∑ s : Fin m, ∑ u : Fin m,
      if (u.val + s.val) % m = r.val then
        (ε : R) ^ (i.val * ((u.val + s.val) / m)) *
          ((∑ j : Fin m, ∑ l : Fin m,
            if (j.val + l.val) % m = u.val then
              (ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l)
            else 0) * c i s)
      else 0
  · exact Finset.sum_comm
  trans ∑ j : Fin m, ∑ l : Fin m, ∑ s : Fin m, ∑ u : Fin m,
      if (u.val + s.val) % m = r.val then
        if (j.val + l.val) % m = u.val then
          (ε : R) ^ (i.val * ((u.val + s.val) / m)) *
            ((ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l) * c i s)
        else 0
      else 0
  · simp only [Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero, ite_mul, zero_mul]
    have hstep : ∀ s : Fin m,
        (∑ u : Fin m, ∑ j : Fin m, ∑ l : Fin m,
          if (u.val + s.val) % m = r.val then
            if (j.val + l.val) % m = u.val then
              (ε : R) ^ (i.val * ((u.val + s.val) / m)) *
                ((ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l) * c i s)
            else 0
          else 0) =
        ∑ j : Fin m, ∑ l : Fin m, ∑ u : Fin m,
          if (u.val + s.val) % m = r.val then
            if (j.val + l.val) % m = u.val then
              (ε : R) ^ (i.val * ((u.val + s.val) / m)) *
                ((ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l) * c i s)
            else 0
          else 0 := by
      intro s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hre : (∑ s : Fin m, ∑ u : Fin m,
        if (u.val + s.val) % m = r.val then
          ∑ j : Fin m, ∑ l : Fin m,
            if (j.val + l.val) % m = u.val then
              (ε : R) ^ (i.val * ((u.val + s.val) / m)) *
                ((ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l) * c i s)
            else 0
        else 0) =
        ∑ s : Fin m, ∑ u : Fin m, ∑ j : Fin m, ∑ l : Fin m,
          if (u.val + s.val) % m = r.val then
            if (j.val + l.val) % m = u.val then
              (ε : R) ^ (i.val * ((u.val + s.val) / m)) *
                ((ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l) * c i s)
            else 0
          else 0 := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [hre]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun s _ => ?_
    let u₀ : Fin m := ⟨(j.val + l.val) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single u₀]
    · simp only [u₀, ↓reduceIte]
      have hmod : ((j.val + l.val) % m + s.val) % m = (j.val + l.val + s.val) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod]
      split_ifs with h
      · have hexp : i.val * (((j.val + l.val) % m + s.val) / m) + i.val * ((j.val + l.val) / m) =
            i.val * ((j.val + l.val + s.val) / m) := by
          rw [← Nat.mul_add, Nat.add_comm, nat_div_add_mod_assoc hm]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, hexp, mul_assoc]
      · rfl
    · intro u _ hu
      have hne : (j.val + l.val) % m ≠ u.val := by
        intro h
        exact hu (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ u₀) h

private lemma schoofMul_assoc_rhs {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a b c : SchoofAlg R m) (i r : Fin m) :
    schoofMul ε a (schoofMul ε b c) i r =
      ∑ j : Fin m, ∑ l : Fin m, ∑ s : Fin m,
        if (j.val + l.val + s.val) % m = r.val then
          (ε : R) ^ (i.val * ((j.val + l.val + s.val) / m)) * (a i j * b i l * c i s)
        else 0 := by
  unfold schoofMul
  trans ∑ j : Fin m, ∑ l : Fin m, ∑ s : Fin m, ∑ u : Fin m,
      if (j.val + u.val) % m = r.val then
        if (l.val + s.val) % m = u.val then
          (ε : R) ^ (i.val * ((j.val + u.val) / m)) *
            (a i j * ((ε : R) ^ (i.val * ((l.val + s.val) / m)) * (b i l * c i s)))
        else 0
      else 0
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hre : (∑ u : Fin m,
        if (j.val + u.val) % m = r.val then
          (ε : R) ^ (i.val * ((j.val + u.val) / m)) *
            (a i j * ∑ l : Fin m, ∑ s : Fin m,
              if (l.val + s.val) % m = u.val then
                (ε : R) ^ (i.val * ((l.val + s.val) / m)) * (b i l * c i s)
              else 0)
        else 0) =
        ∑ u : Fin m, ∑ l : Fin m, ∑ s : Fin m,
          if (j.val + u.val) % m = r.val then
            if (l.val + s.val) % m = u.val then
              (ε : R) ^ (i.val * ((j.val + u.val) / m)) *
                (a i j * ((ε : R) ^ (i.val * ((l.val + s.val) / m)) * (b i l * c i s)))
            else 0
          else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      · simp
    rw [hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun s _ => ?_
    let u₀ : Fin m := ⟨(l.val + s.val) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single u₀]
    · simp only [u₀, ↓reduceIte]
      have hmod : (j.val + (l.val + s.val) % m) % m = (j.val + l.val + s.val) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hmod]
      split_ifs with h
      · have hexp : i.val * ((j.val + (l.val + s.val) % m) / m) +
            i.val * ((l.val + s.val) / m) = i.val * ((j.val + l.val + s.val) / m) := by
          rw [← Nat.mul_add, Nat.add_comm, nat_div_add_mod_assoc_right hm]
        calc
          (ε : R) ^ (i.val * ((j.val + (l.val + s.val) % m) / m)) *
              (a i j * ((ε : R) ^ (i.val * ((l.val + s.val) / m)) * (b i l * c i s)))
            = ((ε : R) ^ (i.val * ((j.val + (l.val + s.val) % m) / m)) *
                (ε : R) ^ (i.val * ((l.val + s.val) / m))) * (a i j * b i l * c i s) := by
                simp only [mul_assoc, mul_left_comm]
          _ = (ε : R) ^ (i.val * ((j.val + l.val + s.val) / m)) * (a i j * b i l * c i s) := by
                rw [← pow_add, hexp]
      · rfl
    · intro u _ hu
      have hne : (l.val + s.val) % m ≠ u.val := by
        intro h
        exact hu (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ u₀) h

/-! ### Part 1: Commutative R-Hopf algebra axioms for A_{m,ε} -/

private lemma schoofMul_assoc {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a b c : SchoofAlg R m) :
    schoofMul ε (schoofMul ε a b) c = schoofMul ε a (schoofMul ε b c) := by
  funext i r
  rw [schoofMul_assoc_aux hm, schoofMul_assoc_rhs hm]

private lemma schoofMul_comm {R : Type*} [CommRing R] {m : ℕ} (ε : Rˣ)
    (a b : SchoofAlg R m) :
    schoofMul ε a b = schoofMul ε b a := by
  funext i r
  unfold schoofMul
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Nat.add_comm j.val l.val, mul_comm (a i l) (b i j)]

private lemma schoofMul_one_left {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a : SchoofAlg R m) :
    schoofMul ε schoofOne a = a := by
  funext i r
  unfold schoofMul schoofOne
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp only [Nat.zero_add]
    rw [Finset.sum_eq_single r]
    · simp [Nat.mod_eq_of_lt r.isLt, Nat.div_eq_of_lt r.isLt]
    · intro l _ hl
      have hne : l.val % m ≠ r.val := by
        rw [Nat.mod_eq_of_lt l.isLt]
        exact fun h => hl (Fin.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ r) h
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma comul_coassoc {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a : SchoofAlg R m) :
    comulLeft hm ε (schoofComul hm ε a) = comulRight hm ε (schoofComul hm ε a) := by
  funext i₁ j₁ i₂ j₂ i₃ j₃
  unfold comulLeft comulRight schoofComul
  by_cases h12 : j₁ = j₂
  · subst h12
    by_cases h23 : j₁ = j₃
    · subst h23
      simp only [↓reduceIte, ← mul_assoc, ← pow_add, ← Nat.mul_add]
      have hdiv : (i₁.val + i₂.val) / m + ((i₁.val + i₂.val) % m + i₃.val) / m =
          (i₂.val + i₃.val) / m + (i₁.val + (i₂.val + i₃.val) % m) / m := by
        rw [nat_div_add_mod_assoc hm, nat_div_add_mod_assoc_right hm]
      have hfin : (⟨((i₁.val + i₂.val) % m + i₃.val) % m, Nat.mod_lt _ hm⟩ : Fin m) =
          ⟨(i₁.val + (i₂.val + i₃.val) % m) % m, Nat.mod_lt _ hm⟩ :=
        Fin.ext (nat_mod_add_mod_assoc m i₁.val i₂.val i₃.val)
      rw [hdiv, hfin]
    · simp [h23]
  · by_cases h23 : j₂ = j₃
    · subst h23
      simp [h12]
    · simp [h12, h23]

private lemma counit_left {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a : SchoofAlg R m) :
    counitLeft (schoofComul hm ε a) = a := by
  funext k l
  unfold counitLeft schoofComul
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · rw [Finset.sum_eq_single l]
    · simp [Nat.div_eq_of_lt k.isLt, Nat.mod_eq_of_lt k.isLt]
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ l) h
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi0]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma counit_right {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a : SchoofAlg R m) :
    counitRight (schoofComul hm ε a) = a := by
  funext i j
  unfold counitRight schoofComul
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · rw [Finset.sum_eq_single j]
    · simp [Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
    · intro l _ hl
      simp [Ne.symm hl]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
    simp [hk0]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma comul_mul_coeff {R : Type*} [CommRing R] {m : ℕ} (ε : Rˣ)
    (i k j₁ j₂ : ℕ) :
    (ε : R) ^ (i * ((j₁ + j₂) / m) + k * ((j₁ + j₂) / m)) *
      ((↑ε⁻¹ : R) ^ (j₁ * ((i + k) / m)) * (↑ε⁻¹ : R) ^ (j₂ * ((i + k) / m))) =
    (↑ε⁻¹ : R) ^ (((j₁ + j₂) % m) * ((i + k) / m)) *
      (ε : R) ^ (((i + k) % m) * ((j₁ + j₂) / m)) := by
  set d := (j₁ + j₂) / m
  set r := (j₁ + j₂) % m
  set q := (i + k) / m
  set p := (i + k) % m
  have hik : i + k = m * q + p := (Nat.div_add_mod (i + k) m).symm
  have hjl : j₁ + j₂ = m * d + r := (Nat.div_add_mod (j₁ + j₂) m).symm
  have e1 : i * d + k * d = m * q * d + p * d := by
    rw [← Nat.add_mul, hik, Nat.add_mul]
  have e2 : j₁ * q + j₂ * q = m * q * d + r * q := by
    rw [← Nat.add_mul, hjl, Nat.add_mul, Nat.mul_right_comm]
  rw [← pow_add (↑ε⁻¹ : R), e1, e2, pow_add (ε : R), pow_add (↑ε⁻¹ : R)]
  calc
    (ε : R) ^ (m * q * d) * (ε : R) ^ (p * d) *
        ((↑ε⁻¹ : R) ^ (m * q * d) * (↑ε⁻¹ : R) ^ (r * q))
      = ((ε : R) ^ (m * q * d) * (↑ε⁻¹ : R) ^ (m * q * d)) *
          ((↑ε⁻¹ : R) ^ (r * q) * (ε : R) ^ (p * d)) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = 1 * ((↑ε⁻¹ : R) ^ (r * q) * (ε : R) ^ (p * d)) := by
          rw [unit_pow_mul_inv_pow]
    _ = (↑ε⁻¹ : R) ^ (r * q) * (ε : R) ^ (p * d) := one_mul _

private lemma comul_mul {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a b : SchoofAlg R m) :
    schoofComul hm ε (schoofMul ε a b) =
      schoofTensorMul ε (schoofComul hm ε a) (schoofComul hm ε b) := by
  funext i r k s
  unfold schoofComul schoofMul schoofTensorMul
  have hrhs :
      (∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ l₁ : Fin m, ∑ l₂ : Fin m,
        if (j₁.val + j₂.val) % m = r.val ∧ (l₁.val + l₂.val) % m = s.val then
          (ε : R) ^ (i.val * ((j₁.val + j₂.val) / m) + k.val * ((l₁.val + l₂.val) / m)) *
            ((if j₁ = l₁ then
                (↑ε⁻¹ : R) ^ (j₁.val * ((i.val + k.val) / m)) *
                  a ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₁
              else 0) *
             (if j₂ = l₂ then
                (↑ε⁻¹ : R) ^ (j₂.val * ((i.val + k.val) / m)) *
                  b ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₂
              else 0))
        else 0) =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        if (j₁.val + j₂.val) % m = r.val ∧ (j₁.val + j₂.val) % m = s.val then
          (ε : R) ^ (i.val * ((j₁.val + j₂.val) / m) + k.val * ((j₁.val + j₂.val) / m)) *
            (((↑ε⁻¹ : R) ^ (j₁.val * ((i.val + k.val) / m)) *
                a ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₁) *
             ((↑ε⁻¹ : R) ^ (j₂.val * ((i.val + k.val) / m)) *
                b ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₂))
        else 0 := by
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single j₂]
      · simp
      · intro l₂ _ hl₂
        simp [Ne.symm hl₂]
      · intro h
        exact absurd (Finset.mem_univ j₂) h
    · intro l₁ _ hl₁
      simp [Ne.symm hl₁]
    · intro h
      exact absurd (Finset.mem_univ j₁) h
  rw [hrhs]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, and_self, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    split_ifs with h
    · have hcoeff := comul_mul_coeff (m := m) ε i.val k.val j₁.val j₂.val
      rw [h] at hcoeff
      calc
        (↑ε⁻¹ : R) ^ (r.val * ((i.val + k.val) / m)) *
            ((ε : R) ^ (((i.val + k.val) % m) * ((j₁.val + j₂.val) / m)) *
              (a ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₁ *
               b ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₂))
          = ((↑ε⁻¹ : R) ^ (r.val * ((i.val + k.val) / m)) *
              (ε : R) ^ (((i.val + k.val) % m) * ((j₁.val + j₂.val) / m))) *
              (a ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₁ *
               b ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₂) := by
              rw [mul_assoc]
        _ = (ε : R) ^ (i.val * ((j₁.val + j₂.val) / m) + k.val * ((j₁.val + j₂.val) / m)) *
              ((↑ε⁻¹ : R) ^ (j₁.val * ((i.val + k.val) / m)) *
               (↑ε⁻¹ : R) ^ (j₂.val * ((i.val + k.val) / m))) *
              (a ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₁ *
               b ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩ j₂) := by
              rw [← hcoeff]
        _ = _ := by
              simp only [mul_assoc, mul_left_comm]
    · simp
  · simp only [hrs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
    split_ifs with h
    · exact absurd (Fin.ext (h.1.symm.trans h.2)) hrs
    · rfl

private lemma comul_one {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ) :
    schoofComul (R := R) hm ε schoofOne =
      fun _ j _ l => if j.val = 0 ∧ l.val = 0 then 1 else 0 := by
  funext i j k l
  unfold schoofComul schoofOne
  by_cases hjl : j = l
  · subst hjl
    by_cases hj : j.val = 0
    · simp [hj]
    · simp [hj]
  · have hnot : ¬ (j.val = 0 ∧ l.val = 0) := by
      rintro ⟨hj, hl⟩
      exact hjl (Fin.ext (hj.trans hl.symm))
    simp [hjl, hnot]

private lemma counit_mul {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a b : SchoofAlg R m) :
    schoofCounit (schoofMul ε a b) = schoofCounit a * schoofCounit b := by
  unfold schoofCounit schoofMul
  have hsimp : ∀ f : SchoofAlg R m,
      (∑ j : Fin m, ∑ i : Fin m, if i.val = 0 then f i j else 0) =
      ∑ j : Fin m, f ⟨0, hm⟩ j := by
    intro f
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsimp, hsimp, hsimp]
  simp only [Nat.zero_mul, pow_zero, one_mul]
  rw [Finset.sum_mul_sum]
  trans ∑ j : Fin m, ∑ l : Fin m, ∑ r : Fin m,
      if (j.val + l.val) % m = r.val then a ⟨0, hm⟩ j * b ⟨0, hm⟩ l else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    let r₀ : Fin m := ⟨(j.val + l.val) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single r₀]
    · simp [r₀]
    · intro r _ hr
      have hne : (j.val + l.val) % m ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ r₀) h

private lemma counit_one {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) :
    schoofCounit (schoofOne (R := R) (m := m)) = 1 := by
  unfold schoofCounit schoofOne
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma negMod_invol {m : ℕ} (hm : 0 < m) (x : Fin m) :
    ((m - (m - x.val) % m) % m) = x.val := by
  by_cases hx : x.val = 0
  · simp [hx]
  · have h1 : m - x.val < m := Nat.sub_lt hm (Nat.pos_of_ne_zero hx)
    rw [Nat.mod_eq_of_lt h1]
    have h2 : m - (m - x.val) = x.val := Nat.sub_sub_self (Nat.le_of_lt x.isLt)
    rw [h2, Nat.mod_eq_of_lt x.isLt]

private lemma add_negMod_mod {m : ℕ} (hm : 0 < m) (x : Fin m) :
    (x.val + (m - x.val) % m) % m = 0 := by
  by_cases hx : x.val = 0
  · simp [hx]
  · have h1 : m - x.val < m := Nat.sub_lt hm (Nat.pos_of_ne_zero hx)
    rw [Nat.mod_eq_of_lt h1, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.mod_self]

private lemma add_negMod_div {m : ℕ} (hm : 0 < m) (x : Fin m) :
    (x.val + (m - x.val) % m) / m = if x.val = 0 then 0 else 1 := by
  by_cases hx : x.val = 0
  · simp [hx]
  · have h1 : m - x.val < m := Nat.sub_lt hm (Nat.pos_of_ne_zero hx)
    rw [Nat.mod_eq_of_lt h1, Nat.add_sub_of_le (Nat.le_of_lt x.isLt), Nat.div_self hm]
    simp [hx]

private lemma schoofAntipode_basis {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (i' j' i j : Fin m) :
    schoofAntipode hm ε (schoofBasis i' j') i j =
      if i' = ⟨(m - i.val) % m, Nat.mod_lt _ hm⟩ ∧ j' = ⟨(m - j.val) % m, Nat.mod_lt _ hm⟩ then
        if j.val = 0 then 1
        else (ε : R) ^ (j'.val * ((i.val + i'.val) / m)) * (↑ε⁻¹ : R) ^ i.val
      else 0 := by
  unfold schoofAntipode schoofBasis
  dsimp only
  by_cases h : i' = ⟨(m - i.val) % m, Nat.mod_lt _ hm⟩ ∧ j' = ⟨(m - j.val) % m, Nat.mod_lt _ hm⟩
  · rcases h with ⟨hi, hj⟩
    rw [hi, hj]
    split_ifs <;> simp
  · have h' : ¬ (⟨(m - i.val) % m, Nat.mod_lt _ hm⟩ = i' ∧
        ⟨(m - j.val) % m, Nat.mod_lt _ hm⟩ = j') := by
      rintro ⟨hi, hj⟩
      exact h ⟨hi.symm, hj.symm⟩
    simp [h, h']

private lemma conv_antipode_left {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a : SchoofAlg R m) :
    schoofConv hm ε (schoofAntipode hm ε) id a = schoofSmul (schoofCounit a) schoofOne := by
  funext i r
  unfold schoofConv tensorMap schoofComul schoofSmul schoofCounit schoofOne
  dsimp only [id_eq]
  have htensor : ∀ j l : Fin m,
      (∑ i' : Fin m, ∑ j' : Fin m, ∑ k' : Fin m, ∑ l' : Fin m,
        (if j' = l' then
          (↑ε⁻¹ : R) ^ (j'.val * ((i'.val + k'.val) / m)) *
            a ⟨(i'.val + k'.val) % m, Nat.mod_lt _ hm⟩ j'
         else 0) *
        (schoofAntipode hm ε (schoofBasis i' j') i j *
          schoofBasis k' l' i l)) =
      if j = ⟨(m - l.val) % m, Nat.mod_lt _ hm⟩ then
        (if j.val = 0 then 1 else (↑ε⁻¹ : R) ^ i.val) * a ⟨0, hm⟩ l
      else 0 := by
    intro j l
    let i₀ : Fin m := ⟨(m - i.val) % m, Nat.mod_lt _ hm⟩
    let j₀ : Fin m := ⟨(m - j.val) % m, Nat.mod_lt _ hm⟩
    trans ∑ i' : Fin m, ∑ j' : Fin m,
        (if j' = l then
          (↑ε⁻¹ : R) ^ (j'.val * ((i'.val + i.val) / m)) *
            a ⟨(i'.val + i.val) % m, Nat.mod_lt _ hm⟩ j'
         else 0) * schoofAntipode hm ε (schoofBasis i' j') i j
    · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single l]
        · simp [schoofBasis]
        · intro l' _ hl'
          simp [schoofBasis, Ne.symm hl']
        · intro h
          exact absurd (Finset.mem_univ l) h
      · intro k' _ hk'
        simp [schoofBasis, Ne.symm hk']
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · rw [schoofAntipode_basis]
        simp only [i₀, j₀, true_and, ↓reduceIte]
        have hjl_iff : j₀ = l ↔ j = ⟨(m - l.val) % m, Nat.mod_lt _ hm⟩ := by
          constructor
          · intro h
            apply Fin.ext
            have hv := congrArg Fin.val h
            dsimp only [j₀] at hv
            rw [← hv]
            exact (negMod_invol hm j).symm
          · intro h
            apply Fin.ext
            have hv := congrArg Fin.val h
            dsimp only [j₀]
            rw [hv]
            exact negMod_invol hm l
        by_cases hjl : j₀ = l
        · rw [if_pos hjl, if_pos (hjl_iff.mp hjl)]
          have hmod0 : (⟨((m - i.val) % m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := by
            apply Fin.ext
            rw [Nat.add_comm]
            exact add_negMod_mod hm i
          have hjl_fin : (⟨(m - j.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = l := hjl
          have hjl_val : (m - j.val) % m = l.val := congrArg Fin.val hjl
          rw [hmod0, hjl_fin, hjl_val]
          by_cases hj0 : j.val = 0
          · have hl0 : l.val = 0 := by
              rw [← hjl]
              simp [j₀, hj0]
            simp [hj0, hl0]
          · simp only [hj0, ↓reduceIte]
            rw [Nat.add_comm ((m - i.val) % m) i.val]
            calc
              (↑ε⁻¹ : R) ^ (l.val * ((i.val + (m - i.val) % m) / m)) * a ⟨0, hm⟩ l *
                  ((ε : R) ^ (l.val * ((i.val + (m - i.val) % m) / m)) * (↑ε⁻¹ : R) ^ i.val)
                = ((↑ε⁻¹ : R) ^ (l.val * ((i.val + (m - i.val) % m) / m)) *
                    (ε : R) ^ (l.val * ((i.val + (m - i.val) % m) / m))) *
                    ((↑ε⁻¹ : R) ^ i.val * a ⟨0, hm⟩ l) := by
                    simp only [mul_assoc, mul_left_comm, mul_comm]
              _ = (↑ε⁻¹ : R) ^ i.val * a ⟨0, hm⟩ l := by
                    rw [unit_inv_pow_mul_pow, one_mul]
        · rw [if_neg hjl, if_neg (fun h => hjl (hjl_iff.mpr h)), zero_mul]
      · intro j' _ hj'
        rw [schoofAntipode_basis]
        simp [j₀, hj']
      · intro h
        exact absurd (Finset.mem_univ j₀) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [schoofAntipode_basis]
      simp [i₀, hi']
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  simp_rw [htensor]
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin m,
      (∑ j : Fin m,
        if (j.val + l.val) % m = r.val then
          (ε : R) ^ (i.val * ((j.val + l.val) / m)) *
            (if j = ⟨(m - l.val) % m, Nat.mod_lt _ hm⟩ then
              (if j.val = 0 then 1 else (↑ε⁻¹ : R) ^ i.val) * a ⟨0, hm⟩ l
            else 0)
        else 0) =
      if r.val = 0 then a ⟨0, hm⟩ l else 0 := by
    intro l
    let j₁ : Fin m := ⟨(m - l.val) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single j₁]
    · simp only [j₁, ↓reduceIte]
      have hmod0 : ((m - l.val) % m + l.val) % m = 0 := by
        rw [Nat.add_comm]
        exact add_negMod_mod hm l
      rw [hmod0]
      by_cases hr0 : r.val = 0
      · rw [if_pos hr0.symm, if_pos hr0]
        by_cases hl0 : l.val = 0
        · simp [hl0]
        · have hj1ne : (m - l.val) % m ≠ 0 := by
            have hlt : m - l.val < m := Nat.sub_lt hm (Nat.pos_of_ne_zero hl0)
            rw [Nat.mod_eq_of_lt hlt]
            omega
          have hdiv1 : ((m - l.val) % m + l.val) / m = 1 := by
            rw [Nat.add_comm, add_negMod_div hm l, if_neg hl0]
          rw [if_neg hj1ne, hdiv1, mul_one, ← mul_assoc, unit_pow_mul_inv_pow, one_mul]
      · rw [if_neg (Ne.symm hr0), if_neg hr0]
    · intro j _ hj
      simp [j₁, hj]
    · intro h
      exact absurd (Finset.mem_univ j₁) h
  simp_rw [hinner]
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte, mul_one]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro i' _ hi'
      have hi0 : i'.val ≠ 0 := fun h => hi' (Fin.ext h)
      simp [hi0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [hr0]

private lemma conv_antipode_right {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (a : SchoofAlg R m) :
    schoofConv hm ε id (schoofAntipode hm ε) a = schoofSmul (schoofCounit a) schoofOne := by
  have hsymm : schoofConv hm ε id (schoofAntipode hm ε) a =
      schoofConv hm ε (schoofAntipode hm ε) id a := by
    funext i r
    unfold schoofConv tensorMap schoofComul
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.add_comm l.val j.val]
    split_ifs with h
    · congr 1
      trans ∑ k' : Fin m, ∑ l' : Fin m, ∑ i' : Fin m, ∑ j' : Fin m,
          (if j' = l' then
            (↑ε⁻¹ : R) ^ (j'.val * ((i'.val + k'.val) / m)) *
              a ⟨(i'.val + k'.val) % m, Nat.mod_lt _ hm⟩ j'
           else 0) *
          (id (schoofBasis i' j') i l * schoofAntipode hm ε (schoofBasis k' l') i j)
      · trans ∑ i' : Fin m, ∑ k' : Fin m, ∑ j' : Fin m, ∑ l' : Fin m,
            (if j' = l' then
              (↑ε⁻¹ : R) ^ (j'.val * ((i'.val + k'.val) / m)) *
                a ⟨(i'.val + k'.val) % m, Nat.mod_lt _ hm⟩ j'
             else 0) *
            (id (schoofBasis i' j') i l * schoofAntipode hm ε (schoofBasis k' l') i j)
        · refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          trans ∑ i' : Fin m, ∑ l' : Fin m, ∑ j' : Fin m,
              (if j' = l' then
                (↑ε⁻¹ : R) ^ (j'.val * ((i'.val + k'.val) / m)) *
                  a ⟨(i'.val + k'.val) % m, Nat.mod_lt _ hm⟩ j'
               else 0) *
              (id (schoofBasis i' j') i l * schoofAntipode hm ε (schoofBasis k' l') i j)
          · refine Finset.sum_congr rfl fun i' _ => Finset.sum_comm
          · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ =>
          Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [Nat.add_comm i'.val k'.val, mul_comm (id (schoofBasis i' j') i l)]
        by_cases hjl : j' = l'
        · subst hjl
          simp
        · simp [hjl, Ne.symm hjl]
    · rfl
  rw [hsymm, conv_antipode_left hm ε a]

private lemma part1_hopf {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ) :
    IsCommHopfAlg (R := R) hm ε :=
  ⟨schoofMul_assoc hm ε, schoofMul_comm ε, schoofMul_one_left hm ε,
   comul_coassoc hm ε, counit_left hm ε, counit_right hm ε,
   comul_mul hm ε, comul_one hm ε, counit_mul hm ε, counit_one hm,
   conv_antipode_left hm ε, conv_antipode_right hm ε⟩

/-! ### Part 2: Schoof classification Ext¹(ℤ/mℤ, μ_m) ≅ Rˣ/(Rˣ)^m -/

private def scaleMap {R : Type*} [CommRing R] {m : ℕ} (u : Rˣ) :
    SchoofAlg R m → SchoofAlg R m :=
  fun a i j => (u : R) ^ (i.val * j.val) * a i j

private lemma scaleMap_hom {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (ε ε' u : Rˣ) (hε : ε' = ε * u ^ m) :
    IsExtHopfHom hm ε ε' (scaleMap u⁻¹) := by
  have hu_pow : ∀ n : ℕ, (↑ε'⁻¹ : R) ^ n = (↑ε⁻¹ : R) ^ n * (↑u⁻¹ : R) ^ (m * n) := by
    intro n
    have hinv : ε'⁻¹ = ε⁻¹ * (u⁻¹) ^ m := by
      rw [hε, mul_inv, inv_pow, mul_comm]
    rw [hinv, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    funext i j
    simp [scaleMap, schoofAdd, mul_add]
  · intro r a
    funext i j
    simp only [scaleMap, schoofSmul]
    rw [mul_left_comm]
  · funext i j
    unfold scaleMap schoofOne
    split_ifs with hj
    · simp [hj]
    · simp
  · intro a b
    funext i r
    unfold scaleMap schoofMul
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · have hdiv : j.val + l.val = m * ((j.val + l.val) / m) + r.val := by
        rw [← h]
        exact (Nat.div_add_mod (j.val + l.val) m).symm
      have hε' : (ε' : R) ^ (i.val * ((j.val + l.val) / m)) =
          (ε : R) ^ (i.val * ((j.val + l.val) / m)) *
            (u : R) ^ (i.val * (m * ((j.val + l.val) / m))) := by
        rw [hε, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
        have hmul : m * (i.val * ((j.val + l.val) / m)) = i.val * (m * ((j.val + l.val) / m)) := by
          ring
        rw [hmul]
      have hup : (↑u⁻¹ : R) ^ (i.val * j.val) * (↑u⁻¹ : R) ^ (i.val * l.val) =
          (↑u⁻¹ : R) ^ (i.val * (m * ((j.val + l.val) / m))) * (↑u⁻¹ : R) ^ (i.val * r.val) := by
        rw [← pow_add, ← pow_add, ← Nat.mul_add, ← Nat.mul_add]
        congr 2
      rw [hε']
      calc
        (↑u⁻¹ : R) ^ (i.val * r.val) *
            ((ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l))
          = 1 * ((↑u⁻¹ : R) ^ (i.val * r.val) *
              ((ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l))) := (one_mul _).symm
        _ = ((u : R) ^ (i.val * (m * ((j.val + l.val) / m))) *
              (↑u⁻¹ : R) ^ (i.val * (m * ((j.val + l.val) / m)))) *
              ((↑u⁻¹ : R) ^ (i.val * r.val) *
                ((ε : R) ^ (i.val * ((j.val + l.val) / m)) * (a i j * b i l))) := by
              rw [unit_pow_mul_inv_pow]
        _ = (ε : R) ^ (i.val * ((j.val + l.val) / m)) *
              (u : R) ^ (i.val * (m * ((j.val + l.val) / m))) *
              (((↑u⁻¹ : R) ^ (i.val * (m * ((j.val + l.val) / m))) *
                (↑u⁻¹ : R) ^ (i.val * r.val)) * (a i j * b i l)) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (ε : R) ^ (i.val * ((j.val + l.val) / m)) *
              (u : R) ^ (i.val * (m * ((j.val + l.val) / m))) *
              (((↑u⁻¹ : R) ^ (i.val * j.val) * a i j) *
               ((↑u⁻¹ : R) ^ (i.val * l.val) * b i l)) := by
              rw [← hup]
              simp only [mul_assoc, mul_left_comm]
    · simp
  · intro a
    unfold schoofCounit scaleMap
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · simp [hi]
    · rfl
  · intro a
    funext i j k l
    unfold tensorMap schoofComul scaleMap
    have hbasis : ∀ i' j' : Fin m,
        (↑u⁻¹ : R) ^ (i.val * j.val) * schoofBasis i' j' i j =
          if i' = i ∧ j' = j then (↑u⁻¹ : R) ^ (i.val * j.val) else 0 := by
      intro i' j'
      unfold schoofBasis
      by_cases h : i' = i ∧ j' = j
      · rcases h with ⟨hi, hj⟩
        simp [hi, hj]
      · have h' : ¬ (i = i' ∧ j = j') := fun ⟨hi, hj⟩ => h ⟨hi.symm, hj.symm⟩
        simp [h, h']
    have hbasis2 : ∀ k' l' : Fin m,
        (↑u⁻¹ : R) ^ (k.val * l.val) * schoofBasis k' l' k l =
          if k' = k ∧ l' = l then (↑u⁻¹ : R) ^ (k.val * l.val) else 0 := by
      intro k' l'
      unfold schoofBasis
      by_cases h : k' = k ∧ l' = l
      · rcases h with ⟨hk, hl⟩
        simp [hk, hl]
      · have h' : ¬ (k = k' ∧ l = l') := fun ⟨hk, hl⟩ => h ⟨hk.symm, hl.symm⟩
        simp [h, h']
    simp_rw [hbasis, hbasis2]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single l]
          · simp only [and_self, ↓reduceIte]
            by_cases hjl : j = l
            · subst hjl
              simp only [↓reduceIte]
              rw [hu_pow, ← mul_assoc, ← mul_assoc, mul_assoc ((↑ε⁻¹ : R) ^ _),
                  ← pow_add (↑u⁻¹ : R)]
              have hexp : m * j.val * ((i.val + k.val) / m) + ((i.val + k.val) % m) * j.val =
                  i.val * j.val + k.val * j.val := by
                have hdm := Nat.div_add_mod (i.val + k.val) m
                calc
                  m * j.val * ((i.val + k.val) / m) + ((i.val + k.val) % m) * j.val
                    = (m * ((i.val + k.val) / m) + (i.val + k.val) % m) * j.val := by ring
                  _ = (i.val + k.val) * j.val := by rw [hdm]
                  _ = i.val * j.val + k.val * j.val := Nat.add_mul _ _ _
              have hpow_u : (↑u⁻¹ : R) ^ (m * j.val * ((i.val + k.val) / m) +
                  ((i.val + k.val) % m) * j.val) =
                  (↑u⁻¹ : R) ^ (i.val * j.val) * (↑u⁻¹ : R) ^ (k.val * j.val) := by
                rw [hexp, pow_add]
              rw [hpow_u]
              ring
            · simp [hjl]
          · intro l' _ hl'
            simp [hl']
          · intro h
            exact absurd (Finset.mem_univ l) h
        · intro k' _ hk'
          simp [hk']
        · intro h
          exact absurd (Finset.mem_univ k) h
      · intro j' _ hj'
        simp [hj']
      · intro h
        exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      simp [hi']
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro i
    funext i' j'
    unfold scaleMap schoofBasis
    split_ifs with h
    · rcases h with ⟨_, hj⟩
      subst hj
      simp
    · simp
  · intro a j
    unfold scaleMap
    simp

private lemma scaleMap_iso {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    (ε ε' u : Rˣ) (hε : ε' = ε * u ^ m) :
    IsExtHopfIso hm ε ε' (scaleMap u⁻¹) := by
  have hε_back : ε = ε' * (u⁻¹) ^ m := by
    rw [hε, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
  refine ⟨scaleMap_hom hm ε ε' u hε, scaleMap u, ?_, ?_, ?_⟩
  · have h := scaleMap_hom hm ε' ε u⁻¹ hε_back
    rwa [inv_inv] at h
  · intro a
    funext i j
    simp only [scaleMap, ← mul_assoc, unit_pow_mul_inv_pow, one_mul]
  · intro b
    funext i j
    simp only [scaleMap, ← mul_assoc, unit_inv_pow_mul_pow, one_mul]

private def schoofPow {R : Type*} [CommRing R] {m : ℕ} (ε : Rˣ) (a : SchoofAlg R m) :
    ℕ → SchoofAlg R m
  | 0 => schoofOne
  | k + 1 => schoofMul ε (schoofPow ε a k) a

private lemma schoofMul_basis_left {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (ε : Rˣ)
    (i : Fin m) (a : SchoofAlg R m) :
    schoofMul ε (schoofBasis i ⟨0, hm⟩) a = fun i' j' => if i' = i then a i' j' else 0 := by
  funext i' r
  unfold schoofMul schoofBasis
  by_cases hi : i' = i
  · subst hi
    rw [if_pos rfl, Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · rw [Finset.sum_eq_single r]
      · simp [Nat.div_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt]
      · intro l _ hl
        have hne : l.val % m ≠ r.val := by
          rw [Nat.mod_eq_of_lt l.isLt]
          exact fun h => hl (Fin.ext h)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ r) h
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
    simp [hi]

private lemma schoofMul_basis_one_step {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    (ε : Rˣ) (i : Fin m) (j : Fin m) :
    schoofMul ε (schoofBasis i j) (schoofBasis i ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩) =
      if h : j.val + 1 < m then
        schoofBasis i ⟨j.val + 1, h⟩
      else
        schoofSmul ((ε : R) ^ i.val) (schoofBasis i ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩) := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm1 : 1 < m := Nat.lt_of_lt_of_le (by decide) hm
  funext i' r
  unfold schoofMul schoofBasis schoofSmul
  by_cases hi : i' = i
  · subst hi
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single (⟨1, hm1⟩ : Fin m)]
      · simp only [true_and, ↓reduceIte, mul_one]
        by_cases hj : j.val + 1 < m
        · rw [dif_pos hj, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
          simp only [mul_zero, pow_zero]
          by_cases hr : r.val = j.val + 1
          · rw [if_pos hr.symm, if_pos ⟨trivial, Fin.ext hr⟩]
          · rw [if_neg (Ne.symm hr), if_neg (fun h => hr (congrArg Fin.val h.2))]
        · have hjm : j.val + 1 = m := by omega
          rw [dif_neg hj, hjm, Nat.mod_self, Nat.div_self hm0, mul_one]
          by_cases hr0 : r.val = 0
          · rw [if_pos hr0.symm, if_pos ⟨rfl, Fin.ext hr0⟩, mul_one]
          · rw [if_neg (Ne.symm hr0), if_neg (fun h => hr0 (congrArg Fin.val h.2)), mul_zero]
      · intro l _ hl
        simp [hl]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · split_ifs <;> simp [hi]

private lemma schoofPow_basis_one_lt {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    (ε : Rˣ) (i : Fin m) :
    ∀ k, 1 ≤ k → ∀ (hkm : k < m),
      schoofPow ε (schoofBasis i ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩) k =
        schoofBasis i ⟨k, hkm⟩ := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hkm
    by_cases hk0 : k = 0
    · subst hk0
      unfold schoofPow
      exact schoofMul_one_left hm0 ε _
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hklt : k < m := Nat.lt_of_succ_lt hkm
      unfold schoofPow
      rw [ih hk1 hklt, schoofMul_basis_one_step hm ε i ⟨k, hklt⟩, dif_pos hkm]

private lemma schoofPow_basis_one_eq {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    (ε : Rˣ) (i : Fin m) :
    schoofPow ε (schoofBasis i ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩) m =
      schoofSmul ((ε : R) ^ i.val) (schoofBasis i ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩) := by
  have hm_pred : m = (m - 1) + 1 := by omega
  have h1 : 1 ≤ m - 1 := by omega
  have hlt : m - 1 < m := by omega
  have hstep : schoofPow ε (schoofBasis i ⟨1, Nat.lt_of_lt_of_le (by decide) hm⟩) ((m - 1) + 1) =
      schoofSmul ((ε : R) ^ i.val) (schoofBasis i ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩) := by
    unfold schoofPow
    rw [schoofPow_basis_one_lt hm ε i (m - 1) h1 hlt,
        schoofMul_basis_one_step hm ε i ⟨m - 1, hlt⟩]
    have hnot : ¬ (m - 1 + 1 < m) := by omega
    rw [dif_neg hnot]
  rwa [← hm_pred] at hstep

private lemma schoofMul_smul_left {R : Type*} [CommRing R] {m : ℕ} (ε : Rˣ)
    (c : R) (a b : SchoofAlg R m) :
    schoofMul ε (schoofSmul c a) b = schoofSmul c (schoofMul ε a b) := by
  funext i r
  unfold schoofMul schoofSmul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · simp only [mul_assoc, mul_left_comm]
  · simp

private lemma schoofMul_smul_right {R : Type*} [CommRing R] {m : ℕ} (ε : Rˣ)
    (c : R) (a b : SchoofAlg R m) :
    schoofMul ε a (schoofSmul c b) = schoofSmul c (schoofMul ε a b) := by
  rw [schoofMul_comm, schoofMul_smul_left, schoofMul_comm]

private lemma schoofPow_smul {R : Type*} [CommRing R] {m : ℕ} (ε : Rˣ)
    (c : R) (a : SchoofAlg R m) :
    ∀ k : ℕ, schoofPow ε (schoofSmul c a) k = schoofSmul (c ^ k) (schoofPow ε a k) := by
  intro k
  induction k with
  | zero =>
    funext i j
    simp [schoofPow, schoofSmul]
  | succ k ih =>
    unfold schoofPow
    rw [ih, schoofMul_smul_left, schoofMul_smul_right]
    funext i j
    simp only [schoofSmul, pow_succ, ← mul_assoc]

private lemma map_schoofPow {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    {ε ε' : Rˣ} {f : SchoofAlg R m → SchoofAlg R m}
    (hf : IsExtHopfHom hm ε ε' f) (a : SchoofAlg R m) :
    ∀ k : ℕ, f (schoofPow ε a k) = schoofPow ε' (f a) k := by
  intro k
  induction k with
  | zero => exact hf.2.2.1
  | succ k ih =>
    unfold schoofPow
    rw [hf.2.2.2.1, ih]

private lemma ext_hom_preserves_summand {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    {ε ε' : Rˣ} {f : SchoofAlg R m → SchoofAlg R m}
    (hf : IsExtHopfHom hm ε ε' f) (i j i' j' : Fin m) (hne : i' ≠ i) :
    f (schoofBasis i j) i' j' = 0 := by
  have hmul : schoofMul ε (schoofBasis i ⟨0, hm⟩) (schoofBasis i j) = schoofBasis i j := by
    rw [schoofMul_basis_left hm ε i (schoofBasis i j)]
    funext a b
    unfold schoofBasis
    split_ifs <;> simp_all
  have h := congrFun (congrFun (hf.2.2.2.1 (schoofBasis i ⟨0, hm⟩) (schoofBasis i j)) i') j'
  rw [hmul, hf.2.2.2.2.2.2.1 i, schoofMul_basis_left hm ε' i (f (schoofBasis i j))] at h
  simp only [hne, ↓reduceIte] at h
  exact h

private lemma ext_hom_fixes_zero_summand {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m)
    {ε ε' : Rˣ} {f : SchoofAlg R m → SchoofAlg R m}
    (hf : IsExtHopfHom hm ε ε' f) (j : Fin m) :
    f (schoofBasis ⟨0, hm⟩ j) = schoofBasis ⟨0, hm⟩ j := by
  funext i' j'
  by_cases hi : i' = ⟨0, hm⟩
  · subst hi
    exact hf.2.2.2.2.2.2.2 (schoofBasis ⟨0, hm⟩ j) j'
  · rw [ext_hom_preserves_summand hm hf ⟨0, hm⟩ j i' j' hi]
    unfold schoofBasis
    simp [hi]

private lemma ext_hom_implies_pow_ratio {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    {ε ε' : Rˣ} {f : SchoofAlg R m → SchoofAlg R m}
    (hf : IsExtHopfHom (Nat.lt_of_lt_of_le (by decide) hm) ε ε' f) :
    ∃ u : Rˣ, ε' = ε * u ^ m := by
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hm1 : 1 < m := Nat.lt_of_lt_of_le (by decide) hm
  let i0 : Fin m := ⟨0, hm0⟩
  let i1 : Fin m := ⟨1, hm1⟩
  let e11 : SchoofAlg R m := schoofBasis i1 i1
  let c : Fin m → R := fun l => f e11 i1 l
  have hcl_zero : ∀ l : Fin m, l ≠ i1 → c l = 0 := by
    intro l hl
    have hcomul := congrFun (congrFun (congrFun (congrFun (hf.2.2.2.2.2.1 e11) i0) l) i1) l
    unfold schoofComul tensorMap at hcomul
    have hmod01 : (⟨(i0.val + i1.val) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i1 := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hm1
    have hdiv01 : (i0.val + i1.val) / m = 0 := Nat.div_eq_of_lt hm1
    simp only [↓reduceIte, hmod01, hdiv01, mul_zero, pow_zero, one_mul] at hcomul
    have hrhs :
        (∑ i' : Fin m, ∑ j' : Fin m, ∑ k' : Fin m, ∑ l' : Fin m,
          (if j' = l' then
            (↑ε⁻¹ : R) ^ (j'.val * ((i'.val + k'.val) / m)) *
              e11 ⟨(i'.val + k'.val) % m, Nat.mod_lt _ hm0⟩ j'
           else 0) *
          (f (schoofBasis i' j') i0 l * f (schoofBasis k' l') i1 l)) = 0 := by
      refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ =>
        Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun l' _ => ?_
      by_cases hi' : i' = i0
      · subst hi'
        rw [ext_hom_fixes_zero_summand hm0 hf j']
        by_cases hj' : j' = l
        · subst hj'
          by_cases hll' : j' = l'
          · subst hll'
            simp only [↓reduceIte, e11, schoofBasis, hl, and_false, mul_zero, zero_mul]
          · simp [hll']
        · simp [schoofBasis, Ne.symm hj']
      · rw [ext_hom_preserves_summand hm0 hf i' j' i0 l (Ne.symm hi'), zero_mul, mul_zero]
    rw [hrhs] at hcomul
    exact hcomul
  have hf_e11 : f e11 = schoofSmul (c i1) e11 := by
    funext i' j'
    by_cases hi : i' = i1
    · subst hi
      by_cases hj : j' = i1
      · subst hj
        simp [schoofSmul, e11, schoofBasis, c]
      · simp only [schoofSmul, e11, schoofBasis, hj, and_false, ↓reduceIte, mul_zero]
        exact hcl_zero j' hj
    · rw [ext_hom_preserves_summand hm0 hf i1 i1 i' j' hi]
      simp [schoofSmul, e11, schoofBasis, hi]
  have hpow := map_schoofPow hm0 hf e11 m
  rw [schoofPow_basis_one_eq hm ε i1, hf_e11, schoofPow_smul,
      schoofPow_basis_one_eq hm ε' i1] at hpow
  -- Wait: use linearity on LHS
  have hpow_lhs : f (schoofSmul ((ε : R) ^ i1.val) (schoofBasis i1 i0)) =
      schoofSmul ((ε : R) ^ i1.val) (schoofBasis i1 i0) := by
    rw [hf.2.1, hf.2.2.2.2.2.2.1 i1]
  rw [hpow_lhs] at hpow
  have hcoord := congrFun (congrFun hpow i1) i0
  have hi1 : i1.val = 1 := rfl
  have hi0 : i0 = ⟨0, hm0⟩ := rfl
  simp only [schoofSmul, schoofBasis, hi0, and_self, ↓reduceIte, mul_one, hi1, pow_one] at hcoord
  set v : R := c i1
  have hvm : v ^ m * (ε' : R) = (ε : R) := hcoord.symm
  have hv_inv : v * (v ^ (m - 1) * (ε' : R) * (↑ε⁻¹ : R)) = 1 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    calc
      v * (v ^ (m - 1) * (ε' : R) * (↑ε⁻¹ : R))
        = (v ^ (m - 1) * v) * (ε' : R) * (↑ε⁻¹ : R) := by ring
      _ = v ^ m * (ε' : R) * (↑ε⁻¹ : R) := by rw [← pow_succ, ← hm_eq]
      _ = (ε : R) * (↑ε⁻¹ : R) := by rw [hvm]
      _ = 1 := Units.mul_inv ε
  let u_inv : Rˣ :=
    ⟨v, v ^ (m - 1) * (ε' : R) * (↑ε⁻¹ : R), hv_inv, by rw [mul_comm]; exact hv_inv⟩
  refine ⟨u_inv⁻¹, ?_⟩
  apply Units.ext
  have h1 : (ε : R) * (↑u_inv⁻¹ : R) ^ m = (ε' : R) := by
    calc
      (ε : R) * (↑u_inv⁻¹ : R) ^ m
        = (v ^ m * (ε' : R)) * (↑u_inv⁻¹ : R) ^ m := by rw [hvm]
      _ = ((u_inv : R) ^ m * (↑u_inv⁻¹ : R) ^ m) * (ε' : R) := by
            simp only [u_inv, mul_assoc, mul_left_comm, mul_comm]
      _ = (ε' : R) := by rw [unit_pow_mul_inv_pow, one_mul]
  simpa [Units.val_mul, Units.val_pow_eq_pow_val] using h1.symm

private lemma part2_classification {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m)
    (ε ε' : Rˣ) :
    (∃ f, IsExtHopfIso (R := R) (Nat.lt_of_lt_of_le (by decide) hm) ε ε' f) ↔
      ∃ u : Rˣ, ε' = ε * u ^ m := by
  constructor
  · rintro ⟨f, hf, _⟩
    exact ext_hom_implies_pow_ratio hm hf
  · rintro ⟨u, hu⟩
    exact ⟨scaleMap u⁻¹, scaleMap_iso (Nat.lt_of_lt_of_le (by decide) hm) ε ε' u hu⟩

private lemma part3_splitting {R : Type*} [CommRing R] {m : ℕ} (hm : 2 ≤ m) (ε : Rˣ) :
    (∃ f, IsExtHopfIso (R := R) (Nat.lt_of_lt_of_le (by decide) hm) ε 1 f) ↔
      ∃ u : Rˣ, ε = u ^ m := by
  rw [part2_classification hm ε 1]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left hu.symm
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [hu, inv_pow, mul_inv_cancel]

/-! ### Part 4: Automatic splitting of the special fibre over perfect/algebraically closed k -/

private lemma part4_special_fibre {k : Type*} [Field k] {p : ℕ} (hp : Nat.Prime p)
    (hsurj : ∀ y : k, ∃ x : k, x ^ p = y) (ε : kˣ) :
    ∃ f, IsExtHopfIso (R := k) hp.pos ε 1 f := by
  rw [part3_splitting hp.two_le ε]
  rcases hsurj (ε : k) with ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    intro h
    subst h
    rw [zero_pow hp.ne_zero] at hx
    exact ε.ne_zero hx.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply Units.ext
  simpa [Units.val_pow_eq_pow_val] using hx.symm

/-! ### Part 5: Serre-Tate first-order splitting obstruction -/

private lemma prime_dvd_sub_pow_sub {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    (u : R) :
    (p : R) ∣ (u - 1) ^ p - (u ^ p - 1) := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · refine ⟨1 - u, ?_⟩
    push_cast
    ring
  · have hneg1 : (-1 : R) ^ p = -1 := by
      rcases Nat.odd_iff.mpr hodd with ⟨k, hk⟩
      rw [hk, pow_add, pow_mul]
      simp
    have hbin : (u - 1) ^ p = ∑ k ∈ Finset.range (p + 1), u ^ k * (-1 : R) ^ (p - k) * (p.choose k : R) := by
      rw [sub_eq_add_neg, add_pow]
    rw [hbin, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one]
    have hsplit : ∑ k ∈ Finset.range p, u ^ k * (-1 : R) ^ (p - k) * (p.choose k : R) =
        (-1 : R) ^ p + ∑ k ∈ Finset.Ico 1 p, u ^ k * (-1 : R) ^ (p - k) * (p.choose k : R) := by
      have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp
    rw [hsplit, hneg1]
    have hcancel : -1 + (∑ k ∈ Finset.Ico 1 p, u ^ k * (-1 : R) ^ (p - k) * (p.choose k : R)) +
        u ^ p - (u ^ p - 1) =
        ∑ k ∈ Finset.Ico 1 p, u ^ k * (-1 : R) ^ (p - k) * (p.choose k : R) := by
      ring
    rw [hcancel]
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hdvd : p ∣ p.choose k := hp.dvd_choose_self (Nat.pos_iff_ne_zero.mp hk.1) hk.2
    rcases hdvd with ⟨c, hc⟩
    refine ⟨u ^ k * (-1 : R) ^ (p - k) * (c : R), ?_⟩
    rw [hc, Nat.cast_mul]
    simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma prime_sq_dvd_one_add_mul_pow_sub_one {R : Type*} [CommRing R] {p : ℕ}
    (hp : 1 ≤ p) (b : R) :
    (p : R) * (p : R) ∣ (1 + (p : R) * b) ^ p - 1 := by
  rw [add_comm (1 : R) ((p : R) * b), add_pow ((p : R) * b) (1 : R) p]
  have hrange : Finset.range (p + 1) = insert 0 (Finset.Ico 1 (p + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [add_sub_cancel_left]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  by_cases hk1 : k = 1
  · subst hk1
    simp only [pow_one, Nat.choose_one_right]
    refine ⟨b, ?_⟩
    ring
  · have hk2 : 2 ≤ k := by omega
    have hkm : k = 2 + (k - 2) := by omega
    rw [hkm, pow_add, mul_pow, sq]
    refine ⟨((p : R) * b) ^ (k - 2) * b ^ 2 * (p.choose (2 + (k - 2)) : R), ?_⟩
    ring

private lemma part5_serre_tate {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    (hnzd : ∀ x : R, (p : R) * x = 0 → x = 0)
    (hred : ∀ x : R, (p : R) ∣ x ^ p → (p : R) ∣ x) :
    (∀ (a : R) (q : Rˣ), (q : R) = 1 + (p : R) * a →
      (∃ f, IsExtHopfIso (R := R) hp.pos q 1 f) → (p : R) ∣ a) ∧
    (¬ ((p : R) ∣ 1) → ∀ (q : Rˣ), (q : R) = 1 + (p : R) →
      ¬ ∃ f, IsExtHopfIso (R := R) hp.pos q 1 f) := by
  have hmain : ∀ (a : R) (q : Rˣ), (q : R) = 1 + (p : R) * a →
      (∃ f, IsExtHopfIso (R := R) hp.pos q 1 f) → (p : R) ∣ a := by
    intro a q hq hsplit
    rw [part3_splitting hp.two_le q] at hsplit
    rcases hsplit with ⟨u, hu⟩
    have hup : (u : R) ^ p = 1 + (p : R) * a := by
      rw [← hq, hu, Units.val_pow_eq_pow_val]
    have hdvd_diff : (p : R) ∣ (u : R) ^ p - 1 := by
      rw [hup, add_sub_cancel_left]
      exact dvd_mul_right _ _
    have hdvd_sub_pow : (p : R) ∣ ((u : R) - 1) ^ p := by
      have h1 := prime_dvd_sub_pow_sub hp (u : R)
      have h2 := dvd_add h1 hdvd_diff
      rwa [sub_add_cancel] at h2
    have hdvd_sub : (p : R) ∣ (u : R) - 1 := hred _ hdvd_sub_pow
    rcases hdvd_sub with ⟨b, hb⟩
    have hu_eq : (u : R) = 1 + (p : R) * b := by
      have h := congrArg (· + 1) hb
      simpa [sub_add_cancel, add_comm] using h
    have hsq : (p : R) * (p : R) ∣ (p : R) * a := by
      have h := prime_sq_dvd_one_add_mul_pow_sub_one hp.one_le b
      rwa [← hu_eq, hup, add_sub_cancel_left] at h
    rcases hsq with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hzero : (p : R) * (a - (p : R) * c) = 0 := by
      rw [mul_sub, hc, ← mul_assoc, sub_self]
    have hsub := hnzd _ hzero
    exact sub_eq_zero.mp hsub
  refine ⟨hmain, ?_⟩
  intro hndvd q hq hsplit
  have hq' : (q : R) = 1 + (p : R) * 1 := by rw [mul_one]; exact hq
  exact hndvd (hmain 1 q hq' hsplit)

end OMA.P_mo_432381

theorem OMA.solution : type_of% @OMA.S_mo_432381.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ m hm ε
    exact OMA.P_mo_432381.part1_hopf hm ε
  · intro R _ m hm ε ε'
    exact OMA.P_mo_432381.part2_classification hm ε ε'
  · intro R _ m hm ε
    exact OMA.P_mo_432381.part3_splitting hm ε
  · intro k _ p hp hsurj ε
    exact OMA.P_mo_432381.part4_special_fibre hp hsurj ε
  · intro R _ p hp hnzd hred
    exact OMA.P_mo_432381.part5_serre_tate hp hnzd hred
