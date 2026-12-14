import OMAStatements.S_mo_430101
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_430101

namespace OMA.X197w7B

abbrev Mat := ℤ × ℤ × ℤ × ℤ

lemma pmul (x y : ℤ) : ((x*y)%2 = 1 ∧ x%2 = 1 ∧ y%2 = 1) ∨ ((x*y)%2 = 0 ∧ (x%2 = 0 ∨ y%2 = 0)) := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
  simp [Int.mul_emod, hx, hy]

lemma mm (a b c d e f g h : ℤ) : matMul (a,b,c,d) (e,f,g,h) = (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h) := rfl
lemma md (a b c d : ℤ) : matDet (a,b,c,d) = a*d - b*c := rfl
lemma ma (a b c d : ℤ) : matAdj (a,b,c,d) = (d, -b, -c, a) := rfl

lemma mul_assoc' (A B C : Mat) : matMul (matMul A B) C = matMul A (matMul B C) := by
  obtain ⟨a,b,c,d⟩ := A; obtain ⟨e,f,g,h⟩ := B; obtain ⟨i,j,k,l⟩ := C
  simp only [mm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

lemma det_mul (A B : Mat) : matDet (matMul A B) = matDet A * matDet B := by
  obtain ⟨a,b,c,d⟩ := A; obtain ⟨e,f,g,h⟩ := B
  simp only [mm, md]; ring

lemma det_adj (A : Mat) : matDet (matAdj A) = matDet A := by
  obtain ⟨a,b,c,d⟩ := A; simp only [ma, md]; ring

lemma adj_adj (A : Mat) : matAdj (matAdj A) = A := by
  obtain ⟨a,b,c,d⟩ := A; simp [ma]

lemma adj_mul_self (A : Mat) (h : matDet A = 1) : matMul (matAdj A) A = matId := by
  obtain ⟨a,b,c,d⟩ := A; simp only [md] at h; simp only [ma, mm, matId, Prod.mk.injEq]
  refine ⟨by linear_combination h, by ring, by ring, by linear_combination h⟩

lemma mul_adj_self (A : Mat) (h : matDet A = 1) : matMul A (matAdj A) = matId := by
  obtain ⟨a,b,c,d⟩ := A; simp only [md] at h; simp only [ma, mm, matId, Prod.mk.injEq]
  refine ⟨by linear_combination h, by ring, by ring, by linear_combination h⟩

lemma id_mul' (A : Mat) : matMul matId A = A := by
  obtain ⟨a,b,c,d⟩ := A; simp [mm, matId]

lemma mul_id' (A : Mat) : matMul A matId = A := by
  obtain ⟨a,b,c,d⟩ := A; simp [mm, matId]

lemma det_conj (g A : Mat) (h : matDet g = 1) : matDet (matConj g A) = matDet A := by
  simp only [matConj, det_mul, det_adj, h]; ring

lemma conj_mul (g A B : Mat) (h : matDet g = 1) :
    matConj g (matMul A B) = matMul (matConj g A) (matConj g B) := by
  simp only [matConj, mul_assoc']
  rw [← mul_assoc' (matAdj g) g, adj_mul_self g h, id_mul']

lemma conj_conj_adj (g A : Mat) (h : matDet g = 1) : matConj g (matConj (matAdj g) A) = A := by
  simp only [matConj, adj_adj, mul_assoc']
  rw [mul_adj_self g h, mul_id', ← mul_assoc', mul_adj_self g h, id_mul']

lemma conj_adj_conj (g A : Mat) (h : matDet g = 1) : matConj (matAdj g) (matConj g A) = A := by
  have := conj_conj_adj (matAdj g) A (by rw [det_adj, h])
  rwa [adj_adj] at this

lemma conjS (a b c d : ℤ) : matConj matS (a,b,c,d) = (d, -c, -b, a) := by
  simp [matConj, matS, mm, ma]
lemma conjT (a b c d : ℤ) : matConj matT (a,b,c,d) = (a+c, b+d-a-c, c, d-c) := by
  simp only [matConj, matT, mm, ma, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
lemma conjG (a b c d : ℤ) : matConj matGTheta (a,b,c,d) = (d-b, a-c+b-d, -b, a+b) := by
  simp only [matConj, matGTheta, matT, matS, mm, ma, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma detS : matDet matS = 1 := rfl
lemma detT : matDet matT = 1 := rfl
lemma detG : matDet matGTheta = 1 := rfl

lemma theta_iff (A : Mat) : inGammaTheta A ↔ matDet A = 1 ∧ A.1 % 2 = A.2.2.2 % 2 ∧ A.2.1 % 2 = A.2.2.1 % 2 := by
  obtain ⟨a,b,c,d⟩ := A
  simp only [inGammaTheta, inSL2Z, md]
  have := pmul a d; have := pmul b c
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, by omega⟩

/-! Part 1 -/

lemma nd_helper : True := trivial


lemma g0_mul (A B : Mat) (hA : inGamma0 A) (hB : inGamma0 B) : inGamma0 (matMul A B) := by
  refine ⟨by show matDet _ = 1; rw [det_mul, (hA.1 : matDet A = 1), (hB.1 : matDet B = 1)]; rfl, ?_⟩
  obtain ⟨a,b,c,d⟩ := A; obtain ⟨e,f,g,h⟩ := B
  have h1 := hA.2; have h2 := hB.2; simp only [mm]; simp only at h1 h2
  have := pmul c e; have := pmul d g; omega

lemma g0_adj (A : Mat) (hA : inGamma0 A) : inGamma0 (matAdj A) := by
  refine ⟨by show matDet _ = 1; rw [det_adj]; exact hA.1, ?_⟩
  obtain ⟨a,b,c,d⟩ := A; have h1 := hA.2; simp only [ma]; simp only at h1; omega

lemma gu_mul (A B : Mat) (hA : inGammaUpper0 A) (hB : inGammaUpper0 B) : inGammaUpper0 (matMul A B) := by
  refine ⟨by show matDet _ = 1; rw [det_mul, (hA.1 : matDet A = 1), (hB.1 : matDet B = 1)]; rfl, ?_⟩
  obtain ⟨a,b,c,d⟩ := A; obtain ⟨e,f,g,h⟩ := B
  have h1 := hA.2; have h2 := hB.2; simp only [mm]; simp only at h1 h2
  have := pmul a f; have := pmul b h; omega

lemma gu_adj (A : Mat) (hA : inGammaUpper0 A) : inGammaUpper0 (matAdj A) := by
  refine ⟨by show matDet _ = 1; rw [det_adj]; exact hA.1, ?_⟩
  obtain ⟨a,b,c,d⟩ := A; have h1 := hA.2; simp only [ma]; simp only at h1; omega

lemma gt_mul (A B : Mat) (hA : inGammaTheta A) (hB : inGammaTheta B) : inGammaTheta (matMul A B) := by
  rw [theta_iff] at *
  refine ⟨by simp only [det_mul, hA.1, hB.1]; rfl, ?_⟩
  obtain ⟨a,b,c,d⟩ := A; obtain ⟨e,f,g,h⟩ := B
  obtain ⟨-, h1, h2⟩ := hA; obtain ⟨-, h3, h4⟩ := hB
  simp only [mm]; simp only at h1 h2 h3 h4
  have := pmul a e; have := pmul b g; have := pmul a f; have := pmul b h
  have := pmul c e; have := pmul d g; have := pmul c f; have := pmul d h
  constructor <;> omega

lemma gt_adj (A : Mat) (hA : inGammaTheta A) : inGammaTheta (matAdj A) := by
  rw [theta_iff] at *
  refine ⟨by simp only [det_adj, hA.1], ?_⟩
  obtain ⟨a,b,c,d⟩ := A; obtain ⟨-, h1, h2⟩ := hA; simp only [ma]; simp only at h1 h2; omega

lemma conj1 (A : Mat) : inGamma0 A ↔ inGammaUpper0 (matConj matS A) := by
  have hd := det_conj matS A detS
  obtain ⟨a,b,c,d⟩ := A
  simp only [inGamma0, inGammaUpper0, inSL2Z, hd]; rw [conjS]; simp only; omega

lemma conj2 (A : Mat) : inGammaUpper0 A ↔ inGammaTheta (matConj matT A) := by
  have hd := det_conj matT A detT
  rw [theta_iff, hd]
  obtain ⟨a,b,c,d⟩ := A
  simp only [inGammaUpper0, inSL2Z]; rw [conjT]; simp only [md]
  have := pmul a d; have := pmul b c
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, by omega⟩

lemma conj3 (A : Mat) : inGamma0 A ↔ inGammaTheta (matConj matGTheta A) := by
  have hd := det_conj matGTheta A detG
  rw [theta_iff, hd]
  obtain ⟨a,b,c,d⟩ := A
  simp only [inGamma0, inSL2Z]; rw [conjG]; simp only [md]
  have := pmul a d; have := pmul b c
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, by omega⟩

lemma part1 : ((inGamma0 matId ∧
      (∀ A B, inGamma0 A → inGamma0 B → inGamma0 (matMul A B)) ∧
      (∀ A, inGamma0 A → inGamma0 (matAdj A))) ∧
     (inGammaUpper0 matId ∧
      (∀ A B, inGammaUpper0 A → inGammaUpper0 B → inGammaUpper0 (matMul A B)) ∧
      (∀ A, inGammaUpper0 A → inGammaUpper0 (matAdj A))) ∧
     (inGammaTheta matId ∧
      (∀ A B, inGammaTheta A → inGammaTheta B → inGammaTheta (matMul A B)) ∧
      (∀ A, inGammaTheta A → inGammaTheta (matAdj A))) ∧
     (∀ A, inGamma0 A ↔ inGammaUpper0 (matConj matS A)) ∧
     (∀ A, inGammaUpper0 A ↔ inGammaTheta (matConj matT A)) ∧
     (∀ A, inGamma0 A ↔ inGammaTheta (matConj matGTheta A)) ∧
     ((∀ A, inSL2Z A →
        inGamma0 A ∨
        inGamma0 (matMul A (matAdj matS)) ∨
        inGamma0 (matMul A (matAdj (matMul matS matT)))) ∧
      ¬ inGamma0 matS ∧ ¬ inGamma0 (matMul matS matT) ∧
      ¬ inGamma0 (matMul matS (matAdj (matMul matS matT)))) ∧
     ((∀ A, inSL2Z A →
        inGammaUpper0 A ∨
        inGammaUpper0 (matMul A (matAdj matT)) ∨
        inGammaUpper0 (matMul A (matAdj matS))) ∧
      ¬ inGammaUpper0 matT ∧ ¬ inGammaUpper0 matS ∧
      ¬ inGammaUpper0 (matMul matT (matAdj matS))) ∧
     ((∀ A, inSL2Z A →
        inGammaTheta A ∨
        inGammaTheta (matMul A (matAdj matT)) ∨
        inGammaTheta (matMul A (matAdj matGTheta))) ∧
      ¬ inGammaTheta matT ∧ ¬ inGammaTheta matGTheta ∧
      ¬ inGammaTheta (matMul matT (matAdj matGTheta)))) := by
  refine ⟨⟨by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], g0_mul, g0_adj⟩, ⟨by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], gu_mul, gu_adj⟩, ⟨by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], gt_mul, gt_adj⟩,
    conj1, conj2, conj3, ⟨?_, by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj]⟩, ⟨?_, by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj]⟩,
    ⟨?_, by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj], by norm_num [inGamma0, inGammaUpper0, inGammaTheta, inSL2Z, matDet, matId, matS, matT, matGTheta, matMul, matAdj]⟩⟩
  · rintro ⟨a,b,c,d⟩ h
    have h' : a*d - b*c = 1 := h
    have h1 : matDet (a,b,c,d) = 1 := h
    have hm1 : matMul (a,b,c,d) (matAdj matS) = (-b, a, -d, c) := by simp [matS, ma, mm]
    have hm2 : matMul (a,b,c,d) (matAdj (matMul matS matT)) = (a-b, a, c-d, c) := by
      simp only [matS, matT, ma, mm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
    have e1 : matDet (-b, a, -d, c) = 1 := by rw [md]; linear_combination h'
    have e2 : matDet (a-b, a, c-d, c) = 1 := by rw [md]; linear_combination h'
    rw [hm1, hm2]; simp only [inGamma0, inSL2Z, e1, e2, h1, true_and]; omega
  · rintro ⟨a,b,c,d⟩ h
    have h' : a*d - b*c = 1 := h
    have h1 : matDet (a,b,c,d) = 1 := h
    have hm1 : matMul (a,b,c,d) (matAdj matT) = (a, b-a, c, d-c) := by
      simp only [matT, ma, mm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
    have hm2 : matMul (a,b,c,d) (matAdj matS) = (-b, a, -d, c) := by simp [matS, ma, mm]
    have e1 : matDet (a, b-a, c, d-c) = 1 := by rw [md]; linear_combination h'
    have e2 : matDet (-b, a, -d, c) = 1 := by rw [md]; linear_combination h'
    rw [hm1, hm2]; simp only [inGammaUpper0, inSL2Z, e1, e2, h1, true_and]; omega
  · rintro ⟨a,b,c,d⟩ h
    have h' : a*d - b*c = 1 := h
    have h1 : matDet (a,b,c,d) = 1 := h
    have hm1 : matMul (a,b,c,d) (matAdj matT) = (a, b-a, c, d-c) := by
      simp only [matT, ma, mm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
    have hm2 : matMul (a,b,c,d) (matAdj matGTheta) = (-b, a+b, -d, c+d) := by
      simp only [matGTheta, matT, matS, ma, mm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
    have e1 : matDet (a, b-a, c, d-c) = 1 := by rw [md]; linear_combination h'
    have e2 : matDet (-b, a+b, -d, c+d) = 1 := by rw [md]; linear_combination h'
    rw [hm1, hm2]; simp only [theta_iff, e1, e2, h1, true_and]
    have := pmul a d; have := pmul b c; omega

/-! Part 2 -/

lemma podd (p k x : ℤ) (hp : p % 2 = 1) (h : x = p*k) : k % 2 = x % 2 := by
  have := pmul p k; omega

lemma fin_fact (p : ℤ) (hp : p ≠ 0) (a b c d j k l : ℤ) (hdet : a*d - b*c = p)
    (hk : b - a*j = p*k) (hl : d - c*j = p*l) :
    matDet (a,k,c,l) = 1 ∧ (a,b,c,d) = matMul (a,k,c,l) (1,j,0,p) := by
  refine ⟨?_, ?_⟩
  · rw [md]; apply mul_left_cancel₀ hp; linear_combination c * hk - a * hl + hdet
  · simp only [mm, Prod.mk.injEq]; refine ⟨by ring, by linarith, by ring, by linarith⟩

lemma inf_fact (p : ℤ) (hp : p ≠ 0) (a' b c' d : ℤ) (hdet : (p*a')*d - b*(p*c') = p) :
    matDet (a',b,c',d) = 1 ∧ (p*a', b, p*c', d) = matMul (a',b,c',d) (p,0,0,1) := by
  refine ⟨?_, ?_⟩
  · rw [md]; apply mul_left_cancel₀ hp; linear_combination hdet
  · simp only [mm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩

lemma exists_j (p : ℕ) (hp : Nat.Prime p) (x y : ℤ) (hx : ¬ (p:ℤ) ∣ x) :
    ∃ j : ℕ, j < p ∧ (p:ℤ) ∣ y - x * (j:ℤ) := by
  have hirr : Irreducible (p:ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨u, v, huv⟩ := ((hirr.coprime_iff_not_dvd).mpr hx)
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  refine ⟨((y*v) % p).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos (y*v) hp0; have := Int.emod_nonneg (y*v) hp0.ne'; omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne'), Int.emod_def]
    exact ⟨y*u + x*(y*v/p), by linear_combination (-y) * huv⟩

lemma not_dvd_two (p : ℕ) (hodd : p % 2 = 1) (hp : Nat.Prime p) : ¬ (p:ℤ) ∣ 2 := by
  intro h
  have := Int.le_of_dvd (by norm_num) h
  have := hp.two_le
  omega

lemma prime_dvd_mul (p : ℕ) (hp : Nat.Prime p) (x y : ℤ) (h : (p:ℤ) ∣ x * y) : (p:ℤ) ∣ x ∨ (p:ℤ) ∣ y :=
  (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h

/-- generic covering: shape (1, e*j; 0, p) and (p,0;0,1) -/
lemma cover_gen (p : ℕ) (hp : Nat.Prime p) (hodd : p % 2 = 1) (e : ℤ) (he : e = 1 ∨ e = 2)
    (a b c d : ℤ) (hdet : a*d - b*c = p) :
    (∃ a' c', a = p*a' ∧ c = p*c' ∧ matDet (a',b,c',d) = 1 ∧
        (a,b,c,d) = matMul (a',b,c',d) (repTpInf p)) ∨
    (∃ j : ℕ, j < p ∧ ∃ k l, b - a*(e*j) = p*k ∧ d - c*(e*j) = p*l ∧ matDet (a,k,c,l) = 1 ∧
        (a,b,c,d) = matMul (a,k,c,l) (1, e*j, 0, p)) := by
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpe : ¬ (p:ℤ) ∣ e := by
    rcases he with he | he <;> subst he
    · intro h; have := Int.le_of_dvd (by norm_num) h; have := hp.two_le; omega
    · exact not_dvd_two p hodd hp
  have fin : ∀ j : ℕ, j < p → (p:ℤ) ∣ b - a*(e*j) → (p:ℤ) ∣ d - c*(e*j) →
      (∃ j : ℕ, j < p ∧ ∃ k l, b - a*(e*j) = p*k ∧ d - c*(e*j) = p*l ∧ matDet (a,k,c,l) = 1 ∧
        (a,b,c,d) = matMul (a,k,c,l) (1, e*j, 0, p)) := by
    intro j hj ⟨k, hk⟩ ⟨l, hl⟩
    obtain ⟨h1, h2⟩ := fin_fact p hp0 a b c d (e*j) k l hdet hk hl
    exact ⟨j, hj, k, l, hk, hl, h1, h2⟩
  by_cases ha : (p:ℤ) ∣ a
  · by_cases hc : (p:ℤ) ∣ c
    · left
      obtain ⟨a', rfl⟩ := ha; obtain ⟨c', rfl⟩ := hc
      obtain ⟨h1, h2⟩ := inf_fact p hp0 a' b c' d hdet
      exact ⟨a', c', rfl, rfl, h1, h2⟩
    · right
      have hb : (p:ℤ) ∣ b := by
        have : (p:ℤ) ∣ b * c := by
          obtain ⟨a', rfl⟩ := ha; exact ⟨a'*d - 1, by linear_combination -hdet⟩
        rcases prime_dvd_mul p hp _ _ this with h | h
        · exact h
        · exact absurd h hc
      have hce : ¬ (p:ℤ) ∣ c * e := by
        intro h; rcases prime_dvd_mul p hp _ _ h with h | h
        · exact hc h
        · exact hpe h
      obtain ⟨j, hj, hjd⟩ := exists_j p hp (c*e) d hce
      refine fin j hj ?_ (by convert hjd using 2; ring)
      exact dvd_sub hb (dvd_mul_of_dvd_left ha _)
  · right
    have hae : ¬ (p:ℤ) ∣ a * e := by
      intro h; rcases prime_dvd_mul p hp _ _ h with h | h
      · exact ha h
      · exact hpe h
    obtain ⟨j, hj, hjd⟩ := exists_j p hp (a*e) b hae
    have hk : (p:ℤ) ∣ b - a*(e*j) := by convert hjd using 2; ring
    refine fin j hj hk ?_
    have : (p:ℤ) ∣ a * (d - c*(e*j)) := by
      obtain ⟨k, hk⟩ := hk
      exact ⟨c*k + 1, by linear_combination c * hk + hdet⟩
    rcases prime_dvd_mul p hp _ _ this with h | h
    · exact absurd h ha
    · exact h

lemma dis_fin (p : ℕ) (hodd : p % 2 = 1) (e : ℤ) (he : e = 1 ∨ e = 2) (i j : ℕ) (hi : i < p) (hj : j < p)
    (g : Mat) (h : ((1:ℤ), e*(i:ℤ), (0:ℤ), (p:ℤ)) = matMul g (1, e*j, 0, p)) : i = j := by
  obtain ⟨x,y,z,w⟩ := g
  simp only [mm, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, -⟩ := h
  have hx : x = 1 := by linarith
  subst hx
  have hp : (0:ℤ) < p := by omega
  have hy1 : y < 2 := by
    by_contra hc; push Not at hc
    have : y * (p:ℤ) ≥ 2 * p := by nlinarith
    rcases he with rfl | rfl <;> omega
  have hy2 : y > -2 := by
    by_contra hc; push Not at hc
    have : y * (p:ℤ) ≤ -2 * p := by nlinarith
    rcases he with rfl | rfl <;> omega
  interval_cases y <;> rcases he with rfl | rfl <;> omega

lemma dis_inf (p : ℕ) (hp : 2 ≤ p) (e : ℤ) (j : ℕ) (g : Mat)
    (h : ((1:ℤ), e*(j:ℤ), (0:ℤ), (p:ℤ)) = matMul g (repTpInf p)) : False := by
  obtain ⟨x,y,z,w⟩ := g
  simp only [repTpInf, mm, Prod.mk.injEq] at h
  obtain ⟨h1, -, -, -⟩ := h
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp
  rcases lt_trichotomy x 0 with hx | hx | hx
  · nlinarith
  · subst hx; simp at h1
  · nlinarith

lemma dconj1 (p : ℕ) (M : Mat) : inDelta0 p M ↔ inDeltaUpper0 p (matConj matS M) := by
  have hd := det_conj matS M detS
  obtain ⟨a,b,c,d⟩ := M
  simp only [inDelta0, inDeltaUpper0, hd]; rw [conjS]; simp only; omega

lemma dconj2 (p : ℕ) (hodd : p % 2 = 1) (M : Mat) : inDeltaUpper0 p M ↔ inDeltaTheta p (matConj matT M) := by
  have hd := det_conj matT M detT
  simp only [inDeltaUpper0, inDeltaTheta, hd]
  obtain ⟨a,b,c,d⟩ := M
  rw [conjT]; simp only [md]
  have := pmul a d; have := pmul b c
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, by omega⟩

lemma dconj3 (p : ℕ) (hodd : p % 2 = 1) (M : Mat) : inDelta0 p M ↔ inDeltaTheta p (matConj matGTheta M) := by
  have hd := det_conj matGTheta M detG
  simp only [inDelta0, inDeltaTheta, hd]
  obtain ⟨a,b,c,d⟩ := M
  rw [conjG]; simp only [md]
  have := pmul a d; have := pmul b c
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, by omega, by omega⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, by omega⟩

lemma g0_det (g : Mat) (h : inGamma0 g) : matDet g = 1 := h.1
lemma gu_det (g : Mat) (h : inGammaUpper0 g) : matDet g = 1 := h.1
lemma gt_det (g : Mat) (h : inGammaTheta g) : matDet g = 1 := h.1

lemma d0_mul (p : ℕ) (g M : Mat) (hg : inGamma0 g) (hM : inDelta0 p M) :
    inDelta0 p (matMul g M) ∧ inDelta0 p (matMul M g) := by
  have e1 := det_mul g M; have e2 := det_mul M g
  rw [g0_det g hg, hM.1] at e1 e2
  refine ⟨⟨by rw [e1]; ring, ?_⟩, ⟨by rw [e2]; ring, ?_⟩⟩ <;>
  · obtain ⟨x,y,z,w⟩ := g; obtain ⟨a,b,c,d⟩ := M
    have h1 := hg.2; have h2 := hM.2; simp only [mm]; simp only at h1 h2
    have := pmul z a; have := pmul w c; have := pmul c x; have := pmul d z; omega

lemma du_mul (p : ℕ) (g M : Mat) (hg : inGammaUpper0 g) (hM : inDeltaUpper0 p M) :
    inDeltaUpper0 p (matMul g M) ∧ inDeltaUpper0 p (matMul M g) := by
  have e1 := det_mul g M; have e2 := det_mul M g
  rw [gu_det g hg, hM.1] at e1 e2
  refine ⟨⟨by rw [e1]; ring, ?_⟩, ⟨by rw [e2]; ring, ?_⟩⟩ <;>
  · obtain ⟨x,y,z,w⟩ := g; obtain ⟨a,b,c,d⟩ := M
    have h1 := hg.2; have h2 := hM.2; simp only [mm]; simp only at h1 h2
    have := pmul x b; have := pmul y d; have := pmul a y; have := pmul b w; omega

lemma pk (x y k : ℤ) (hx : x % 2 = k) : (x*y)%2 = (k * (y%2)) % 2 := by rw [Int.mul_emod, hx]
lemma pk' (x y k : ℤ) (hy : y % 2 = k) : (x*y)%2 = ((x%2) * k) % 2 := by rw [Int.mul_emod, hy]

lemma dt_mul (p : ℕ) (g M : Mat) (hg : inGammaTheta g) (hM : inDeltaTheta p M) :
    inDeltaTheta p (matMul g M) ∧ inDeltaTheta p (matMul M g) := by
  have e1 := det_mul g M; have e2 := det_mul M g
  rw [gt_det g hg, hM.1] at e1 e2
  refine ⟨⟨by rw [e1]; ring, ?_⟩, ⟨by rw [e2]; ring, ?_⟩⟩
  · obtain ⟨x,y,z,w⟩ := g; obtain ⟨a,b,c,d⟩ := M
    obtain ⟨-, ⟨hx,hy,hz,hw⟩ | ⟨hx,hy,hz,hw⟩⟩ := hg <;> obtain ⟨-, h3, h4⟩ := hM <;>
    simp only [mm] <;> simp only at h3 h4 hx hy hz hw <;>
    have := pk x a _ hx <;> have := pk y c _ hy <;> have := pk x b _ hx <;> have := pk y d _ hy <;>
    have := pk z a _ hz <;> have := pk w c _ hw <;> have := pk z b _ hz <;> have := pk w d _ hw <;>
    constructor <;> omega
  · obtain ⟨x,y,z,w⟩ := g; obtain ⟨a,b,c,d⟩ := M
    obtain ⟨-, ⟨hx,hy,hz,hw⟩ | ⟨hx,hy,hz,hw⟩⟩ := hg <;> obtain ⟨-, h3, h4⟩ := hM <;>
    simp only [mm] <;> simp only at h3 h4 hx hy hz hw <;>
    have := pk' a x _ hx <;> have := pk' b z _ hz <;> have := pk' a y _ hy <;> have := pk' b w _ hw <;>
    have := pk' c x _ hx <;> have := pk' d z _ hz <;> have := pk' c y _ hy <;> have := pk' d w _ hw <;>
    constructor <;> omega

lemma part2_0 (p : ℕ) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
      ((∀ j, j < p → inDelta0 p (repTp0 p j)) ∧ inDelta0 p (repTpInf p) ∧
       (∀ M, inDelta0 p M →
         (∃ g, inGamma0 g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGamma0 g ∧ M = matMul g (repTp0 p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGamma0 g →
         repTp0 p i = matMul g (repTp0 p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGamma0 g → repTp0 p j ≠ matMul g (repTpInf p))) := by
  refine ⟨fun j _ => ⟨by simp [repTp0, md], by simp [repTp0]⟩, ⟨by simp [repTpInf, md], by simp [repTpInf]⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨hdet, hc⟩
    simp only [md] at hdet; simp only at hc
    rcases cover_gen p hp hodd 1 (Or.inl rfl) a b c d hdet with ⟨a', c', ha, hc', h1, h2⟩ | ⟨j, hj, k, l, hk, hl, h1, h2⟩
    · left; refine ⟨_, ⟨h1, ?_⟩, h2⟩
      simp only; have := podd p c' c (by omega) hc'; omega
    · right; refine ⟨j, hj, _, ⟨h1, hc⟩, ?_⟩
      simpa [repTp0] using h2
  · intro i j hi hj g _ h
    exact dis_fin p hodd 1 (Or.inl rfl) i j hi hj g (by simpa [repTp0] using h)
  · intro j _ g _ h
    exact dis_inf p hp.two_le 1 j g (by simpa [repTp0] using h)

lemma part2_u (p : ℕ) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
      ((∀ j, j < p → inDeltaUpper0 p (repTpEven p j)) ∧ inDeltaUpper0 p (repTpInf p) ∧
       (∀ M, inDeltaUpper0 p M →
         (∃ g, inGammaUpper0 g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGammaUpper0 g ∧ M = matMul g (repTpEven p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGammaUpper0 g →
         repTpEven p i = matMul g (repTpEven p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGammaUpper0 g → repTpEven p j ≠ matMul g (repTpInf p))) := by
  refine ⟨fun j _ => ⟨by simp [repTpEven, md], by simp [repTpEven]⟩, ⟨by simp [repTpInf, md], by simp [repTpInf]⟩,
    ?_, ?_, ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨hdet, hb⟩
    simp only [md] at hdet; simp only at hb
    rcases cover_gen p hp hodd 2 (Or.inr rfl) a b c d hdet with ⟨a', c', ha, hc', h1, h2⟩ | ⟨j, hj, k, l, hk, hl, h1, h2⟩
    · left; exact ⟨_, ⟨h1, hb⟩, h2⟩
    · right; refine ⟨j, hj, _, ⟨h1, ?_⟩, by simpa [repTpEven] using h2⟩
      simp only; have := podd p k _ (by omega) hk; have := pmul a (2*j); omega
  · intro i j hi hj g _ h
    exact dis_fin p hodd 2 (Or.inr rfl) i j hi hj g (by simpa [repTpEven] using h)
  · intro j _ g _ h
    exact dis_inf p hp.two_le 2 j g (by simpa [repTpEven] using h)

lemma part2_t (p : ℕ) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
      ((∀ j, j < p → inDeltaTheta p (repTpEven p j)) ∧ inDeltaTheta p (repTpInf p) ∧
       (∀ M, inDeltaTheta p M →
         (∃ g, inGammaTheta g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGammaTheta g ∧ M = matMul g (repTpEven p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGammaTheta g →
         repTpEven p i = matMul g (repTpEven p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGammaTheta g → repTpEven p j ≠ matMul g (repTpInf p))) := by
  refine ⟨fun j _ => ⟨by simp [repTpEven, md], by simp [repTpEven]; omega, by simp [repTpEven]⟩,
    ⟨by simp [repTpInf, md], by simp [repTpInf]; omega, by simp [repTpInf]⟩, ?_, ?_, ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨hdet, h3, h4⟩
    simp only [md] at hdet; simp only at h3 h4
    have := pmul a d; have := pmul b c
    rcases cover_gen p hp hodd 2 (Or.inr rfl) a b c d hdet with ⟨a', c', ha, hc', h1, h2⟩ | ⟨j, hj, k, l, hk, hl, h1, h2⟩
    · left; refine ⟨_, ?_, h2⟩
      rw [theta_iff]; refine ⟨h1, ?_⟩
      simp only
      have := podd p a' a (by omega) ha; have := podd p c' c (by omega) hc'; omega
    · right; refine ⟨j, hj, _, ?_, by simpa [repTpEven] using h2⟩
      rw [theta_iff]; refine ⟨h1, ?_⟩
      simp only
      have := podd p k _ (by omega) hk; have := podd p l _ (by omega) hl
      have := pmul a (2*j); have := pmul c (2*j); omega
  · intro i j hi hj g _ h
    exact dis_fin p hodd 2 (Or.inr rfl) i j hi hj g (by simpa [repTpEven] using h)
  · intro j _ g _ h
    exact dis_inf p hp.two_le 2 j g (by simpa [repTpEven] using h)

lemma conjG_eq (M : Mat) : matConj matGTheta M = matConj matT (matConj matS M) := by
  obtain ⟨a,b,c,d⟩ := M; rw [conjG, conjS, conjT]
  ext <;> dsimp only <;> ring

lemma part2 : (∀ p : Nat, isPrimeNat p → p % 2 = 1 →
      (∀ M, inDelta0 p M ↔ inDeltaUpper0 p (matConj matS M)) ∧
      (∀ M, inDeltaUpper0 p M ↔ inDeltaTheta p (matConj matT M)) ∧
      (∀ M, inDelta0 p M ↔ inDeltaTheta p (matConj matGTheta M)) ∧
      (∀ g M, inGamma0 g → inDelta0 p M → inDelta0 p (matMul g M) ∧ inDelta0 p (matMul M g)) ∧
      (∀ g M, inGammaUpper0 g → inDeltaUpper0 p M →
        inDeltaUpper0 p (matMul g M) ∧ inDeltaUpper0 p (matMul M g)) ∧
      (∀ g M, inGammaTheta g → inDeltaTheta p M →
        inDeltaTheta p (matMul g M) ∧ inDeltaTheta p (matMul M g)) ∧
      ((∀ j, j < p → inDelta0 p (repTp0 p j)) ∧ inDelta0 p (repTpInf p) ∧
       (∀ M, inDelta0 p M →
         (∃ g, inGamma0 g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGamma0 g ∧ M = matMul g (repTp0 p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGamma0 g →
         repTp0 p i = matMul g (repTp0 p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGamma0 g → repTp0 p j ≠ matMul g (repTpInf p))) ∧
      ((∀ j, j < p → inDeltaUpper0 p (repTpEven p j)) ∧ inDeltaUpper0 p (repTpInf p) ∧
       (∀ M, inDeltaUpper0 p M →
         (∃ g, inGammaUpper0 g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGammaUpper0 g ∧ M = matMul g (repTpEven p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGammaUpper0 g →
         repTpEven p i = matMul g (repTpEven p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGammaUpper0 g → repTpEven p j ≠ matMul g (repTpInf p))) ∧
      ((∀ j, j < p → inDeltaTheta p (repTpEven p j)) ∧ inDeltaTheta p (repTpInf p) ∧
       (∀ M, inDeltaTheta p M →
         (∃ g, inGammaTheta g ∧ M = matMul g (repTpInf p)) ∨
         (∃ j, j < p ∧ ∃ g, inGammaTheta g ∧ M = matMul g (repTpEven p j))) ∧
       (∀ i j, i < p → j < p → ∀ g, inGammaTheta g →
         repTpEven p i = matMul g (repTpEven p j) → i = j) ∧
       (∀ j, j < p → ∀ g, inGammaTheta g → repTpEven p j ≠ matMul g (repTpInf p)))) := by
  intro p hp' hodd
  have hp : Nat.Prime p := Nat.prime_def.mpr hp'
  refine ⟨dconj1 p, dconj2 p hodd, fun M => ?_, d0_mul p, du_mul p, dt_mul p,
    part2_0 p hp hodd, part2_u p hp hodd, part2_t p hp hodd⟩
  rw [dconj1, dconj2 p hodd, conjG_eq]

/-! Part 3 -/

lemma e2conj1 (M : Mat) : inDelta0Two M ↔ inDeltaUpper0Two (matConj matS M) := by
  have hd := det_conj matS M detS
  simp only [inDelta0Two, inDeltaUpper0Two, hd]
  obtain ⟨a,b,c,d⟩ := M
  rw [conjS]; simp only; omega

lemma e2conj2 (M : Mat) : inDeltaUpper0Two M ↔ inDeltaThetaTwo (matConj matT M) := by
  have hd := det_conj matT M detT
  simp only [inDeltaUpper0Two, inDeltaThetaTwo, hd]
  obtain ⟨a,b,c,d⟩ := M
  rw [conjT]; simp only [md]
  have := pmul a d; have := pmul b c
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨h1, by omega, by omega, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩; refine ⟨h1, by omega, by omega⟩

lemma e2_0_mul (g M : Mat) (hg : inGamma0 g) (hM : inDelta0Two M) :
    inDelta0Two (matMul g M) ∧ inDelta0Two (matMul M g) := by
  have e1 := det_mul g M; have e2 := det_mul M g
  rw [g0_det g hg, hM.1] at e1 e2
  have hg' := hg.1
  refine ⟨⟨by rw [e1]; ring, ?_⟩, ⟨by rw [e2]; ring, ?_⟩⟩ <;>
  · obtain ⟨x,y,z,w⟩ := g; obtain ⟨a,b,c,d⟩ := M
    obtain ⟨-, h1, h2⟩ := hM; have h3 := hg.2; simp only [inSL2Z, md] at hg'
    simp only [mm]; simp only at h1 h2 h3
    have := pmul x w; have := pmul y z
    have := pk' x a _ h1; have := pk' y c _ h2; have := pk' z a _ h1; have := pk' w c _ h2
    have := pmul a x; have := pmul c x; have := pk' b z _ h3; have := pk' d z _ h3
    constructor <;> omega

lemma e2_u_mul (g M : Mat) (hg : inGammaUpper0 g) (hM : inDeltaUpper0Two M) :
    inDeltaUpper0Two (matMul g M) ∧ inDeltaUpper0Two (matMul M g) := by
  have e1 := det_mul g M; have e2 := det_mul M g
  rw [gu_det g hg, hM.1] at e1 e2
  have hg' := hg.1
  refine ⟨⟨by rw [e1]; ring, ?_⟩, ⟨by rw [e2]; ring, ?_⟩⟩ <;>
  · obtain ⟨x,y,z,w⟩ := g; obtain ⟨a,b,c,d⟩ := M
    obtain ⟨-, h1, h2⟩ := hM; have h3 := hg.2; simp only [inSL2Z, md] at hg'
    simp only [mm]; simp only at h1 h2 h3
    have := pmul x w; have := pmul y z
    have := pk' x b _ h2; have := pk' y d _ h1; have := pk' z b _ h2; have := pk' w d _ h1
    have := pk' a y _ h3; have := pk' c y _ h3; have := pk b w _ h2; have := pmul d w
    constructor <;> omega

lemma e2_t_mul (g M : Mat) (hg : inGammaTheta g) (hM : inDeltaThetaTwo M) :
    inDeltaThetaTwo (matMul g M) ∧ inDeltaThetaTwo (matMul M g) := by
  have e1 := det_mul g M; have e2 := det_mul M g
  rw [gt_det g hg, hM.1] at e1 e2
  refine ⟨⟨by rw [e1]; ring, ?_⟩, ⟨by rw [e2]; ring, ?_⟩⟩
  · obtain ⟨x,y,z,w⟩ := g; obtain ⟨a,b,c,d⟩ := M
    obtain ⟨-, ⟨hx,hy,hz,hw⟩ | ⟨hx,hy,hz,hw⟩⟩ := hg <;> obtain ⟨-, h3, h4, h5⟩ := hM <;>
    simp only [mm] <;> simp only at h3 h4 h5 hx hy hz hw <;>
    have := pk x a _ hx <;> have := pk y c _ hy <;> have := pk x b _ hx <;> have := pk y d _ hy <;>
    have := pk z a _ hz <;> have := pk w c _ hw <;> have := pk z b _ hz <;> have := pk w d _ hw <;>
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · obtain ⟨x,y,z,w⟩ := g; obtain ⟨a,b,c,d⟩ := M
    obtain ⟨-, ⟨hx,hy,hz,hw⟩ | ⟨hx,hy,hz,hw⟩⟩ := hg <;> obtain ⟨-, h3, h4, h5⟩ := hM <;>
    simp only [mm] <;> simp only at h3 h4 h5 hx hy hz hw <;>
    have := pk' a x _ hx <;> have := pk' b z _ hz <;> have := pk' a y _ hy <;> have := pk' b w _ hw <;>
    have := pk' c x _ hx <;> have := pk' d z _ hz <;> have := pk' c y _ hy <;> have := pk' d w _ hw <;>
    refine ⟨?_, ?_, ?_⟩ <;> omega

lemma lower_fact (a b c d k u v : ℤ) (hdet : a*d - b*c = 2) (h1 : a - b*k = 2*u) (h2 : c - d*k = 2*v) :
    matDet (u,b,v,d) = 1 ∧ (a,b,c,d) = matMul (u,b,v,d) (2,0,k,1) := by
  refine ⟨?_, ?_⟩
  · rw [md]; apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by norm_num)
    linear_combination (-d) * h1 + b * h2 + hdet
  · simp only [mm, Prod.mk.injEq]; refine ⟨by linarith, by ring, by linarith, by ring⟩

lemma part3 : ((∀ M, inDelta0Two M ↔ inDeltaUpper0Two (matConj matS M)) ∧
     (∀ M, inDeltaUpper0Two M ↔ inDeltaThetaTwo (matConj matT M)) ∧
     (∀ M, inDelta0Two M ↔ inDeltaThetaTwo (matConj matGTheta M)) ∧
     (∀ g M, inGamma0 g → inDelta0Two M → inDelta0Two (matMul g M) ∧ inDelta0Two (matMul M g)) ∧
     (∀ g M, inGammaUpper0 g → inDeltaUpper0Two M →
       inDeltaUpper0Two (matMul g M) ∧ inDeltaUpper0Two (matMul M g)) ∧
     (∀ g M, inGammaTheta g → inDeltaThetaTwo M →
       inDeltaThetaTwo (matMul g M) ∧ inDeltaThetaTwo (matMul M g)) ∧
     ((∀ b, inDelta0Two (repU2Gamma0 b)) ∧
      (∀ M, inDelta0Two M → ∃ b g, inGamma0 g ∧ M = matMul g (repU2Gamma0 b)) ∧
      (∀ g, inGamma0 g → repU2Gamma0 false ≠ matMul g (repU2Gamma0 true))) ∧
     ((∀ b, inDeltaUpper0Two (repU2GammaUpper0 b)) ∧
      (∀ M, inDeltaUpper0Two M → ∃ b g, inGammaUpper0 g ∧ M = matMul g (repU2GammaUpper0 b)) ∧
      (∀ g, inGammaUpper0 g → repU2GammaUpper0 false ≠ matMul g (repU2GammaUpper0 true))) ∧
     ((∀ b, inDeltaThetaTwo (repU2GammaTheta b)) ∧
      (∀ M, inDeltaThetaTwo M → ∃ b g, inGammaTheta g ∧ M = matMul g (repU2GammaTheta b)) ∧
      (∀ g, inGammaTheta g → repU2GammaTheta false ≠ matMul g (repU2GammaTheta true)))) := by
  refine ⟨e2conj1, e2conj2, fun M => ?_, e2_0_mul, e2_u_mul, e2_t_mul, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩⟩
  · rw [e2conj1, e2conj2, conjG_eq]
  · intro b; cases b <;> norm_num [inDelta0Two, repU2Gamma0, matDet]
  · rintro ⟨a,b,c,d⟩ ⟨hdet, h1, h2⟩
    simp only [md] at hdet; simp only at h1 h2
    have := pmul a d; have := pmul b c
    obtain ⟨l, hl⟩ : ∃ l, d - c*0 = 2*l := ⟨d/2, by omega⟩
    obtain ⟨l', hl'⟩ : ∃ l, d - c*1 = 2*l := ⟨(d-c)/2, by omega⟩
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · obtain ⟨k, hk⟩ : ∃ k, b - a*0 = 2*k := ⟨b/2, by omega⟩
      obtain ⟨e1, e2⟩ := fin_fact 2 (by norm_num) a b c d 0 k l hdet hk hl
      exact ⟨false, _, ⟨e1, h2⟩, by simpa [repU2Gamma0] using e2⟩
    · obtain ⟨k, hk⟩ : ∃ k, b - a*1 = 2*k := ⟨(b-a)/2, by omega⟩
      obtain ⟨e1, e2⟩ := fin_fact 2 (by norm_num) a b c d 1 k l' hdet hk hl'
      exact ⟨true, _, ⟨e1, h2⟩, by simpa [repU2Gamma0] using e2⟩
  · rintro ⟨x,y,z,w⟩ _ h
    simp [repU2Gamma0, mm] at h <;> omega
  · intro b; cases b <;> norm_num [inDeltaUpper0Two, repU2GammaUpper0, matDet]
  · rintro ⟨a,b,c,d⟩ ⟨hdet, h1, h2⟩
    simp only [md] at hdet; simp only at h1 h2
    have := pmul a d; have := pmul b c
    rcases Int.emod_two_eq_zero_or_one c with hc | hc
    · obtain ⟨u, hu⟩ : ∃ u, a - b*0 = 2*u := ⟨a/2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, c - d*0 = 2*v := ⟨c/2, by omega⟩
      obtain ⟨e1, e2⟩ := lower_fact a b c d 0 u v hdet hu hv
      exact ⟨false, _, ⟨e1, h2⟩, by simpa [repU2GammaUpper0] using e2⟩
    · obtain ⟨u, hu⟩ : ∃ u, a - b*(-1) = 2*u := ⟨(a+b)/2, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, c - d*(-1) = 2*v := ⟨(c+d)/2, by omega⟩
      obtain ⟨e1, e2⟩ := lower_fact a b c d (-1) u v hdet hu hv
      exact ⟨true, _, ⟨e1, h2⟩, by simpa [repU2GammaUpper0] using e2⟩
  · rintro ⟨x,y,z,w⟩ _ h
    simp [repU2GammaUpper0, mm] at h <;> omega
  · intro b; cases b <;> norm_num [inDeltaThetaTwo, repU2GammaTheta, matDet]
  · rintro ⟨a,b,c,d⟩ ⟨hdet, h1, h2, h3⟩
    simp only [md] at hdet; simp only at h1 h2 h3
    have := pmul a d; have := pmul b c
    rcases Int.emod_two_eq_zero_or_one a with ha | ha
    · obtain ⟨α, hα⟩ : ∃ α, a = 2*α := ⟨a/2, by omega⟩
      obtain ⟨γ, hγ⟩ : ∃ γ, c = 2*γ := ⟨c/2, by omega⟩
      subst hα hγ
      have hd1 : α*d - b*γ = 1 := by linarith
      refine ⟨false, (α, α + b, γ, γ + d), ?_, ?_⟩
      · rw [theta_iff]; refine ⟨by rw [md]; linear_combination hd1, ?_⟩
        simp only; have := pmul α d; have := pmul b γ; omega
      · simp only [repU2GammaTheta, mm, Bool.false_eq_true, ↓reduceIte]
        ext <;> dsimp only <;> ring
    · obtain ⟨β, hβ⟩ : ∃ β, b = 2*β := ⟨b/2, by omega⟩
      obtain ⟨δ, hδ⟩ : ∃ δ, d = 2*δ := ⟨d/2, by omega⟩
      subst hβ hδ
      have hd1 : a*δ - β*c = 1 := by linarith
      refine ⟨true, (a + β, β, c + δ, δ), ?_, ?_⟩
      · rw [theta_iff]; refine ⟨by rw [md]; linear_combination hd1, ?_⟩
        simp only; have := pmul a δ; have := pmul β c; omega
      · simp only [repU2GammaTheta, mm, Bool.false_eq_true, ↓reduceIte]
        ext <;> dsimp only <;> ring
  · rintro ⟨x,y,z,w⟩ _ h
    simp [repU2GammaTheta, mm] at h <;> omega

/-! Parts 4-6: abstract Hecke machinery -/

def nsm {V : Type} (z : V) (a : V → V → V) : ℕ → V → V
  | 0, _ => z
  | n+1, x => a (nsm z a n x) x

def mkACM (V : Type) (z : V) (a : V → V → V) (h1 : ∀ x y w, a (a x y) w = a x (a y w))
    (h2 : ∀ x y, a x y = a y x) (h3 : ∀ x, a z x = x) : AddCommMonoid V where
  add := a
  zero := z
  add_assoc := h1
  zero_add := h3
  add_zero := fun x => by
    change a x z = x
    rw [h2]; exact h3 x
  add_comm := h2
  nsmul := nsm z a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

structure GD (G : Mat → Prop) : Prop where
  det1 : ∀ g, G g → matDet g = 1
  mul : ∀ A B, G A → G B → G (matMul A B)
  adj : ∀ A, G A → G (matAdj A)

structure HD (G D : Mat → Prop) (n : ℕ) (R : ℕ → Mat) : Prop where
  mem : ∀ k < n, D (R k)
  cover : ∀ M, D M → ∃ m < n, ∃ γ, G γ ∧ M = matMul γ (R m)
  disj : ∀ k < n, ∀ l < n, ∀ γ, G γ → R k = matMul γ (R l) → k = l
  pos : ∀ M, D M → 0 < matDet M
  rmul : ∀ g M, G g → D M → D (matMul M g)

lemma left_cancel (γ A B : Mat) (h : matDet γ = 1) (e : A = matMul γ B) : matMul (matAdj γ) A = B := by
  rw [e, ← mul_assoc', adj_mul_self γ h, id_mul']

lemma right_cancel (g A B : Mat) (h : matDet g = 1) (e : matMul A g = matMul B g) : A = B := by
  have := congrArg (fun M => matMul M (matAdj g)) e
  simp only [mul_assoc', mul_adj_self g h, mul_id'] at this
  exact this

lemma conj_mul_right (h M : Mat) (hh : matDet h = 1) :
    matMul (matConj (matAdj h) M) (matAdj h) = matMul (matAdj h) M := by
  simp only [matConj, adj_adj, mul_assoc']
  rw [mul_adj_self h hh, mul_id']

lemma mkHD (G D : Mat → Prop) (hG : GD G) (p : ℕ) (rep : ℕ → Mat) (rinf : Mat)
    (h1 : ∀ j, j < p → D (rep j)) (h2 : D rinf)
    (h3 : ∀ M, D M → (∃ g, G g ∧ M = matMul g rinf) ∨ (∃ j, j < p ∧ ∃ g, G g ∧ M = matMul g (rep j)))
    (h4 : ∀ i j, i < p → j < p → ∀ g, G g → rep i = matMul g (rep j) → i = j)
    (h5 : ∀ j, j < p → ∀ g, G g → rep j ≠ matMul g rinf)
    (hpos : ∀ M, D M → 0 < matDet M) (hr : ∀ g M, G g → D M → D (matMul M g)) :
    HD G D (p+1) (fun k => if k < p then rep k else rinf) where
  mem k hk := by
    by_cases h : k < p
    · simp only [h, if_true]; exact h1 k h
    · simp only [h, if_false]; exact h2
  cover M hM := by
    rcases h3 M hM with ⟨g, hg, e⟩ | ⟨j, hj, g, hg, e⟩
    · exact ⟨p, by omega, g, hg, by simpa using e⟩
    · exact ⟨j, by omega, g, hg, by simpa [hj] using e⟩
  disj k hk l hl γ hγ e := by
    by_cases hk' : k < p <;> by_cases hl' : l < p <;> simp only [hk', hl', if_true, if_false] at e
    · exact h4 k l hk' hl' γ hγ e
    · exact absurd e (h5 k hk' γ hγ)
    · exact absurd (left_cancel γ _ _ (hG.det1 γ hγ) e).symm (h5 l hl' _ (hG.adj γ hγ))
    · omega
  pos := hpos
  rmul := hr

lemma mkHD2 (G D : Mat → Prop) (hG : GD G) (r : Bool → Mat)
    (h1 : ∀ b, D (r b))
    (h3 : ∀ M, D M → ∃ b g, G g ∧ M = matMul g (r b))
    (h4 : ∀ g, G g → r false ≠ matMul g (r true))
    (hpos : ∀ M, D M → 0 < matDet M) (hr : ∀ g M, G g → D M → D (matMul M g)) :
    HD G D 2 (fun k => r (decide (k = 1))) where
  mem k _ := h1 _
  cover M hM := by
    obtain ⟨b, g, hg, e⟩ := h3 M hM
    cases b
    · exact ⟨0, by omega, g, hg, by simpa using e⟩
    · exact ⟨1, by omega, g, hg, by simpa using e⟩
  disj k hk l hl γ hγ e := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · rfl
    · exact absurd e (h4 γ hγ)
    · exact absurd (left_cancel γ _ _ (hG.det1 γ hγ) e).symm (h4 _ (hG.adj γ hγ))
    · rfl
  pos := hpos
  rmul := hr

section Sums

variable {V : Type} [AddCommMonoid V] (act : V → Mat → V)
  (hmul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
  (hadd : ∀ f g A, 0 < matDet A → act (f + g) A = act f A + act g A)
  (hzero : ∀ A, 0 < matDet A → act 0 A = 0)

include hadd hzero in
lemma act_sum (A : Mat) (hA : 0 < matDet A) (n : ℕ) (F : ℕ → V) :
    act (∑ k ∈ Finset.range n, F k) A = ∑ k ∈ Finset.range n, act (F k) A := by
  induction n with
  | zero => simp [hzero A hA]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd _ _ _ hA, ih]

omit [AddCommMonoid V] in
lemma sumNat_eq' (z : V) (a : V → V → V) (n : ℕ) (F : ℕ → V) :
    sumNat z a (n+1) F = a (sumNat z a n F) (F n) := rfl

lemma sumNat_eq (n : ℕ) (F : ℕ → V) : sumNat (0:V) (· + ·) n F = ∑ k ∈ Finset.range n, F k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumNat_eq', ih, Finset.sum_range_succ]

omit [AddCommMonoid V] in
lemma reindex {W : Type} [AddCommMonoid W] (n : ℕ) (F G : ℕ → W) (σ : ℕ → ℕ) (hσ : ∀ k < n, σ k < n)
    (hinj : ∀ k < n, ∀ l < n, σ k = σ l → k = l) (h : ∀ k < n, F k = G (σ k)) :
    ∑ k ∈ Finset.range n, F k = ∑ k ∈ Finset.range n, G k := by
  have hinj' : Set.InjOn σ ↑(Finset.range n) := by
    intro k hk l hl e
    exact hinj k (by simpa using hk) l (by simpa using hl) e
  have himg : (Finset.range n).image σ = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨k, hk, rfl⟩ := hx
      exact hσ k hk
    · rw [Finset.card_image_of_injOn hinj']
  conv_rhs => rw [← himg]
  rw [Finset.sum_image hinj']
  exact Finset.sum_congr rfl (fun k hk => h k (by simpa using hk))

include hmul in
lemma sys_eq (G : Mat → Prop) (hG : GD G) (n : ℕ) (R Q : ℕ → Mat)
    (hRpos : ∀ k < n, 0 < matDet (R k))
    (hQ : ∀ k < n, ∃ m < n, ∃ γ, G γ ∧ Q k = matMul γ (R m))
    (hQd : ∀ k < n, ∀ l < n, ∀ γ, G γ → Q k = matMul γ (Q l) → k = l)
    (X : Mat) (hX : 0 < matDet X) (f : V) (hf : ∀ g, G g → act f g = f) :
    ∑ k ∈ Finset.range n, act f (matMul (Q k) X) = ∑ k ∈ Finset.range n, act f (matMul (R k) X) := by
  have hQ' : ∀ k, ∃ m, ∃ γ, k < n → (m < n ∧ G γ ∧ Q k = matMul γ (R m)) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨m, hm, γ, hγ, e⟩ := hQ k hk
      exact ⟨m, γ, fun _ => ⟨hm, hγ, e⟩⟩
    · exact ⟨0, matId, fun h => absurd h hk⟩
  choose σ γ hσ using hQ'
  apply reindex n _ _ σ (fun k hk => (hσ k hk).1)
  · intro k hk l hl e
    obtain ⟨-, hγk, ek⟩ := hσ k hk
    obtain ⟨-, hγl, el⟩ := hσ l hl
    apply hQd k hk l hl (matMul (γ k) (matAdj (γ l))) (hG.mul _ _ hγk (hG.adj _ hγl))
    rw [mul_assoc', left_cancel _ _ _ (hG.det1 _ hγl) el, ek, e]
  · intro k hk
    obtain ⟨hm, hγk, ek⟩ := hσ k hk
    rw [ek, mul_assoc', ← hmul f _ _ (by rw [hG.det1 _ hγk]; norm_num)
      (by rw [det_mul]; exact mul_pos (hRpos _ hm) hX), hf _ hγk]

include hmul hadd hzero in
lemma inv_lemma (G D : Mat → Prop) (hG : GD G) (n : ℕ) (R : ℕ → Mat) (hH : HD G D n R)
    (f : V) (hf : ∀ g, G g → act f g = f) (g : Mat) (hg : G g) :
    act (∑ k ∈ Finset.range n, act f (R k)) g = ∑ k ∈ Finset.range n, act f (R k) := by
  have hg1 := hG.det1 g hg
  rw [act_sum act hadd hzero g (by rw [hg1]; norm_num)]
  have e1 : ∀ k ∈ Finset.range n, act (act f (R k)) g = act f (matMul (matMul (R k) g) matId) := by
    intro k hk
    rw [mul_id', hmul _ _ _ (hH.pos _ (hH.mem k (by simpa using hk))) (by rw [hg1]; norm_num)]
  have e2 : ∀ k ∈ Finset.range n, act f (R k) = act f (matMul (R k) matId) := by
    intro k _; rw [mul_id']
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  apply sys_eq act hmul G hG n R (fun k => matMul (R k) g) (fun k hk => hH.pos _ (hH.mem k hk))
  · intro k hk
    exact hH.cover _ (hH.rmul g _ hg (hH.mem k hk))
  · intro k hk l hl γ hγ e
    apply hH.disj k hk l hl γ hγ
    apply right_cancel g _ _ hg1
    rw [e, mul_assoc']
  · norm_num [matDet, matId]
  · exact hf

include hmul hadd hzero in
lemma intertwine (G1 D1 G2 D2 : Mat → Prop) (hG1 : GD G1) (n : ℕ) (R R' : ℕ → Mat)
    (hH1 : HD G1 D1 n R) (hH2 : HD G2 D2 n R') (h : Mat) (hh : matDet h = 1)
    (hGc : ∀ γ, G1 γ ↔ G2 (matConj h γ)) (hDc : ∀ M, D1 M ↔ D2 (matConj h M))
    (f : V) (hf : ∀ g, G1 g → act f g = f) :
    ∑ k ∈ Finset.range n, act (act f (matAdj h)) (R' k) =
      act (∑ k ∈ Finset.range n, act f (R k)) (matAdj h) := by
  have hh' : matDet (matAdj h) = 1 := by rw [det_adj, hh]
  rw [act_sum act hadd hzero _ (by rw [hh']; norm_num)]
  have e1 : ∀ k ∈ Finset.range n, act (act f (matAdj h)) (R' k) =
      act f (matMul (matConj (matAdj h) (R' k)) (matAdj h)) := by
    intro k hk
    rw [conj_mul_right h _ hh, hmul _ _ _ (by rw [hh']; norm_num) (hH2.pos _ (hH2.mem k (by simpa using hk)))]
  have e2 : ∀ k ∈ Finset.range n, act (act f (R k)) (matAdj h) = act f (matMul (R k) (matAdj h)) := by
    intro k hk
    rw [hmul _ _ _ (hH1.pos _ (hH1.mem k (by simpa using hk))) (by rw [hh']; norm_num)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  apply sys_eq act hmul G1 hG1 n R _ (fun k hk => hH1.pos _ (hH1.mem k hk))
  · intro k hk
    apply hH1.cover
    rw [hDc, conj_conj_adj h _ hh]
    exact hH2.mem k hk
  · intro k hk l hl γ hγ e
    apply hH2.disj k hk l hl (matConj h γ) ((hGc γ).mp hγ)
    have := congrArg (matConj h) e
    rwa [conj_mul h _ _ hh, conj_conj_adj h _ hh, conj_conj_adj h _ hh] at this
  · rw [hh']; norm_num
  · exact hf

omit [AddCommMonoid V] in
include hmul in
lemma transport (G1 G2 : Mat → Prop) (hG2 : ∀ g, G2 g → matDet g = 1) (h : Mat) (hh : matDet h = 1)
    (hGc : ∀ γ, G1 γ ↔ G2 (matConj h γ))
    (f : V) (hf : ∀ g, G1 g → act f g = f) :
    ∀ g, G2 g → act (act f (matAdj h)) g = act f (matAdj h) := by
  intro g hg
  have hh' : matDet (matAdj h) = 1 := by rw [det_adj, hh]
  have hc : G1 (matConj (matAdj h) g) := by rw [hGc, conj_conj_adj h _ hh]; exact hg
  have hc1 : matDet (matConj (matAdj h) g) = 1 := by rw [det_conj _ _ hh', hG2 g hg]
  rw [hmul _ _ _ (by rw [hh']; norm_num) (by rw [hG2 g hg]; norm_num), ← conj_mul_right h _ hh,
    ← hmul _ _ _ (by rw [hc1]; norm_num) (by rw [hh']; norm_num), hf _ hc]

end Sums

section Hk

variable {V : Type} [AddCommMonoid V] (act : V → Mat → V)
  (hmul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
  (hadd : ∀ f g A, 0 < matDet A → act (f + g) A = act f A + act g A)
  (hzero : ∀ A, 0 < matDet A → act 0 A = 0)

def repE (e : ℤ) (p : ℕ) (j : ℕ) : Mat := (1, e*(j:ℤ), 0, (p:ℤ))

def HE (e : ℤ) (p : ℕ) (f : V) : V :=
  ∑ j ∈ Finset.range p, act f (repE e p j) + act f (repTpInf p)

lemma tp0_eq (p : ℕ) (f : V) : heckeTp0 (0:V) (· + ·) act p f = HE act 1 p f := by
  simp only [heckeTp0, HE, sumNat_eq]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [repTp0, repE]

lemma tpE_eq (p : ℕ) (f : V) : heckeTpEven (0:V) (· + ·) act p f = HE act 2 p f := by
  simp only [heckeTpEven, HE, sumNat_eq]
  rfl

lemma HE_R (e : ℤ) (p : ℕ) (f : V) : HE act e p f =
    ∑ k ∈ Finset.range (p+1), act f (if k < p then repE e p k else repTpInf p) := by
  rw [HE, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [if_pos (by simpa using hk)]
  · simp

lemma detE (e : ℤ) (p j : ℕ) : matDet (repE e p j) = p := by simp [repE, md]
lemma detInf (p : ℕ) : matDet (repTpInf p) = p := by simp [repTpInf, md]

include hadd hzero hmul in
lemma HE_HE (e : ℤ) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (f : V) :
    HE act e p (HE act e q f) =
      ∑ i ∈ Finset.range p, (∑ j ∈ Finset.range q, act f (matMul (repE e q j) (repE e p i)) +
        act f (matMul (repTpInf q) (repE e p i))) +
      (∑ j ∈ Finset.range q, act f (matMul (repE e q j) (repTpInf p)) +
        act f (matMul (repTpInf q) (repTpInf p))) := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have key : ∀ A, 0 < matDet A → act (HE act e q f) A =
      ∑ j ∈ Finset.range q, act f (matMul (repE e q j) A) + act f (matMul (repTpInf q) A) := by
    intro A hA
    rw [HE, hadd _ _ _ hA, act_sum act hadd hzero _ hA, hmul _ _ _ (by rw [detInf]; exact hq') hA]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hmul _ _ _ (by rw [detE]; exact hq') hA)
  rw [HE, key _ (by rw [detInf]; exact hp')]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => key _ (by rw [detE]; exact hp'))

lemma pr1 (e : ℤ) (p q i j : ℕ) :
    matMul (repE e q j) (repE e p i) = (1, e*((i + j*p : ℕ):ℤ), 0, ((p*q : ℕ):ℤ)) := by
  simp only [repE, mm]; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> push_cast <;> ring
lemma pr2 (e : ℤ) (p q i : ℕ) :
    matMul (repTpInf q) (repE e p i) = ((q:ℤ), e*((q*i : ℕ):ℤ), 0, (p:ℤ)) := by
  simp only [repE, repTpInf, mm]; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> push_cast <;> ring
lemma pr3 (e : ℤ) (p q j : ℕ) :
    matMul (repE e q j) (repTpInf p) = ((p:ℤ), e*(j:ℤ), 0, (q:ℤ)) := by
  simp only [repE, repTpInf, mm]; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> push_cast <;> ring
lemma pr4 (p q : ℕ) :
    matMul (repTpInf q) (repTpInf p) = (((p*q : ℕ):ℤ), 0, 0, 1) := by
  simp only [repTpInf, mm]; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> push_cast <;> ring

omit [AddCommMonoid V] in
lemma dsum {W : Type} [AddCommMonoid W] (P : ℕ) (F : ℕ → W) (Q : ℕ) :
    ∑ j ∈ Finset.range Q, ∑ i ∈ Finset.range P, F (i + j*P) = ∑ m ∈ Finset.range (Q*P), F m := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [Nat.add_comm])

omit [AddCommMonoid V] in
lemma modsum {W : Type} [AddCommMonoid W] (m n : ℕ) (hc : Nat.Coprime n m) (G : ℤ → W)
    (hper : ∀ x t : ℤ, G (x + n*t) = G x) :
    ∑ j ∈ Finset.range n, G ((m*j : ℕ) : ℤ) = ∑ j ∈ Finset.range n, G (j : ℤ) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  apply reindex n _ _ (fun j => (m*j) % n) (fun k _ => Nat.mod_lt _ hn)
  · intro k hk l hl e
    have : k ≡ l [MOD n] := Nat.ModEq.cancel_left_of_coprime hc e
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this
  · intro k _
    have h := Nat.mod_add_div (m*k) n
    have := hper (((m*k) % n : ℕ) : ℤ) (((m*k) / n : ℕ) : ℤ)
    rw [← this]
    congr 1
    exact_mod_cast h.symm

omit [AddCommMonoid V] in
include hmul in
lemma per_lemma (e : ℤ) (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (f : V)
    (hf : ∀ t : ℤ, act f (1, e*t, 0, 1) = f) (x t : ℤ) :
    act f ((p:ℤ), e*(x + q*t), 0, (q:ℤ)) = act f ((p:ℤ), e*x, 0, (q:ℤ)) := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have e1 : ((p:ℤ), e*(x + q*t), (0:ℤ), (q:ℤ)) = matMul (1, e*t, 0, 1) ((p:ℤ), e*x, 0, (q:ℤ)) := by
    simp only [mm, Prod.mk.injEq]; refine ⟨by ring, by ring, by ring, by ring⟩
  rw [e1, ← hmul _ _ _ (by simp [md]) (by simp [md]; positivity), hf]

include hmul hadd hzero in
lemma comm_gen (e : ℤ) (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (f : V)
    (hf : ∀ t : ℤ, act f (1, e*t, 0, 1) = f) :
    HE act e p (HE act e q f) = HE act e q (HE act e p f) := by
  rw [HE_HE act hmul hadd hzero e p q hp.pos hq.pos, HE_HE act hmul hadd hzero e q p hq.pos hp.pos]
  simp only [pr1, pr2, pr3, pr4, Finset.sum_add_distrib]
  rw [Nat.mul_comm q p]
  have hA : ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range q,
        act f (1, e*((i + j*p : ℕ):ℤ), 0, ((p*q : ℕ):ℤ)) =
      ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range p,
        act f (1, e*((j + i*q : ℕ):ℤ), 0, ((p*q : ℕ):ℤ)) := by
    rw [Finset.sum_comm, dsum p (fun m => act f (1, e*((m : ℕ):ℤ), 0, ((p*q : ℕ):ℤ))) q]
    rw [Finset.sum_comm (s := Finset.range q),
      dsum q (fun m => act f (1, e*((m : ℕ):ℤ), 0, ((p*q : ℕ):ℤ))) p, Nat.mul_comm]
  have hB : ∑ i ∈ Finset.range p, act f ((q:ℤ), e*((q*i : ℕ):ℤ), 0, (p:ℤ)) =
      ∑ i ∈ Finset.range p, act f ((q:ℤ), e*(i:ℤ), 0, (p:ℤ)) :=
    modsum q p ((Nat.coprime_primes hp hq).mpr hne) (fun x => act f ((q:ℤ), e*x, 0, (p:ℤ)))
      (fun x t => per_lemma act hmul e q p hq.pos hp.pos f hf x t)
  have hC : ∑ j ∈ Finset.range q, act f ((p:ℤ), e*((p*j : ℕ):ℤ), 0, (q:ℤ)) =
      ∑ j ∈ Finset.range q, act f ((p:ℤ), e*(j:ℤ), 0, (q:ℤ)) :=
    modsum p q ((Nat.coprime_primes hq hp).mpr (Ne.symm hne)) (fun x => act f ((p:ℤ), e*x, 0, (q:ℤ)))
      (fun x t => per_lemma act hmul e p q hp.pos hq.pos f hf x t)
  rw [hA, hB, hC]
  abel

end Hk

lemma gd0 : GD inGamma0 := ⟨g0_det, g0_mul, g0_adj⟩
lemma gdu : GD inGammaUpper0 := ⟨gu_det, gu_mul, gu_adj⟩
lemma gdt : GD inGammaTheta := ⟨gt_det, gt_mul, gt_adj⟩

lemma rep0E (p j : ℕ) : repTp0 p j = repE 1 p j := by simp [repTp0, repE]
lemma repEvE (p j : ℕ) : repTpEven p j = repE 2 p j := rfl

lemma hdT0 (p : ℕ) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    HD inGamma0 (inDelta0 p) (p+1) (fun k => if k < p then repE 1 p k else repTpInf p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := part2_0 p hp hodd
  simp only [rep0E] at h1 h3 h4 h5
  exact mkHD _ _ gd0 p (repE 1 p) (repTpInf p) h1 h2 h3 h4 h5
    (fun M hM => by rw [hM.1]; exact_mod_cast hp.pos) (fun g M hg hM => (d0_mul p g M hg hM).2)

lemma hdTU (p : ℕ) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    HD inGammaUpper0 (inDeltaUpper0 p) (p+1) (fun k => if k < p then repE 2 p k else repTpInf p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := part2_u p hp hodd
  exact mkHD _ _ gdu p (repE 2 p) (repTpInf p) h1 h2 h3 h4 h5
    (fun M hM => by rw [hM.1]; exact_mod_cast hp.pos) (fun g M hg hM => (du_mul p g M hg hM).2)

lemma hdTT (p : ℕ) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    HD inGammaTheta (inDeltaTheta p) (p+1) (fun k => if k < p then repE 2 p k else repTpInf p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := part2_t p hp hodd
  exact mkHD _ _ gdt p (repE 2 p) (repTpInf p) h1 h2 h3 h4 h5
    (fun M hM => by rw [hM.1]; exact_mod_cast hp.pos) (fun g M hg hM => (dt_mul p g M hg hM).2)

lemma hdU0 : HD inGamma0 inDelta0Two 2 (fun k => repU2Gamma0 (decide (k = 1))) := by
  obtain ⟨-, -, -, m0, -, -, ⟨r1, r2, r3⟩, -, -⟩ := part3
  exact mkHD2 _ _ gd0 _ r1 r2 r3 (fun M hM => by rw [hM.1]; norm_num) (fun g M hg hM => (m0 g M hg hM).2)

lemma hdUU : HD inGammaUpper0 inDeltaUpper0Two 2 (fun k => repU2GammaUpper0 (decide (k = 1))) := by
  obtain ⟨-, -, -, -, m0, -, -, ⟨r1, r2, r3⟩, -⟩ := part3
  exact mkHD2 _ _ gdu _ r1 r2 r3 (fun M hM => by rw [hM.1]; norm_num) (fun g M hg hM => (m0 g M hg hM).2)

lemma hdUT : HD inGammaTheta inDeltaThetaTwo 2 (fun k => repU2GammaTheta (decide (k = 1))) := by
  obtain ⟨-, -, -, -, -, m0, -, -, ⟨r1, r2, r3⟩⟩ := part3
  exact mkHD2 _ _ gdt _ r1 r2 r3 (fun M hM => by rw [hM.1]; norm_num) (fun g M hg hM => (m0 g M hg hM).2)

lemma e2conj3 (M : Mat) : inDelta0Two M ↔ inDeltaThetaTwo (matConj matGTheta M) := by
  rw [e2conj1, e2conj2, conjG_eq]

section Fin
variable {V : Type} [AddCommMonoid V] (act : V → Mat → V)

lemma u0_eq (f : V) : heckeU20 (· + ·) act f =
    ∑ k ∈ Finset.range 2, act f (repU2Gamma0 (decide (k = 1))) := by
  simp [heckeU20, Finset.sum_range_succ]
lemma uU_eq (f : V) : heckeU2Upper0 (· + ·) act f =
    ∑ k ∈ Finset.range 2, act f (repU2GammaUpper0 (decide (k = 1))) := by
  simp [heckeU2Upper0, Finset.sum_range_succ]
lemma uT_eq (f : V) : heckeU2Theta (· + ·) act f =
    ∑ k ∈ Finset.range 2, act f (repU2GammaTheta (decide (k = 1))) := by
  simp [heckeU2Theta, Finset.sum_range_succ]

lemma unit0 (t : ℤ) : inGamma0 (1, 1*t, 0, 1) := ⟨by simp [inSL2Z, md], by simp⟩
lemma unitU (t : ℤ) : inGammaUpper0 (1, 2*t, 0, 1) := ⟨by simp [inSL2Z, md], by simp⟩
lemma unitT (t : ℤ) : inGammaTheta (1, 2*t, 0, 1) := ⟨by simp [inSL2Z, md], Or.inl ⟨by simp, by simp, by simp, by simp⟩⟩

lemma part456
  (hmul : ∀ f A B, 0 < matDet A → 0 < matDet B → act (act f A) B = act f (matMul A B))
  (hadd : ∀ f g A, 0 < matDet A → act (f + g) A = act f A + act g A)
  (hzero : ∀ A, 0 < matDet A → act 0 A = 0) :
      -- Part 4: Invariance preservation for T_p (odd prime p) and U_2
      ((∀ p, isPrimeNat p → p % 2 = 1 →
         (∀ f, (∀ g, inGamma0 g → act f g = f) →
           ∀ g, inGamma0 g → act (heckeTp0 (0:V) (· + ·) act p f) g = heckeTp0 (0:V) (· + ·) act p f) ∧
         (∀ f, (∀ g, inGammaUpper0 g → act f g = f) →
           ∀ g, inGammaUpper0 g →
             act (heckeTpEven (0:V) (· + ·) act p f) g = heckeTpEven (0:V) (· + ·) act p f) ∧
         (∀ f, (∀ g, inGammaTheta g → act f g = f) →
           ∀ g, inGammaTheta g →
             act (heckeTpEven (0:V) (· + ·) act p f) g = heckeTpEven (0:V) (· + ·) act p f)) ∧
       (∀ f, (∀ g, inGamma0 g → act f g = f) →
         ∀ g, inGamma0 g → act (heckeU20 (· + ·) act f) g = heckeU20 (· + ·) act f) ∧
       (∀ f, (∀ g, inGammaUpper0 g → act f g = f) →
         ∀ g, inGammaUpper0 g → act (heckeU2Upper0 (· + ·) act f) g = heckeU2Upper0 (· + ·) act f) ∧
       (∀ f, (∀ g, inGammaTheta g → act f g = f) →
         ∀ g, inGammaTheta g → act (heckeU2Theta (· + ·) act f) g = heckeU2Theta (· + ·) act f)) ∧
      -- Part 5: Conjugation isomorphisms strictly intertwining T_p and U_2
      ((∀ f, (∀ g, inGamma0 g → act f g = f) →
         (∀ g, inGammaUpper0 g → act (act f (matAdj matS)) g = act f (matAdj matS)) ∧
         (∀ g, inGammaTheta g → act (act f (matAdj matGTheta)) g = act f (matAdj matGTheta)) ∧
         (∀ p, isPrimeNat p → p % 2 = 1 →
           heckeTpEven (0:V) (· + ·) act p (act f (matAdj matS)) =
             act (heckeTp0 (0:V) (· + ·) act p f) (matAdj matS) ∧
           heckeTpEven (0:V) (· + ·) act p (act f (matAdj matGTheta)) =
             act (heckeTp0 (0:V) (· + ·) act p f) (matAdj matGTheta)) ∧
         heckeU2Upper0 (· + ·) act (act f (matAdj matS)) =
           act (heckeU20 (· + ·) act f) (matAdj matS) ∧
         heckeU2Theta (· + ·) act (act f (matAdj matGTheta)) =
           act (heckeU20 (· + ·) act f) (matAdj matGTheta)) ∧
       (∀ f, (∀ g, inGammaUpper0 g → act f g = f) →
         (∀ g, inGammaTheta g → act (act f (matAdj matT)) g = act f (matAdj matT)) ∧
         (∀ p, isPrimeNat p → p % 2 = 1 →
           heckeTpEven (0:V) (· + ·) act p (act f (matAdj matT)) =
             act (heckeTpEven (0:V) (· + ·) act p f) (matAdj matT)) ∧
         heckeU2Theta (· + ·) act (act f (matAdj matT)) =
           act (heckeU2Upper0 (· + ·) act f) (matAdj matT))) ∧
      -- Part 6: Commutativity of T_p and T_q for all distinct odd primes p, q
      (∀ p q, isPrimeNat p → p % 2 = 1 → isPrimeNat q → q % 2 = 1 → p ≠ q →
        (∀ f, (∀ g, inGamma0 g → act f g = f) →
          heckeTp0 (0:V) (· + ·) act p (heckeTp0 (0:V) (· + ·) act q f) =
            heckeTp0 (0:V) (· + ·) act q (heckeTp0 (0:V) (· + ·) act p f)) ∧
        (∀ f, (∀ g, inGammaUpper0 g → act f g = f) →
          heckeTpEven (0:V) (· + ·) act p (heckeTpEven (0:V) (· + ·) act q f) =
            heckeTpEven (0:V) (· + ·) act q (heckeTpEven (0:V) (· + ·) act p f)) ∧
        (∀ f, (∀ g, inGammaTheta g → act f g = f) →
          heckeTpEven (0:V) (· + ·) act p (heckeTpEven (0:V) (· + ·) act q f) =
            heckeTpEven (0:V) (· + ·) act q (heckeTpEven (0:V) (· + ·) act p f))) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p hp' hodd
    have hp : Nat.Prime p := Nat.prime_def.mpr hp'
    refine ⟨fun f hf g hg => ?_, fun f hf g hg => ?_, fun f hf g hg => ?_⟩
    · rw [tp0_eq, HE_R]
      exact inv_lemma act hmul hadd hzero _ _ gd0 _ _ (hdT0 p hp hodd) f hf g hg
    · rw [tpE_eq, HE_R]
      exact inv_lemma act hmul hadd hzero _ _ gdu _ _ (hdTU p hp hodd) f hf g hg
    · rw [tpE_eq, HE_R]
      exact inv_lemma act hmul hadd hzero _ _ gdt _ _ (hdTT p hp hodd) f hf g hg
  · intro f hf g hg
    rw [u0_eq]
    exact inv_lemma act hmul hadd hzero _ _ gd0 _ _ hdU0 f hf g hg
  · intro f hf g hg
    rw [uU_eq]
    exact inv_lemma act hmul hadd hzero _ _ gdu _ _ hdUU f hf g hg
  · intro f hf g hg
    rw [uT_eq]
    exact inv_lemma act hmul hadd hzero _ _ gdt _ _ hdUT f hf g hg
  · intro f hf
    refine ⟨transport act hmul _ _ gu_det matS detS conj1 f hf,
      transport act hmul _ _ gt_det matGTheta detG conj3 f hf, ?_, ?_, ?_⟩
    · intro p hp' hodd
      have hp : Nat.Prime p := Nat.prime_def.mpr hp'
      constructor
      · rw [tpE_eq, tp0_eq, HE_R, HE_R]
        exact intertwine act hmul hadd hzero _ _ _ _ gd0 _ _ _ (hdT0 p hp hodd) (hdTU p hp hodd)
          matS detS conj1 (dconj1 p) f hf
      · rw [tpE_eq, tp0_eq, HE_R, HE_R]
        exact intertwine act hmul hadd hzero _ _ _ _ gd0 _ _ _ (hdT0 p hp hodd) (hdTT p hp hodd)
          matGTheta detG conj3 (dconj3 p hodd) f hf
    · rw [uU_eq, u0_eq]
      exact intertwine act hmul hadd hzero _ _ _ _ gd0 _ _ _ hdU0 hdUU matS detS conj1 e2conj1 f hf
    · rw [uT_eq, u0_eq]
      exact intertwine act hmul hadd hzero _ _ _ _ gd0 _ _ _ hdU0 hdUT matGTheta detG conj3 e2conj3 f hf
  · intro f hf
    refine ⟨transport act hmul _ _ gt_det matT detT conj2 f hf, ?_, ?_⟩
    · intro p hp' hodd
      have hp : Nat.Prime p := Nat.prime_def.mpr hp'
      rw [tpE_eq, tpE_eq, HE_R, HE_R]
      exact intertwine act hmul hadd hzero _ _ _ _ gdu _ _ _ (hdTU p hp hodd) (hdTT p hp hodd)
        matT detT conj2 (dconj2 p hodd) f hf
    · rw [uT_eq, uU_eq]
      exact intertwine act hmul hadd hzero _ _ _ _ gdu _ _ _ hdUU hdUT matT detT conj2 e2conj2 f hf
  · intro p q hp' _ hq' _ hne
    have hp : Nat.Prime p := Nat.prime_def.mpr hp'
    have hq : Nat.Prime q := Nat.prime_def.mpr hq'
    refine ⟨fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · simp only [tp0_eq]
      exact comm_gen act hmul hadd hzero 1 p q hp hq hne f (fun t => hf _ (unit0 t))
    · simp only [tpE_eq]
      exact comm_gen act hmul hadd hzero 2 p q hp hq hne f (fun t => hf _ (unitU t))
    · simp only [tpE_eq]
      exact comm_gen act hmul hadd hzero 2 p q hp hq hne f (fun t => hf _ (unitT t))

end Fin

end OMA.X197w7B

theorem OMA.solution : type_of% @OMA.S_mo_430101.main := by
  refine ⟨OMA.X197w7B.part1, OMA.X197w7B.part2, OMA.X197w7B.part3, ?_⟩
  intro V vzero vadd act h1 h2 h3 hmul hadd hzero
  letI : AddCommMonoid V := OMA.X197w7B.mkACM V vzero vadd h1 h2 h3
  exact OMA.X197w7B.part456 act hmul hadd hzero
