import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1

/-!
Proof of the local four by v by three augmented tangent surjectivity
hypothesis using explicit integer exterior witnesses and blockwise
rational left inverses.
-/

namespace TriadFourLocal

/-- An integer left inverse up to a nonzero scalar forces any complex
solution of the homogeneous linear system to vanish. -/
private theorem vec_eq_zero_of_int_left_inv {n : ℕ}
    (A B : Fin n → Fin n → ℤ) (d : ℤ) (hd : (d : ℂ) ≠ 0)
    (hBA : ∀ i j : Fin n, (∑ k : Fin n, B i k * A k j) = if i = j then d else 0)
    (v : Fin n → ℂ)
    (hv : ∀ i : Fin n, (∑ j : Fin n, (A i j : ℂ) * v j) = 0) :
    ∀ i : Fin n, v i = 0 := by
  intro i
  have h1 : (∑ k : Fin n, (B i k : ℂ) * (∑ j : Fin n, (A k j : ℂ) * v j)) = 0 := by
    simp [hv]
  have h2 : (∑ k : Fin n, (B i k : ℂ) * (∑ j : Fin n, (A k j : ℂ) * v j)) = (d : ℂ) * v i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ k : Fin n, (B i k : ℂ) * ((A k j : ℂ) * v j)) =
          (if i = j then (d : ℂ) else 0) * v j := by
      intro j
      have hcast : (∑ k : Fin n, (B i k : ℂ) * (A k j : ℂ)) = if i = j then (d : ℂ) else 0 := by
        have h := congrArg (Int.cast (R := ℂ)) (hBA i j)
        push_cast at h
        simpa [apply_ite] using h
      calc
        (∑ k : Fin n, (B i k : ℂ) * ((A k j : ℂ) * v j))
            = (∑ k : Fin n, (B i k : ℂ) * (A k j : ℂ)) * v j := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro k _
                ring
        _ = (if i = j then (d : ℂ) else 0) * v j := by rw [hcast]
    simp_rw [hinner]
    simp
  rw [h2] at h1
  exact (mul_eq_zero.mp h1).resolve_left hd

def baseX : Fin 4 → Fin 4 → ℤ :=
![
  ![0, 1, 0, 1],
  ![2, 2, 1, 0],
  ![2, 2, 2, 0],
  ![0, 1, 0, 2]
]

def baseY : Fin 4 → Fin 4 → ℤ :=
![
  ![2, 2, 0, 0],
  ![1, 2, 1, 1],
  ![0, 1, 1, 1],
  ![1, 0, 2, 2]
]

private def basePair : Fin 12 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

private def baseCoeff (k : Fin 3) (s t : Fin 4) : ℤ :=
  match k with
  | 0 => (t.val : ℤ) * (s.val : ℤ) ^ 2 - (s.val : ℤ) * (t.val : ℤ) ^ 2
  | 1 => (t.val : ℤ) ^ 2 - (s.val : ℤ) ^ 2
  | 2 => (s.val : ℤ) - (t.val : ℤ)

private def baseA (r c : Fin 12) : ℤ :=
  let b : Fin 4 := ⟨r.val / 3, by omega⟩
  let k : Fin 3 := ⟨r.val % 3, by omega⟩
  let st := basePair c
  baseX b st.1 * baseY b st.2 * baseCoeff k st.1 st.2

private def baseB : Fin 12 → Fin 12 → ℤ :=
![
  ![2, 6, 18, -6, -12, -24, 6, 12, 24, 0, 0, 0],
  ![-9, -15, -33, 10, 12, 24, -10, -18, -42, 6, 12, 24],
  ![3, 5, 11, -2, -4, -8, 4, 8, 16, -2, -4, -8],
  ![2, 6, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![3, 9, 27, 0, 0, 0, 0, 0, 0, -6, -18, -54],
  ![-7, -9, -15, 0, 0, 0, 0, 0, 0, 6, 12, 24],
  ![0, 0, 0, -8, -12, -12, 8, 12, 12, 0, 0, 0],
  ![-18, -18, -18, 12, 0, 0, -6, 0, 0, 12, 18, 18],
  ![0, 0, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0],
  ![-2, -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-3, -3, -3, 0, 0, 0, 0, 0, 0, 3, 3, 3]
]

private theorem base_left_inv :
    ∀ i j : Fin 12, (∑ k : Fin 12, baseB i k * baseA k j) = if i = j then 24 else 0 := by
  decide

theorem base_block_zero (H : Fin 4 → Fin 4 → Fin 3 → ℂ)
    (hdiag : ∀ s k, H s s k = 0)
    (hrow : ∀ s t, H s t 0 + (s.val : ℂ) * H s t 1 + (s.val : ℂ) ^ 2 * H s t 2 = 0)
    (hcol : ∀ s t, H s t 0 + (t.val : ℂ) * H s t 1 + (t.val : ℂ) ^ 2 * H s t 2 = 0)
    (hext : ∀ b : Fin 4, ∀ k : Fin 3,
      (∑ s : Fin 4, ∑ t : Fin 4, ((baseX b s : ℂ) * (baseY b t : ℂ)) * H s t k) = 0) :
    ∀ s t k, H s t k = 0 := by
  have hinj : Function.Injective (fun s : Fin 4 => (s.val : ℂ)) :=
    fun a b h => Fin.ext (Nat.cast_injective h)
  obtain ⟨E, hE⟩ := CriticalThreeQuotient.normal_entries
    (fun s : Fin 4 => (s.val : ℂ)) (fun s : Fin 4 => (s.val : ℂ) ^ 2) hinj
    (fun s t => H s t 0) (fun s t => H s t 1) (fun s t => H s t 2)
    (fun s => ⟨hdiag s 0, hdiag s 1, hdiag s 2⟩) hrow hcol
  let v : Fin 12 → ℂ := fun c => E (basePair c).1 (basePair c).2
  have hv : ∀ r : Fin 12, (∑ c : Fin 12, (baseA r c : ℂ) * v c) = 0 := by
    intro r
    let b : Fin 4 := ⟨r.val / 3, by omega⟩
    let k : Fin 3 := ⟨r.val % 3, by omega⟩
    have hEq := hext b k
    have hcoeff : ∀ (k' : Fin 3) (s t : Fin 4), H s t k' = (baseCoeff k' s t : ℂ) * E s t := by
      intro k' s t
      fin_cases k'
      · simpa [baseCoeff] using (hE s t).1
      · simpa [baseCoeff] using (hE s t).2.1
      · simpa [baseCoeff] using (hE s t).2.2
    have hsum : (∑ c : Fin 12, (baseA r c : ℂ) * v c) =
        ∑ s : Fin 4, ∑ t : Fin 4, ((baseX b s : ℂ) * (baseY b t : ℂ)) * H s t k := by
      simp_rw [hcoeff k]
      change (∑ c : Fin 12, ((baseX b (basePair c).1 * baseY b (basePair c).2 *
        baseCoeff k (basePair c).1 (basePair c).2 : ℤ) : ℂ) * E (basePair c).1 (basePair c).2) = _
      push_cast
      rw [Fin.sum_univ_four]
      simp_rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero, basePair,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
      have hdiagC : ∀ (k' : Fin 3) (s : Fin 4), (baseCoeff k' s s : ℂ) = 0 := fun k' s => by
        fin_cases k' <;> simp [baseCoeff]
      simp only [hdiagC k, zero_mul, mul_zero, add_zero, zero_add]
      ring
    rw [hsum, hEq]
  have hv0 := vec_eq_zero_of_int_left_inv baseA baseB 24 (by norm_num) base_left_inv v hv
  intro s t k
  by_cases hst : s = t
  · subst hst
    exact hdiag s k
  · have hE0 : E s t = 0 := by
      fin_cases s <;> fin_cases t
      · exact (hst rfl).elim
      · exact hv0 0
      · exact hv0 1
      · exact hv0 2
      · exact hv0 3
      · exact (hst rfl).elim
      · exact hv0 4
      · exact hv0 5
      · exact hv0 6
      · exact hv0 7
      · exact (hst rfl).elim
      · exact hv0 8
      · exact hv0 9
      · exact hv0 10
      · exact hv0 11
      · exact (hst rfl).elim
    fin_cases k
    · simpa [hE0] using (hE s t).1
    · simpa [hE0] using (hE s t).2.1
    · simpa [hE0] using (hE s t).2.2

def armX : Fin 8 → Fin 4 → ℤ :=
![
  ![1, 1, 1, 1],
  ![1, 1, 0, 0],
  ![1, 1, 0, 0],
  ![0, 1, 1, 1],
  ![1, 0, 1, 0],
  ![0, 1, 1, 0],
  ![0, 1, 1, 0],
  ![1, 0, 0, 1]
]

def armY : Fin 8 → Fin 3 → ℤ :=
![
  ![1, 0, 0],
  ![1, 1, 1],
  ![0, 1, 1],
  ![1, 1, 1],
  ![0, 0, 1],
  ![0, 1, 1],
  ![1, 1, 0],
  ![0, 0, 1]
]

private def armA (r c : Fin 24) : ℤ :=
  let a : Fin 8 := ⟨r.val / 3, by omega⟩
  let s : Fin 4 := ⟨c.val / 6, by omega⟩
  let l : Fin 3 := ⟨(c.val % 6) / 2, by omega⟩
  let w : ℕ := c.val % 2
  match r.val % 3 with
  | 0 => armX a s * armY a l * (if w = 0 then -(s.val : ℤ) else -((s.val : ℤ) ^ 2))
  | 1 => if w = 0 then armX a s * armY a l else 0
  | _ => if w = 1 then armX a s * armY a l else 0

private def armB : Fin 24 → Fin 24 → ℤ :=
![
  ![-1, -3, -9, 9, 9, 9, -9, -9, -9, 1, 3, 9, 0, 0, 0, -1, -3, -9, 0, 0, 0, 0, 0, 0],
  ![1, 3, 9, -3, -3, -3, 3, 3, 3, -1, -3, -9, 0, 0, 0, 1, 3, 9, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 9, 6, 0, 0, 0, 0, -9, -18, -36, 3, 6, 12, 0, 0, 0, 4, 12, 36],
  ![0, 0, 0, 0, 0, 0, -3, 0, 6, 0, 0, 0, 3, 6, 12, -3, -6, -12, 0, 0, 0, -2, -6, -18],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18, 36, 0, 0, 0, 0, 0, 0, -4, -12, -36],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -6, -12, 0, 0, 0, 0, 0, 0, 2, 6, 18],
  ![1, 3, 9, -9, -3, -9, 9, 3, 9, -1, -3, -9, 0, 0, 0, 1, 3, 9, 0, 0, 0, 0, 0, 0],
  ![-1, -3, -9, 3, 3, 9, -3, -3, -9, 1, 3, 9, 0, 0, 0, -1, -3, -9, 0, 0, 0, 0, 0, 0],
  ![8, 24, 72, 0, -24, -72, -9, 24, 72, 1, 3, 9, -9, -27, -81, -19, -30, -36, 15, 21, 15, 9, 27, 81],
  ![-2, -6, -18, 0, 6, 18, 3, -6, -18, -1, -3, -9, 3, 9, 27, 7, 12, 18, -3, -3, 3, -3, -9, -27],
  ![-8, -24, -72, 0, 24, 72, 0, -24, -72, -1, -3, -9, 9, 27, 81, 16, 24, 24, -15, -21, -15, -9, -27, -81],
  ![2, 6, 18, 0, -6, -18, 0, 6, 18, 1, 3, 9, -3, -9, -27, -4, -6, -6, 3, 3, -3, 3, 9, 27],
  ![-9, -27, -81, 9, 27, 81, -9, -27, -81, 0, 0, 0, 0, 15, 45, 15, 15, 15, -15, -15, -15, -5, -15, -45],
  ![3, 9, 27, -3, -9, -27, 3, 9, 27, 0, 0, 0, 0, -3, -9, -3, -3, -3, 3, 3, 3, 1, 3, 9],
  ![0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 9, 12, 36, 3, 12, 12, 0, 0, 0, -4, -12, -36],
  ![0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, -3, -6, -18, -3, -6, -6, 0, 0, 0, 2, 6, 18],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -12, -36, 0, 0, 0, 0, 0, 0, 4, 12, 36],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 18, 0, 0, 0, 0, 0, 0, -2, -6, -18],
  ![9, 33, 81, -9, -33, -81, 9, 33, 81, 0, 0, 0, 0, -15, -45, -15, -15, -15, 15, 15, 15, 5, 15, 45],
  ![-3, -9, -21, 3, 9, 21, -3, -9, -21, 0, 0, 0, 0, 3, 9, 3, 3, 3, -3, -3, -3, -1, -3, -9],
  ![-1, -9, -9, 9, 9, 9, -9, -9, -9, 1, 9, 9, 9, 18, 36, -1, -9, -9, 0, 0, 0, -4, -18, -36],
  ![1, 3, 3, -3, -3, -3, 3, 3, 3, -1, -3, -3, -3, -6, -12, 1, 3, 3, 0, 0, 0, 2, 6, 12],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, -18, -36, 0, 0, 0, 0, 0, 0, 4, 18, 36],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 12, 0, 0, 0, 0, 0, 0, -2, -6, -12]
]

private theorem arm_left_inv :
    ∀ i j : Fin 24, (∑ k : Fin 24, armB i k * armA k j) = if i = j then 6 else 0 := by
  decide

theorem arm_block_zero (H : Fin 4 → Fin 3 → Fin 3 → ℂ)
    (hrow : ∀ s l, H s l 0 + (s.val : ℂ) * H s l 1 + (s.val : ℂ) ^ 2 * H s l 2 = 0)
    (hext : ∀ a : Fin 8, ∀ k : Fin 3,
      (∑ s : Fin 4, ∑ l : Fin 3, ((armX a s : ℂ) * (armY a l : ℂ)) * H s l k) = 0) :
    ∀ s l k, H s l k = 0 := by
  let e24 : ((Fin 4 × Fin 3) × Fin 2) ≃ Fin 24 :=
    { toFun := fun p => ⟨6 * p.1.1.val + 2 * p.1.2.val + p.2.val, by omega⟩
      invFun := fun c => ((⟨c.val / 6, by omega⟩, ⟨(c.val % 6) / 2, by omega⟩), ⟨c.val % 2, by omega⟩)
      left_inv := by
        rintro ⟨⟨s, l⟩, w⟩
        ext <;> dsimp <;> omega
      right_inv := by
        intro c
        ext
        dsimp
        omega }
  let v : Fin 24 → ℂ := fun c =>
    let s : Fin 4 := ⟨c.val / 6, by omega⟩
    let l : Fin 3 := ⟨(c.val % 6) / 2, by omega⟩
    if c.val % 2 = 0 then H s l 1 else H s l 2
  have hv_e : ∀ (s : Fin 4) (l : Fin 3),
      v (e24 ((s, l), 0)) = H s l 1 ∧ v (e24 ((s, l), 1)) = H s l 2 := by
    intro s l
    have hs0 : (⟨(6 * s.val + 2 * l.val + 0) / 6, by omega⟩ : Fin 4) = s := by ext; dsimp; omega
    have hl0 : (⟨((6 * s.val + 2 * l.val + 0) % 6) / 2, by omega⟩ : Fin 3) = l := by ext; dsimp; omega
    have hs1 : (⟨(6 * s.val + 2 * l.val + 1) / 6, by omega⟩ : Fin 4) = s := by ext; dsimp; omega
    have hl1 : (⟨((6 * s.val + 2 * l.val + 1) % 6) / 2, by omega⟩ : Fin 3) = l := by ext; dsimp; omega
    have hm0 : (6 * s.val + 2 * l.val + 0) % 2 = 0 := by omega
    have hm1 : (6 * s.val + 2 * l.val + 1) % 2 ≠ 0 := by omega
    constructor
    · dsimp only [v, e24, Equiv.coe_fn_mk, Fin.val_zero]
      rw [if_pos hm0, hs0, hl0]
    · dsimp only [v, e24, Equiv.coe_fn_mk, Fin.val_one]
      rw [if_neg hm1, hs1, hl1]
  have hv : ∀ r : Fin 24, (∑ c : Fin 24, (armA r c : ℂ) * v c) = 0 := by
    intro r
    let a : Fin 8 := ⟨r.val / 3, by omega⟩
    have h0 : ∀ s l, H s l 0 = -((s.val : ℂ) * H s l 1 + (s.val : ℂ) ^ 2 * H s l 2) := by
      intro s l
      linear_combination hrow s l
    have hmod : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
    have hstep : ∀ (s : Fin 4) (l : Fin 3),
        (⟨(6 * s.val + 2 * l.val + 0) / 6, by omega⟩ : Fin 4) = s ∧
        (⟨((6 * s.val + 2 * l.val + 0) % 6) / 2, by omega⟩ : Fin 3) = l ∧
        (⟨(6 * s.val + 2 * l.val + 1) / 6, by omega⟩ : Fin 4) = s ∧
        (⟨((6 * s.val + 2 * l.val + 1) % 6) / 2, by omega⟩ : Fin 3) = l ∧
        (6 * s.val + 2 * l.val + 0) % 2 = 0 ∧
        (6 * s.val + 2 * l.val + 1) % 2 = 1 := by
      intro s l
      refine ⟨by ext; dsimp; omega, by ext; dsimp; omega, by ext; dsimp; omega,
        by ext; dsimp; omega, by omega, by omega⟩
    rcases hmod with hm | hm | hm
    · rw [← e24.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hEq := hext a 0
      rw [← hEq]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro l _
      rw [Fin.sum_univ_two, (hv_e s l).1, (hv_e s l).2, h0 s l]
      obtain ⟨hs0, hl0, hs1, hl1, hm0, hm1⟩ := hstep s l
      dsimp only [armA, e24, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
      rw [hm, hm0, hm1, hs0, hl0, hs1, hl1,
        show (6 * s.val + 2 * l.val + 0) / 6 = s.val by omega,
        show (6 * s.val + 2 * l.val + 1) / 6 = s.val by omega]
      dsimp only [a]
      simp only [ite_true, one_ne_zero, ite_false]
      push_cast
      ring
    · rw [← e24.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hEq := hext a 1
      rw [← hEq]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro l _
      rw [Fin.sum_univ_two, (hv_e s l).1, (hv_e s l).2]
      obtain ⟨hs0, hl0, _, _, hm0, hm1⟩ := hstep s l
      dsimp only [armA, e24, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
      rw [hm, hm0, hm1, hs0, hl0]
      dsimp only [a]
      simp only [ite_true, one_ne_zero, ite_false]
      push_cast
      ring
    · rw [← e24.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hEq := hext a 2
      rw [← hEq]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro l _
      rw [Fin.sum_univ_two, (hv_e s l).1, (hv_e s l).2]
      obtain ⟨_, _, hs1, hl1, hm0, hm1⟩ := hstep s l
      dsimp only [armA, e24, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
      rw [hm, hm0, hm1, hs1, hl1]
      dsimp only [a]
      simp only [ite_true, zero_ne_one, ite_false]
      push_cast
      ring
  have hv0 := vec_eq_zero_of_int_left_inv armA armB 6 (by norm_num) arm_left_inv v hv
  have h12 : ∀ s : Fin 4, ∀ l : Fin 3, H s l 1 = 0 ∧ H s l 2 = 0 := by
    intro s l
    exact ⟨(hv_e s l).1.symm.trans (hv0 (e24 ((s, l), 0))),
      (hv_e s l).2.symm.trans (hv0 (e24 ((s, l), 1)))⟩
  intro s l k
  fin_cases k
  · have h := hrow s l
    rw [(h12 s l).1, (h12 s l).2] at h
    simpa using h
  · exact (h12 s l).1
  · exact (h12 s l).2

def remX : Fin 3 → Fin 4 → ℤ :=
  ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]

theorem rem_block_zero (H : Fin 4 → Fin 3 → ℂ)
    (hrow : ∀ s : Fin 4, H s 0 + (s.val : ℂ) * H s 1 + (s.val : ℂ) ^ 2 * H s 2 = 0)
    (hext : ∀ c : Fin 3, ∀ k : Fin 3,
      (∑ s : Fin 4, (remX c s : ℂ) * H s k) = 0) :
    ∀ s k, H s k = 0 := by
  have e01 : H 0 1 + H 3 1 = 0 := by simpa [remX, Fin.sum_univ_four] using hext 0 1
  have e11 : H 1 1 + H 3 1 = 0 := by simpa [remX, Fin.sum_univ_four] using hext 1 1
  have e21 : H 2 1 + H 3 1 = 0 := by simpa [remX, Fin.sum_univ_four] using hext 2 1
  have e02 : H 0 2 + H 3 2 = 0 := by simpa [remX, Fin.sum_univ_four] using hext 0 2
  have e12 : H 1 2 + H 3 2 = 0 := by simpa [remX, Fin.sum_univ_four] using hext 1 2
  have e22 : H 2 2 + H 3 2 = 0 := by simpa [remX, Fin.sum_univ_four] using hext 2 2
  have e00 : H 0 0 + H 3 0 = 0 := by simpa [remX, Fin.sum_univ_four] using hext 0 0
  have e10 : H 1 0 + H 3 0 = 0 := by simpa [remX, Fin.sum_univ_four] using hext 1 0
  have r0 : H 0 0 = 0 := by simpa using hrow 0
  have r1 : H 1 0 + H 1 1 + H 1 2 = 0 := by simpa using hrow 1
  have r2 : H 2 0 + 2 * H 2 1 + 4 * H 2 2 = 0 := by
    have h := hrow 2
    norm_num at h
    exact h
  have r3 : H 3 0 + 3 * H 3 1 + 9 * H 3 2 = 0 := by
    have h := hrow 3
    norm_num at h
    exact h
  have h32 : H 3 2 = 0 := by
    linear_combination (3 * (r3 - e10 + r1 - e11 - e12) - 2 * (r3 - e00 + r0)) / 6
  have h31 : H 3 1 = 0 := by
    linear_combination (r3 - e00 + r0 - 9 * h32) / 3
  have h01 : H 0 1 = 0 := by linear_combination e01 - h31
  have h02 : H 0 2 = 0 := by linear_combination e02 - h32
  have h10 : H 1 0 = 0 := by linear_combination r1 - (e11 - h31) - (e12 - h32)
  have h11 : H 1 1 = 0 := by linear_combination e11 - h31
  have h12 : H 1 2 = 0 := by linear_combination e12 - h32
  have h20 : H 2 0 = 0 := by linear_combination r2 - 2 * (e21 - h31) - 4 * (e22 - h32)
  have h21 : H 2 1 = 0 := by linear_combination e21 - h31
  have h22 : H 2 2 = 0 := by linear_combination e22 - h32
  have h30 : H 3 0 = 0 := by linear_combination e00 - r0
  intro s k
  fin_cases s <;> fin_cases k
  · exact r0
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22
  · exact h30
  · exact h31
  · exact h32

end TriadFourLocal

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1.H1 := by
  classical
  intro v r hv hr hbud
  let e := v - 4
  let q := e / 3
  let rem := e % 3
  let J := Fin 4 ⊕ ((Fin q × Fin 3) ⊕ Fin rem)
  have hcardJ : Fintype.card J = v := by
    simp only [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let ej : J ≃ Fin v := Fintype.equivFinOfCardEq hcardJ
  let Q := Fin 4 ⊕ ((Fin q × Fin 8) ⊕ (Fin rem × Fin 3))
  have hroom : Fintype.card Q ≤ r - 4 := by
    simp only [Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  let eqv : Q ⊕ Fin (r - 4 - Fintype.card Q) ≃ Fin (r - 4) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega)
  let x (t : Fin 4) (i : Fin 4) : ℂ := if t = i then 1 else 0
  let y (t : Fin 4) (j : J) : ℂ := if Sum.inl t = j then 1 else 0
  let z (t : Fin 4) (k : Fin 3) : ℂ :=
    match k with
    | 0 => 1
    | 1 => (t.val : ℂ)
    | 2 => (t.val : ℂ) ^ 2
  let X (p : Q) (i : Fin 4) : ℂ :=
    match p with
    | .inl b => (TriadFourLocal.baseX b i : ℂ)
    | .inr (.inl (_, a)) => (TriadFourLocal.armX a i : ℂ)
    | .inr (.inr (_, c)) => (TriadFourLocal.remX c i : ℂ)
  let Y (p : Q) (j : J) : ℂ :=
    match p, j with
    | .inl b, .inl t => (TriadFourLocal.baseY b t : ℂ)
    | .inr (.inl (g, a)), .inr (.inl (g', l)) => if g = g' then (TriadFourLocal.armY a l : ℂ) else 0
    | .inr (.inr (m, _)), .inr (.inr m') => if m = m' then 1 else 0
    | _, _ => 0
  let xp (p : Fin (r - 4)) (i : Fin 4) : ℂ := (eqv.symm p).elim X 0 i
  let yp (p : Fin (r - 4)) (j : J) : ℂ := (eqv.symm p).elim Y 0 j
  have hspan : ∀ T : Fin 4 → J → Fin 3 → ℂ,
      ∃ u : Fin 4 → Fin 4 → ℂ, ∃ v' : Fin 4 → J → ℂ,
      ∃ w : Fin 4 → Fin 3 → ℂ, ∃ w' : Fin (r - 4) → Fin 3 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i * (y t j * z t k) + x t i * (v' t j * z t k) + x t i * (y t j * w t k))) +
          ∑ t, xp t i * (yp t j * w' t k) := by
    refine HigherPencil.augmented_span_of_annihilator x y z xp yp ?_
    intro H xvar yvar zvar exterior
    have hdiag : ∀ s : Fin 4, ∀ k : Fin 3, H s (.inl s) k = 0 := by
      intro s k
      simpa [J, x, y, mul_ite, ite_mul] using zvar s k
    have hrow : ∀ s : Fin 4, ∀ j : J,
        H s j 0 + (s.val : ℂ) * H s j 1 + (s.val : ℂ) ^ 2 * H s j 2 = 0 := by
      intro s j
      simpa [x, z, Fin.sum_univ_three, ite_mul, Finset.sum_add_distrib, add_assoc] using yvar s j
    have hcol : ∀ s t : Fin 4,
        H s (.inl t) 0 + (t.val : ℂ) * H s (.inl t) 1 + (t.val : ℂ) ^ 2 * H s (.inl t) 2 = 0 := by
      intro s t
      simpa [J, y, z, Fin.sum_univ_three, ite_mul, Finset.sum_add_distrib, add_assoc] using xvar t s
    have hsampled : ∀ p : Q, ∀ k : Fin 3, (∑ i : Fin 4, ∑ j : J, (X p i * Y p j) * H i j k) = 0 := by
      intro p k
      simpa only [xp, yp, Equiv.symm_apply_apply, Sum.elim_inl] using exterior (eqv (.inl p)) k
    have hbase : ∀ s t : Fin 4, ∀ k : Fin 3, H s (.inl t) k = 0 := by
      refine TriadFourLocal.base_block_zero (fun s t k => H s (.inl t) k) hdiag
        (fun s t => hrow s (.inl t)) hcol ?_
      intro b k
      have h := hsampled (.inl b) k
      simpa [J, X, Y, Fintype.sum_sum_type] using h
    have harm : ∀ g : Fin q, ∀ s : Fin 4, ∀ l : Fin 3, ∀ k : Fin 3,
        H s (.inr (.inl (g, l))) k = 0 := by
      intro g
      refine TriadFourLocal.arm_block_zero (fun s l k => H s (.inr (.inl (g, l))) k)
        (fun s l => hrow s (.inr (.inl (g, l)))) ?_
      intro a k
      have h := hsampled (.inr (.inl (g, a))) k
      simpa [J, X, Y, Fintype.sum_sum_type, Fintype.sum_prod_type] using h
    have hrem : ∀ m : Fin rem, ∀ s : Fin 4, ∀ k : Fin 3,
        H s (.inr (.inr m)) k = 0 := by
      intro m
      refine TriadFourLocal.rem_block_zero (fun s k => H s (.inr (.inr m)) k)
        (fun s => hrow s (.inr (.inr m))) ?_
      intro c k
      have h := hsampled (.inr (.inr (m, c))) k
      simpa [J, X, Y, Fintype.sum_sum_type] using h
    funext s j k
    rcases j with t | (⟨g, l⟩ | m)
    · exact hbase s t k
    · exact harm g s l k
    · exact hrem m s k
  refine ⟨x, fun t j => y t (ej.symm j), z, xp, fun p j => yp p (ej.symm j), ?_⟩
  intro T
  obtain ⟨u, v', w, w', hit⟩ := hspan (fun i j k => T i (ej j) k)
  refine ⟨u, fun t j => v' t (ej.symm j), w, w', ?_⟩
  intro i j k
  simpa only [Equiv.apply_symm_apply] using hit i (ej.symm j) k
