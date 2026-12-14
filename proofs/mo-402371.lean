import OMAStatements.S_mo_402371
import Mathlib
-- Credit: @pankajarm

namespace OMA.X402371

theorem sg_even (m : ℤ) : (if m % 2 = 0 then (1:ℤ) else -1) = if Even m then 1 else -1 := by
  simp [Int.even_iff]

theorem sg_sq (m : ℤ) : (if m % 2 = 0 then (1:ℤ) else -1) * (if m % 2 = 0 then (1:ℤ) else -1) = 1 := by
  split_ifs <;> norm_num

theorem sg_par2 (j k : ℤ) :
    (if k % 2 = 0 then (1:ℤ) else -1) * (if ((j - 1) * (k - 1)) % 2 = 0 then (1:ℤ) else -1)
      = -(if (j * k) % 2 = 0 then (1:ℤ) else -1) * (if j % 2 = 0 then (1:ℤ) else -1) := by
  simp only [sg_even]
  by_cases hj : Even j <;> by_cases hk : Even k <;>
    simp [Int.even_mul, Int.even_sub, hj, hk, parity_simps]

theorem sg_sub1 (j : ℤ) :
    (if (j - 1) % 2 = 0 then (1:ℤ) else -1) = -(if j % 2 = 0 then (1:ℤ) else -1) := by
  simp only [sg_even]
  by_cases hj : Even j <;> simp [Int.even_sub, hj, parity_simps]

theorem sg_sub2 (j : ℤ) :
    (if (j - 2) % 2 = 0 then (1:ℤ) else -1) = (if j % 2 = 0 then (1:ℤ) else -1) := by
  simp only [sg_even]
  by_cases hj : Even j <;> simp [Int.even_sub, hj, parity_simps]

theorem sg_add2 (j : ℤ) :
    (if (j + 2) % 2 = 0 then (1:ℤ) else -1) = (if j % 2 = 0 then (1:ℤ) else -1) := by
  simp only [sg_even]
  by_cases hj : Even j <;> simp [Int.even_add, hj, parity_simps]

theorem sg_mul_sub2 (j k : ℤ) :
    (if ((j - 2) * (k - 2)) % 2 = 0 then (1:ℤ) else -1) = (if (j * k) % 2 = 0 then (1:ℤ) else -1) := by
  simp only [sg_even]
  by_cases hj : Even j <;> by_cases hk : Even k <;>
    simp [Int.even_mul, Int.even_sub, hj, hk, parity_simps]

theorem sg_mul_add2 (j k : ℤ) :
    (if ((j + 2) * (k + 2)) % 2 = 0 then (1:ℤ) else -1) = (if (j * k) % 2 = 0 then (1:ℤ) else -1) := by
  simp only [sg_even]
  by_cases hj : Even j <;> by_cases hk : Even k <;>
    simp [Int.even_mul, Int.even_add, hj, hk, parity_simps]

theorem sg_smul_eq_zero {A : Type} [AddCommGroup A] (m : ℤ) (a : A)
    (h : (if m % 2 = 0 then (1:ℤ) else -1) • a = 0) : a = 0 := by
  split_ifs at h <;> simpa using h

theorem allf {C : ℤ → Type} (P : ∀ k, C k → Prop) (f : ℤ → ℤ) (hf : ∀ k, ∃ k0, f k0 = k)
    (h : ∀ k0 (y : C (f k0)), P (f k0) y) : ∀ k y, P k y := by
  intro k y
  obtain ⟨k0, hk0⟩ := hf k
  subst hk0
  exact h k0 y

theorem lin1 (f : ℤ × ℤ → ℤ) (hf : ∀ p₁ p₂ : ℤ × ℤ, f (p₁.1 + p₂.1, p₁.2 + p₂.2) = f p₁ + f p₂)
    (a b : ℤ) : f (a, b) = a * f (1, 0) + b * f (0, 1) := by
  let g : ℤ × ℤ →+ ℤ := AddMonoidHom.mk' f (fun p₁ p₂ => hf p₁ p₂)
  have e : ((a, b) : ℤ × ℤ) = a • ((1:ℤ), (0:ℤ)) + b • ((0:ℤ), (1:ℤ)) := by ext <;> simp
  have := congrArg g e
  simp only [map_add, map_zsmul, smul_eq_mul] at this
  exact this

end OMA.X402371

open OMA.X402371 in
theorem OMA.solution : type_of% @OMA.S_mo_402371.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ τ hτ ε hε
    refine ⟨?_, ?_, ?_⟩
    · intro M₁ M₂ _ _ B₁ B₂ hs₁ hs₂ hn₁ hn₂ Bsum
      refine ⟨?_, ?_⟩
      · intro p q
        show B₁ q.1 p.1 + B₂ q.2 p.2 = ε • τ (B₁ p.1 q.1 + B₂ p.2 q.2)
        rw [hs₁, hs₂, map_add, smul_add]
      · intro p hp
        have h1 := hn₁ p.1 (fun y => by simpa [Bsum] using hp (y, 0))
        have h2 := hn₂ p.2 (fun y => by simpa [Bsum] using hp (0, y))
        ext <;> simp [h1, h2]
    · intro M _ B hn Bdiff Δ
      refine ⟨?_, ?_⟩
      · intro p q hp hq
        simp only [Bdiff, Δ] at *
        rw [hp, hq, sub_self]
      · intro p hp
        simp only [Bdiff, Δ] at *
        have : p.1 - p.2 = 0 := hn _ (fun y => by
          have := hp (y, y) rfl
          simpa [map_sub, sub_eq_zero] using this)
        exact sub_eq_zero.mp this
    · intro M _ H L
      refine ⟨?_, ?_, ?_⟩
      · intro p q
        simp only [H, map_add, map_zsmul, hτ, smul_add, smul_smul, hε, one_smul]
        abel
      · intro p q hp hq
        simp only [H, L] at *
        simp [hp, hq]
      · intro p hp
        simp only [H, L] at *
        ext y
        have := hp (y, 0) rfl
        simpa using this
  · intro A _ τ hτ n ε hε C _ d B L sgn hd hdd hB hsym hch hnd hL1 hL2 hL3 C' d' B' L'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k hjk x
      simp only [d', AddMonoidHom.neg_apply, neg_eq_zero]
      exact hd _ _ (by omega) x
    · intro j k l x
      simp [d', hdd]
    · intro j k hjk x y
      simp only [B', AddMonoidHom.smul_apply]
      rw [hB _ _ (by omega) x y, smul_zero]
    · intro j k x y
      simp only [B', AddMonoidHom.smul_apply]
      rw [hsym, map_zsmul, smul_smul, smul_smul]
      congr 1
      have := sg_par2 j k
      simp only [sgn]
      linear_combination ε * this
    · intro j k x y
      have h := hch (j - 1) (k - 1) x y
      simp only [B', d', AddMonoidHom.smul_apply, AddMonoidHom.neg_apply, map_neg, smul_neg,
        smul_smul] at h ⊢
      have e1 : sgn j * sgn j = 1 := sg_sq j
      have e2 : sgn (j - 1) = -sgn j := sg_sub1 j
      rw [e1, one_smul, e2]
      rw [e2] at h
      rw [neg_smul, neg_neg]
      have h' : B (j - 1 - 1) (k - 1) (d (j - 1) (j - 1 - 1) x) y
          = sgn j • B (j - 1) (k - 1 - 1) x (d (k - 1) (k - 1 - 1) y) := by
        rw [neg_smul] at h
        exact (add_neg_eq_zero.mp h)
      rw [h', smul_smul, e1, one_smul, add_neg_cancel]
    · intro j x hx
      apply hnd (j - 1) x
      refine allf (fun m y => B (j - 1) m x y = 0) (fun k => k - 1) (fun k => ⟨k + 1, by ring⟩) ?_
      intro k0 y
      have := hx k0 y
      simp only [B', AddMonoidHom.smul_apply] at this
      exact sg_smul_eq_zero j _ this
    · intro j k x hx
      simp only [L', d', AddMonoidHom.neg_apply] at *
      have := hL1 _ (k - 1) _ hx
      apply hL3
      intro k' y hy
      rw [map_neg, AddMonoidHom.neg_apply, hL2 _ _ _ _ this hy, neg_zero]
    · intro j k x y hx hy
      simp only [B', AddMonoidHom.smul_apply]
      rw [hL2 _ _ x y hx hy, smul_zero]
    · intro j x hx
      apply hL3 (j - 1) x
      refine allf (fun m y => L m y → B (j - 1) m x y = 0) (fun k => k - 1)
        (fun k => ⟨k + 1, by ring⟩) ?_
      intro k0 y hy
      have := hx k0 y hy
      simp only [B', AddMonoidHom.smul_apply] at this
      exact sg_smul_eq_zero j _ this
  · intro A _ τ hτ n ε hε C _ d B q L sgn hd hdd hB hsym hch hnd hq hL1 hL2 hL3
    have hch' : ∀ j a k b, a = j - 1 → b = k - 1 → ∀ x y,
        B a k (d j a x) y + sgn j • B j b x (d k b y) = 0 := by
      intro j a k b ha hb x y
      subst ha hb
      exact hch j k x y
    constructor
    · intro C2 d2 B2 q2 L2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j k hjk x
        exact hd _ _ (by omega) x
      · intro j k l x
        exact hdd _ _ _ x
      · intro j k hjk x y
        show (-B (j - 2) (k - 2)) x y = 0
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hB _ _ (by omega) x y, neg_zero]
      · intro j k x y
        show (-B (k - 2) (j - 2)) y x = (sgn (j * k) * ε) • τ ((-B (j - 2) (k - 2)) x y)
        simp only [AddMonoidHom.neg_apply, map_neg, smul_neg]
        rw [hsym]
        have e : sgn ((j - 2) * (k - 2)) = sgn (j * k) := sg_mul_sub2 j k
        rw [e]
      · intro j k x y
        show (-B (j - 1 - 2) (k - 2)) (d (j - 2) (j - 1 - 2) x) y
          + sgn j • (-B (j - 2) (k - 1 - 2)) x (d (k - 2) (k - 1 - 2) y) = 0
        have h := hch' (j - 2) (j - 1 - 2) (k - 2) (k - 1 - 2) (by ring) (by ring) x y
        have e : sgn (j - 2) = sgn j := sg_sub2 j
        rw [e] at h
        simp only [AddMonoidHom.neg_apply]
        rw [smul_neg, ← neg_add, h, neg_zero]
      · intro j x hx
        apply hnd (j - 2) x
        refine allf (fun m y => B (j - 2) m x y = 0) (fun k => k - 2)
          (fun k => ⟨k + 2, by ring⟩) ?_
        intro k0 y
        have := hx k0 y
        simpa [B2] using this
      · intro k x y
        show -q (k - 2) (x + y) - -q (k - 2) x - -q (k - 2) y = (-B (k - 2) (k - 2)) x y
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, ← hq]
        abel
      · intro j k x hx
        exact hL1 _ _ _ hx
      · intro j k x y hx hy
        show (-B (j - 2) (k - 2)) x y = 0
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hL2 _ _ x y hx hy, neg_zero]
      · intro j x hx
        apply hL3 (j - 2) x
        refine allf (fun m y => L m y → B (j - 2) m x y = 0) (fun k => k - 2)
          (fun k => ⟨k + 2, by ring⟩) ?_
        intro k0 y hy
        have := hx k0 y hy
        simpa [B2] using this
    · intro C0 d0 B0 q0 L0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j k hjk x
        exact hd _ _ (by omega) x
      · intro j k l x
        exact hdd _ _ _ x
      · intro j k hjk x y
        show (-B (j + 2) (k + 2)) x y = 0
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hB _ _ (by omega) x y, neg_zero]
      · intro j k x y
        show (-B (k + 2) (j + 2)) y x = (sgn (j * k) * ε) • τ ((-B (j + 2) (k + 2)) x y)
        simp only [AddMonoidHom.neg_apply, map_neg, smul_neg]
        rw [hsym]
        have e : sgn ((j + 2) * (k + 2)) = sgn (j * k) := sg_mul_add2 j k
        rw [e]
      · intro j k x y
        show (-B (j - 1 + 2) (k + 2)) (d (j + 2) (j - 1 + 2) x) y
          + sgn j • (-B (j + 2) (k - 1 + 2)) x (d (k + 2) (k - 1 + 2) y) = 0
        have h := hch' (j + 2) (j - 1 + 2) (k + 2) (k - 1 + 2) (by ring) (by ring) x y
        have e : sgn (j + 2) = sgn j := sg_add2 j
        rw [e] at h
        simp only [AddMonoidHom.neg_apply]
        rw [smul_neg, ← neg_add, h, neg_zero]
      · intro j x hx
        apply hnd (j + 2) x
        refine allf (fun m y => B (j + 2) m x y = 0) (fun k => k + 2)
          (fun k => ⟨k - 2, by ring⟩) ?_
        intro k0 y
        have := hx k0 y
        simpa [B0] using this
      · intro k x y
        show -q (k + 2) (x + y) - -q (k + 2) x - -q (k + 2) y = (-B (k + 2) (k + 2)) x y
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, ← hq]
        abel
      · intro j k x hx
        exact hL1 _ _ _ hx
      · intro j k x y hx hy
        show (-B (j + 2) (k + 2)) x y = 0
        rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hL2 _ _ x y hx hy, neg_zero]
      · intro j x hx
        apply hL3 (j + 2) x
        refine allf (fun m y => L m y → B (j + 2) m x y = 0) (fun k => k + 2)
          (fun k => ⟨k - 2, by ring⟩) ?_
        intro k0 y hy
        have := hx k0 y hy
        simpa [B0] using this
  · refine ⟨?_, ?_, ?_⟩
    · intro Bsym
      refine ⟨fun x y => mul_comm y x, fun x hx => by simpa [Bsym] using hx 1,
        fun x hx => by simpa [Bsym] using hx, ?_⟩
      rintro ⟨L, hiso, hmax⟩
      have h1 : L 1 := hmax 1 (fun y hy => by
        have := hiso y y hy hy
        have hy0 : y = 0 := by simpa [Bsym] using this
        simp [Bsym, hy0])
      have := hiso 1 1 h1 h1
      simp [Bsym] at this
    · rintro ⟨B, hs, hnd⟩
      have h11 : B 1 1 = 0 := by have := hs 1 1; omega
      have := hnd 1 (fun y => by
        have e : B 1 y = y • B 1 1 := by rw [← map_zsmul, smul_eq_mul, mul_one]
        rw [e, h11, smul_zero])
      exact one_ne_zero this
    · intro B hl hr hs hnd L
      have hlin : ∀ a b c e : ℤ, B (a, b) (c, e) = a * c * B (1, 0) (1, 0) + a * e * B (1, 0) (0, 1)
          + b * c * B (0, 1) (1, 0) + b * e * B (0, 1) (0, 1) := by
        intro a b c e
        rw [lin1 (fun p => B p (c, e)) (fun p₁ p₂ => hl p₁ p₂ (c, e)) a b]
        rw [lin1 (fun q => B (1, 0) q) (fun q₁ q₂ => hr (1, 0) q₁ q₂) c e,
          lin1 (fun q => B (0, 1) q) (fun q₁ q₂ => hr (0, 1) q₁ q₂) c e]
        ring
      have h11 : B (1, 0) (1, 0) = 0 := by have := hs (1, 0) (1, 0); omega
      have h22 : B (0, 1) (0, 1) = 0 := by have := hs (0, 1) (0, 1); omega
      have h12 : B (1, 0) (0, 1) = -B (0, 1) (1, 0) := hs (0, 1) (1, 0)
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b⟩ ⟨c, e⟩ hp hq
        simp only [L] at hp hq
        subst hp hq
        rw [hlin, h11]
        ring
      · rintro ⟨a, b⟩ hp
        simp only [L] at hp ⊢
        have hb := hp (1, 0) rfl
        rw [hlin, h11] at hb
        have h21 : B (0, 1) (1, 0) ≠ 0 := by
          intro h0
          have := hnd (1, 0) (fun ⟨c, e⟩ => by rw [hlin, h11, h12, h22, h0]; ring)
          simp at this
        have : b * B (0, 1) (1, 0) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h h21
