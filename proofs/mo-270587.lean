import OMAStatements.S_mo_270587
import Mathlib

open OMA.S_mo_270587

theorem OMA.solution : type_of% @OMA.S_mo_270587.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n hn x
    have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    exact ⟨(n : ℚ)⁻¹ * x, by rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]⟩
  · dsimp only
    constructor
    · intro q₁ q₂ h
      funext k
      exact congrFun h (k + 1)
    · rintro ⟨q, h⟩
      have h0 : (0 : ℚ) = 1 := congrFun h 0
      exact zero_ne_one h0
  · intro TK TL TM TZ TH _ _ _ _ _ Tf Tg i f q hf hg hi _ hsur hzero hker
    constructor
    · intro h
      obtain ⟨z, hz⟩ := hsur h
      exact ⟨i z, hg z, z, rfl, hz⟩
    · rintro _ _ z₁ z₂ rfl rfl
      constructor
      · intro h
        obtain ⟨x, hx⟩ := hker (z₁ - z₂) (by rw [map_sub, h, sub_self])
        exact ⟨x, by rw [← map_sub, ← hx, hf]⟩
      · rintro ⟨x, hx⟩
        have hz : f x = z₁ - z₂ := hi _ _ (by rw [hf, map_sub, hx])
        have h := hzero x
        rwa [hz, map_sub, sub_eq_zero] at h
  · intro H0Z H0J H _ _ _ i p c δ hi hip hp hpc hc hsur hδ hδsur
    dsimp only
    have inj (k) : Function.Injective (i k) := by
      intro a b h
      apply sub_eq_zero.mp
      apply hi k
      rw [map_sub, h, sub_self]
    have cycle (k) (y : H0J k) :
        i (k + 1) (p k y) = 0 ↔ ∃ z, i k z = y := by
      constructor
      · intro h
        exact hp k y (hi (k + 1) _ h)
      · rintro ⟨z, rfl⟩
        rw [hip, map_zero]
    have shift (m k : ℕ) : ∃ f : H 1 (m + k) →+ H (m + 1) k,
        (∀ x, f x = 0 → x = 0) ∧ Function.Surjective f := by
      induction m generalizing k with
      | zero =>
        rw [Nat.zero_add]
        exact ⟨AddMonoidHom.id _, fun _ h => h, fun y => ⟨y, rfl⟩⟩
      | succ m ih =>
        rw [show (m + 1) + k = m + (k + 1) by omega]
        obtain ⟨f, hf, hfs⟩ := ih (k + 1)
        have hm : 1 ≤ m + 1 := by omega
        refine ⟨(δ (m + 1) k hm).comp f, fun x h => hf x (hδ _ _ hm _ h), ?_⟩
        intro y
        obtain ⟨z, hz⟩ := hδsur _ _ hm y
        obtain ⟨x, hx⟩ := hfs z
        exact ⟨x, by rw [AddMonoidHom.comp_apply, hx, hz]⟩
    refine ⟨?_, ⟨?_, fun _ _ h => inj 0 h, fun y => (cycle 0 y).mp⟩, ?_, ?_⟩
    · intro k y
      simp [AddMonoidHom.comp_apply, hip]
    · intro x
      simp [AddMonoidHom.comp_apply, hip]
    · intro m k
      rw [Nat.add_comm k m]
      exact shift m k
    · intro m
      obtain ⟨f, hf, hfs⟩ := shift m 0
      refine ⟨cycle (m + 1), f.comp (c m), ?_, ?_⟩
      · intro y
        obtain ⟨z, hz⟩ := hfs y
        obtain ⟨x, hx⟩ := hsur m z
        exact ⟨x, by rw [AddMonoidHom.comp_apply, hx, hz]⟩
      · intro z
        constructor
        · intro h
          obtain ⟨x, hx⟩ := hc m z (hf _ h)
          exact ⟨x, congrArg (i (m + 1)) hx⟩
        · rintro ⟨x, hx⟩
          have hz : p m x = z := inj (m + 1) hx
          rw [AddMonoidHom.comp_apply, ← hz, hpc, map_zero]
  · intro A₀ A₁ A₂ B₀ B₁ B₂ ZA ZB HA HB _ _ _ _ _ _ _ _ _ _
      da ea db eb e0 e1 e2 ia qa ib qb h0 h1 _ hca hsa hka _ hcb hsb hkb
    have toB (a : ZA) : ∃ b, e1 (ia a) = ib b := by
      obtain ⟨b, hb⟩ := (hcb _).mp (by rw [← h1, (hca _).mpr ⟨a, rfl⟩, map_zero])
      exact ⟨b, hb.symm⟩
    have toA (b : ZB) : ∃ a, e1 (ia a) = ib b := by
      have he := e1.apply_symm_apply (ib b)
      have hz : ea (e1.symm (ib b)) = 0 := by
        apply e2.injective
        rw [h1, he, (hcb _).mpr ⟨b, rfl⟩, map_zero]
      obtain ⟨a, ha⟩ := (hca _).mp hz
      exact ⟨a, (congrArg e1 ha).trans he⟩
    have zero_iff (a : ZA) (b : ZB) (h : e1 (ia a) = ib b) :
        qa a = 0 ↔ qb b = 0 := by
      rw [hka, hkb]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨e0 x, by rw [← h0, hx, h]⟩
      · rintro ⟨y, hy⟩
        refine ⟨e0.symm y, e1.injective ?_⟩
        rw [h0, e0.apply_symm_apply, hy, h]
    have eq_iff (a a' : ZA) (b b' : ZB)
        (h : e1 (ia a) = ib b) (h' : e1 (ia a') = ib b') :
        qa a = qa a' ↔ qb b = qb b' := by
      have hz := zero_iff (a - a') (b - b') (by simp only [map_sub, h, h'])
      simpa only [map_sub, sub_eq_zero] using hz
    refine ⟨fun u v => ∃ a b, qa a = u ∧ qb b = v ∧ e1 (ia a) = ib b,
      ?_, ?_, ⟨0, 0, map_zero _, map_zero _, by simp⟩, ?_⟩
    · intro u
      obtain ⟨a, rfl⟩ := hsa u
      obtain ⟨b, hb⟩ := toB a
      refine ⟨qb b, ⟨a, b, rfl, rfl, hb⟩, ?_⟩
      rintro v ⟨a', b', ha', rfl, hb'⟩
      exact (eq_iff a' a b' b hb' hb).mp ha'
    · intro v
      obtain ⟨b, rfl⟩ := hsb v
      obtain ⟨a, ha⟩ := toA b
      refine ⟨qa a, ⟨a, b, rfl, rfl, ha⟩, ?_⟩
      rintro u ⟨a', b', rfl, hb', ha'⟩
      exact (eq_iff a' a b' b ha' ha).mpr hb'
    · rintro u u' v v' ⟨a, b, rfl, rfl, h⟩ ⟨a', b', rfl, rfl, h'⟩
      exact ⟨a + a', b + b', map_add _ _ _, map_add _ _ _, by simp only [map_add, h, h']⟩
