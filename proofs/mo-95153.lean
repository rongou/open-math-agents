import OMAStatements.S_mo_95153
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_95153.Pf

open OMA.S_mo_95153 Finset

section
variable (p : ℕ) {B : Type*} [CommRing B]

lemma step (hp : p.Prime) (I : Ideal B) (hI : ∀ y ∈ I, ∃ z ∈ I, y ^ p = (p : B) * z)
    (k : ℕ) (b s : B) (hs : s ∈ I) :
    (b + (p : B) ^ k * s) ^ p - b ^ p ∈ Ideal.span {(p : B) ^ (k + 1)} * I := by
  have hbase : ∀ t ∈ I, (p : B) ^ (k + 1) * t ∈ Ideal.span {(p : B) ^ (k + 1)} * I :=
    fun t ht => Ideal.mem_span_singleton_mul.2 ⟨t, ht, rfl⟩
  rw [add_comm b, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  refine Ideal.sum_mem _ (fun m hm => ?_)
  have hm' : m < p := Finset.mem_range.1 hm
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm') with hlt | heq
  · obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) hlt
    rw [hq]
    have e : ((p : B) ^ k * s) ^ (m + 1) * b ^ (p - (m + 1)) * ((p * q : ℕ) : B) =
        ((p : B) ^ (k + 1) * s) * (((p : B) ^ k) ^ m * s ^ m * b ^ (p - (m + 1)) * q) := by
      push_cast; ring
    rw [e]
    exact Ideal.mul_mem_right _ _ (hbase s hs)
  · obtain ⟨z, hz, hz'⟩ := hI s hs
    have heq' : m + 1 = p := heq
    rw [heq', Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
      mul_pow, hz']
    have e : ((p : B) ^ k) ^ p * ((p : B) * z) = ((p : B) ^ (k + 1) * z) * ((p : B) ^ k) ^ m := by
      rw [← heq']; ring
    rw [e]
    exact Ideal.mul_mem_right _ _ (hbase z hz)

lemma cong_pow (hp : p.Prime) (I : Ideal B) (hI : ∀ y ∈ I, ∃ z ∈ I, y ^ p = (p : B) * z) :
    ∀ (k : ℕ) (x y : B), x - y ∈ I → x ^ (p ^ k) - y ^ (p ^ k) ∈ Ideal.span {(p : B) ^ k} * I
  | 0, x, y, h => by simpa using h
  | k + 1, x, y, h => by
      obtain ⟨s, hs, e⟩ := Ideal.mem_span_singleton_mul.1 (cong_pow hp I hI k x y h)
      have hx : x ^ (p ^ k) = y ^ (p ^ k) + (p : B) ^ k * s := by rw [e]; ring
      have e2 : ∀ z : B, z ^ p ^ (k + 1) = (z ^ p ^ k) ^ p := fun z => by
        rw [← pow_mul, ← pow_succ]
      rw [e2, e2, hx]
      exact step p hp I hI k _ s hs

lemma ghost_eq [Fact p.Prime] (n : ℕ) (x : WittVector p B) :
    WittVector.ghostComponent n x =
      ∑ i ∈ range (n + 1), (p : B) ^ i * x.coeff i ^ p ^ (n - i) := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial]

lemma ghost_congr [hp : Fact p.Prime] (n : ℕ) (I : Ideal B)
    (hI : ∀ y ∈ I, ∃ z ∈ I, y ^ p = (p : B) * z) (hpn : (p : B) ^ n = 0)
    (x y : WittVector p B) (h : ∀ i < n, x.coeff i - y.coeff i ∈ I) :
    WittVector.ghostComponent n x = WittVector.ghostComponent n y := by
  rw [ghost_eq, ghost_eq, sum_range_succ, sum_range_succ, hpn, zero_mul, zero_mul, add_zero,
    add_zero]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i < n := Finset.mem_range.1 hi
  obtain ⟨t, -, e⟩ := Ideal.mem_span_singleton_mul.1
    (cong_pow p hp.out I hI (n - i) _ _ (h i hi'))
  rw [← sub_eq_zero, ← mul_sub, ← e, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi'.le, hpn,
    zero_mul]

lemma ghost_formula [Fact p.Prime] (n : ℕ) (hpn : (p : B) ^ n = 0) (b : ℕ → B) :
    WittVector.ghostComponent n (WittVector.mk p b) =
      ∑ i ∈ range n, (p : B) ^ i * b i ^ p ^ (n - i) := by
  rw [ghost_eq, sum_range_succ, hpn, zero_mul, add_zero]
  rfl

end

section
variable (p n : ℕ) [hp : Fact p.Prime] {B A : Type*} [CommRing B] [CommRing A]

omit hp in
lemma pd_ker (π : B →+* A) (h : IsPDThickeningMod p n π) :
    ∀ y ∈ RingHom.ker π, ∃ z ∈ RingHom.ker π, y ^ p = (p : B) * z := by
  intro y hy
  obtain ⟨z, hz, e⟩ := h.2.2 y (RingHom.mem_ker.1 hy)
  exact ⟨z, RingHom.mem_ker.2 hz, e⟩

lemma ghost_congr' (π : B →+* A) (h : IsPDThickeningMod p n π) (x y : WittVector p B)
    (hxy : ∀ i < n, π (x.coeff i) = π (y.coeff i)) :
    WittVector.ghostComponent n x = WittVector.ghostComponent n y :=
  ghost_congr p n (RingHom.ker π) (pd_ker p n π h) h.2.1 x y
    (fun i hi => RingHom.mem_ker.2 (by rw [map_sub, hxy i hi, sub_self]))

lemma props (π : B →+* A) (h : IsPDThickeningMod p n π) (θ : WittVector p A →+* B)
    (hθ : IsFontaineMessingMap p n π θ) :
    (∀ (a : WittVector p A) (b : ℕ → B),
        (∀ i < n, π (b i) = a.coeff i) →
        θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i))) ∧
      (∀ a₁ a₂ : WittVector p A,
        (∀ i < n, a₁.coeff i = a₂.coeff i) → θ a₁ = θ a₂) ∧
      ((p : A) = 0 → ∀ a : WittVector p A, π (θ a) = (a.coeff 0) ^ (p ^ n)) := by
  have hsurj := WittVector.map_surjective (p := p) π h.1
  have key : ∀ x, θ (WittVector.map π x) = WittVector.ghostComponent n x :=
    fun x => RingHom.congr_fun hθ x
  refine ⟨fun a b hb => ?_, fun a₁ a₂ ha => ?_, fun hp0 a => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj a
    rw [key, ← ghost_formula p n h.2.1 b]
    refine ghost_congr' p n π h _ _ (fun i hi => ?_)
    rw [← WittVector.map_coeff]
    exact (hb i hi).symm
  · obtain ⟨x₁, rfl⟩ := hsurj a₁
    obtain ⟨x₂, rfl⟩ := hsurj a₂
    rw [key, key]
    refine ghost_congr' p n π h _ _ (fun i hi => ?_)
    rw [← WittVector.map_coeff, ← WittVector.map_coeff, ha i hi]
  · obtain ⟨x, rfl⟩ := hsurj a
    rw [key, ghost_eq, map_sum, Finset.sum_range_succ', WittVector.map_coeff]
    simp only [map_mul, map_pow, map_natCast, hp0, pow_zero, one_mul, Nat.sub_zero]
    rw [Finset.sum_eq_zero (fun i _ => by simp), zero_add]

lemma exists_theta (π : B →+* A) (h : IsPDThickeningMod p n π) :
    ∃ θ : WittVector p A →+* B, IsFontaineMessingMap p n π θ := by
  have hsurj := WittVector.map_surjective (p := p) π h.1
  have hker : ∀ x ∈ RingHom.ker (WittVector.map π : WittVector p B →+* WittVector p A),
      WittVector.ghostComponent n x = 0 := by
    intro x hx
    rw [← map_zero (WittVector.ghostComponent n : WittVector p B →+* B)]
    refine ghost_congr' p n π h _ _ (fun i _ => ?_)
    rw [← WittVector.map_coeff, RingHom.mem_ker.1 hx, WittVector.zero_coeff, WittVector.zero_coeff,
      map_zero]
  refine ⟨(Ideal.Quotient.lift _ (WittVector.ghostComponent n) hker).comp
    (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom, ?_⟩
  refine RingHom.ext (fun x => ?_)
  simp

lemma unique_theta (π : B →+* A) (h : IsPDThickeningMod p n π) (θ θ' : WittVector p A →+* B)
    (hθ : IsFontaineMessingMap p n π θ) (hθ' : IsFontaineMessingMap p n π θ') : θ' = θ := by
  have hsurj := WittVector.map_surjective (p := p) π h.1
  refine RingHom.ext (fun a => ?_)
  obtain ⟨x, rfl⟩ := hsurj a
  rw [← RingHom.comp_apply, hθ', ← RingHom.comp_apply, hθ]

end

lemma part1 (p n : ℕ) [Fact p.Prime] {B A : Type*} [CommRing B] [CommRing A] (π : B →+* A)
    (h : IsPDThickeningMod p n π) :
    ∃! θ : WittVector p A →+* B,
      IsFontaineMessingMap p n π θ ∧
      (∀ (a : WittVector p A) (b : ℕ → B),
        (∀ i < n, π (b i) = a.coeff i) →
        θ a = ∑ i ∈ Finset.range n, (p : B) ^ i * (b i) ^ (p ^ (n - i))) ∧
      (∀ a₁ a₂ : WittVector p A,
        (∀ i < n, a₁.coeff i = a₂.coeff i) → θ a₁ = θ a₂) ∧
      ((p : A) = 0 → ∀ a : WittVector p A, π (θ a) = (a.coeff 0) ^ (p ^ n)) := by
  obtain ⟨θ, hθ⟩ := exists_theta p n π h
  exact ⟨θ, ⟨hθ, props p n π h θ hθ⟩, fun θ' h' => unique_theta p n π h θ θ' hθ h'.1⟩

lemma part2 (p n : ℕ) [Fact p.Prime] {B₁ B₂ A : Type*} [CommRing B₁] [CommRing B₂] [CommRing A]
    (π₁ : B₁ →+* A) (π₂ : B₂ →+* A) (f : B₁ →+* B₂)
    (θ₁ : WittVector p A →+* B₁) (θ₂ : WittVector p A →+* B₂)
    (h₁ : IsPDThickeningMod p n π₁) (hf : π₂.comp f = π₁)
    (hθ₁ : IsFontaineMessingMap p n π₁ θ₁) (hθ₂ : IsFontaineMessingMap p n π₂ θ₂) :
    f.comp θ₁ = θ₂ := by
  have hsurj := WittVector.map_surjective (p := p) π₁ h₁.1
  refine RingHom.ext (fun a => ?_)
  obtain ⟨x, rfl⟩ := hsurj a
  have e : WittVector.map π₁ x = WittVector.map π₂ (WittVector.map f x) := by
    ext i
    simp only [WittVector.map_coeff]
    rw [← hf]; rfl
  rw [RingHom.comp_apply, ← RingHom.comp_apply θ₁, hθ₁, e, ← RingHom.comp_apply θ₂, hθ₂,
    ghost_eq, ghost_eq, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [WittVector.map_coeff]

lemma part3 (p n : ℕ) [hp : Fact p.Prime] (hn : 1 ≤ n) (R : Type*) [CommRing R] :
    ∃ π : R ⧸ Ideal.span {(p : R) ^ n} →+* R ⧸ Ideal.span {(p : R)},
      (∀ r : R, π (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ r) ∧
      IsPDThickeningMod p n π := by
  have hle : Ideal.span {(p : R) ^ n} ≤ Ideal.span {(p : R)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self _ (by omega)
  refine ⟨Ideal.Quotient.factor hle, fun r => Ideal.Quotient.factor_mk hle r, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.factor_mk hle r⟩
  · rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R) ^ n})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  · intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hy
    obtain ⟨s, rfl⟩ := hy
    have hp1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
    refine ⟨Ideal.Quotient.mk _ ((p : R) ^ (p - 1) * s ^ p), ?_, ?_⟩
    · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
    · rw [← map_pow, ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R) ^ n})) p, ← map_mul]
      congr 1
      have hpp : p = (p - 1) + 1 := by have := hp.out.two_le; omega
      conv_lhs => rw [mul_pow, hpp, pow_succ]
      rw [← hpp]; ring

end OMA.S_mo_95153.Pf

open OMA.S_mo_95153 OMA.S_mo_95153.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_95153.main := by
  intro p n _ hn
  exact ⟨fun π h => part1 p n π h,
    fun π₁ π₂ f θ₁ θ₂ h₁ _ hf hθ₁ hθ₂ => part2 p n π₁ π₂ f θ₁ θ₂ h₁ hf hθ₁ hθ₂,
    fun R _ => part3 p n hn R⟩
