import OMAStatements.S_mo_72990
import Mathlib

namespace OMA.Sol72990
open OMA.S_mo_72990

theorem sumFinEq (n : ℕ) (f : Fin n → ℤ) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, sumFin, ih]; rfl

theorem bilinE {p q : ℕ} (u v : LatVec p q) :
    bilin u v = ∑ i, u.1 i * v.1 i - ∑ j, u.2 j * v.2 j := by
  unfold bilin; rw [sumFinEq, sumFinEq]

theorem bilin_symm {p q : ℕ} (u v : LatVec p q) : bilin u v = bilin v u := by
  rw [bilinE, bilinE]; simp only [mul_comm]

theorem bilin_ss {p q : ℕ} (u r v : LatVec p q) (c : ℤ) :
    bilin (vecSub u (vecSmul c r)) v = bilin u v - c * bilin r v := by
  rw [bilinE, bilinE, bilinE]
  simp only [vecSub, vecSmul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  ring

theorem bilin_neg {p q : ℕ} (u v : LatVec p q) : bilin (vecNeg u) v = -bilin u v := by
  rw [bilinE, bilinE]; simp only [vecNeg, neg_mul, Finset.sum_neg_distrib]; ring

theorem refl_fix {p q : ℕ} (r v : LatVec p q) (h : bilin v r = 0) : S_mo_72990.refl r v = v := by
  unfold S_mo_72990.refl; rw [h]; ext <;> simp [vecSub, vecSmul]

def δ (k : ℕ) {n : ℕ} (i : Fin n) : ℤ := if i.val = k then 1 else 0

theorem sumδ {n : ℕ} (k : ℕ) (hk : k < n) : ∑ i : Fin n, δ k i = 1 := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [δ]
  · intro b _ hb; simp only [δ]; rw [if_neg]; intro h; exact hb (Fin.ext h)
  · simp

theorem sumδmul {n : ℕ} (k : ℕ) (hk : k < n) (c : ℤ) : ∑ i : Fin n, c * δ k i = c := by
  rw [← Finset.mul_sum, sumδ k hk, mul_one]

/-- shape A: one positive index `i`, two negative indices `j₁ ≠ j₂`. -/
def VA {p q : ℕ} (i j₁ j₂ : ℕ) (a b c : ℤ) : LatVec p q :=
  (fun x => a * δ i x, fun y => b * δ j₁ y + c * δ j₂ y)

theorem bilA {p q : ℕ} (i j₁ j₂ : ℕ) (hi : i < p) (h1 : j₁ < q) (h2 : j₂ < q) (h12 : j₁ ≠ j₂)
    (a b c a' b' c' : ℤ) :
    bilin (VA (p := p) (q := q) i j₁ j₂ a b c) (VA i j₁ j₂ a' b' c') = a * a' - b * b' - c * c' := by
  rw [bilinE]
  simp only [VA]
  rw [Finset.sum_congr rfl (g := fun x : Fin p => (a * a') * δ i x) (fun x _ => by
      simp only [δ]; split_ifs <;> ring),
    Finset.sum_congr rfl (g := fun y : Fin q => (b * b') * δ j₁ y + (c * c') * δ j₂ y) (fun y _ => by
      simp only [δ]; split_ifs <;> first | omega | ring),
    Finset.sum_add_distrib, sumδmul _ hi, sumδmul _ h1, sumδmul _ h2]
  ring

theorem smA {p q : ℕ} (i j₁ j₂ : ℕ) (t a b c a' b' c' : ℤ) :
    vecSub (VA (p := p) (q := q) i j₁ j₂ a b c) (vecSmul t (VA i j₁ j₂ a' b' c')) =
      VA i j₁ j₂ (a - t * a') (b - t * b') (c - t * c') := by
  ext x <;> simp only [vecSub, vecSmul, VA] <;> ring

theorem reflA {p q : ℕ} (i j₁ j₂ : ℕ) (hi : i < p) (h1 : j₁ < q) (h2 : j₂ < q) (h12 : j₁ ≠ j₂)
    (a b c a' b' c' : ℤ) :
    S_mo_72990.refl (VA (p := p) (q := q) i j₁ j₂ a' b' c') (VA i j₁ j₂ a b c) =
      VA i j₁ j₂ (a - 2 * (a' * a' - b' * b' - c' * c') * (a * a' - b * b' - c * c') * a')
        (b - 2 * (a' * a' - b' * b' - c' * c') * (a * a' - b * b' - c * c') * b')
        (c - 2 * (a' * a' - b' * b' - c' * c') * (a * a' - b * b' - c * c') * c') := by
  unfold S_mo_72990.refl quad
  rw [bilA i j₁ j₂ hi h1 h2 h12, bilA i j₁ j₂ hi h1 h2 h12, smA]

/-- shape B: two positive indices `i₁ ≠ i₂`, one negative index `j`. -/
def VB {p q : ℕ} (i₁ i₂ j : ℕ) (x₁ x₂ y : ℤ) : LatVec p q :=
  (fun x => x₁ * δ i₁ x + x₂ * δ i₂ x, fun z => y * δ j z)

theorem bilB {p q : ℕ} (i₁ i₂ j : ℕ) (h1 : i₁ < p) (h2 : i₂ < p) (hj : j < q) (h12 : i₁ ≠ i₂)
    (a b c a' b' c' : ℤ) :
    bilin (VB (p := p) (q := q) i₁ i₂ j a b c) (VB i₁ i₂ j a' b' c') = a * a' + b * b' - c * c' := by
  rw [bilinE]
  simp only [VB]
  rw [Finset.sum_congr rfl (g := fun x : Fin p => (a * a') * δ i₁ x + (b * b') * δ i₂ x) (fun x _ => by
      simp only [δ]; split_ifs <;> first | omega | ring),
    Finset.sum_congr rfl (g := fun y : Fin q => (c * c') * δ j y) (fun y _ => by
      simp only [δ]; split_ifs <;> ring),
    Finset.sum_add_distrib, sumδmul _ h1, sumδmul _ h2, sumδmul _ hj]

theorem smB {p q : ℕ} (i₁ i₂ j : ℕ) (t a b c a' b' c' : ℤ) :
    vecSub (VB (p := p) (q := q) i₁ i₂ j a b c) (vecSmul t (VB i₁ i₂ j a' b' c')) =
      VB i₁ i₂ j (a - t * a') (b - t * b') (c - t * c') := by
  ext x <;> simp only [vecSub, vecSmul, VB] <;> ring

theorem reflB {p q : ℕ} (i₁ i₂ j : ℕ) (h1 : i₁ < p) (h2 : i₂ < p) (hj : j < q) (h12 : i₁ ≠ i₂)
    (a b c a' b' c' : ℤ) :
    S_mo_72990.refl (VB (p := p) (q := q) i₁ i₂ j a' b' c') (VB i₁ i₂ j a b c) =
      VB i₁ i₂ j (a - 2 * (a' * a' + b' * b' - c' * c') * (a * a' + b * b' - c * c') * a')
        (b - 2 * (a' * a' + b' * b' - c' * c') * (a * a' + b * b' - c * c') * b')
        (c - 2 * (a' * a' + b' * b' - c' * c') * (a * a' + b * b' - c * c') * c') := by
  unfold S_mo_72990.refl quad
  rw [bilB i₁ i₂ j h1 h2 hj h12, bilB i₁ i₂ j h1 h2 hj h12, smB]

theorem part1 (p q : ℕ) (r u v : LatVec p q) (hr : isUnitRoot r) :
    S_mo_72990.refl r (S_mo_72990.refl r v) = v ∧ bilin (S_mo_72990.refl r u) (S_mo_72990.refl r v) = bilin u v ∧
      quad (S_mo_72990.refl r v) = quad v ∧ S_mo_72990.refl r r = vecNeg r ∧ (S_mo_72990.refl r v = v ↔ bilin v r = 0) := by
  have hQ : quad r * quad r = 1 := by rcases hr with h | h <;> rw [h] <;> norm_num
  have hQ0 : quad r ≠ 0 := by rcases hr with h | h <;> rw [h] <;> norm_num
  have hB : ∀ w, bilin (S_mo_72990.refl r w) r = -bilin w r := fun w => by
    unfold S_mo_72990.refl; rw [bilin_ss]
    have : bilin r r = quad r := rfl
    rw [this]; linear_combination (-2 * bilin w r) * hQ
  have hBB : ∀ x y, bilin (S_mo_72990.refl r x) (S_mo_72990.refl r y) = bilin x y := fun x y => by
    rw [show S_mo_72990.refl r x = vecSub x (vecSmul (2 * quad r * bilin x r) r) from rfl, bilin_ss,
      bilin_symm r (S_mo_72990.refl r y), hB, bilin_symm x (S_mo_72990.refl r y),
      show S_mo_72990.refl r y = vecSub y (vecSmul (2 * quad r * bilin y r) r) from rfl, bilin_ss,
      bilin_symm y x, bilin_symm r x]
    ring
  refine ⟨?_, hBB u v, hBB v v, ?_, ⟨fun h => ?_, refl_fix r v⟩⟩
  · show vecSub (S_mo_72990.refl r v)
      (vecSmul (2 * quad r * bilin (S_mo_72990.refl r v) r) r) = v
    rw [hB]
    unfold S_mo_72990.refl
    ext <;> simp [vecSub, vecSmul] <;> ring
  · unfold S_mo_72990.refl
    have : bilin r r = quad r := rfl
    rw [this]
    ext <;> simp only [vecSub, vecSmul, vecNeg] <;> linear_combination (-2 * _) * hQ
  · have h2 := congrArg (fun w => bilin w r) h
    rw [hB] at h2
    linarith

def word {α : Type} (r t : α) : ℕ → List α
  | 0 => []
  | n + 1 => r :: t :: word r t n

theorem applyWord {p q : ℕ} (r t v : LatVec p q) (n : ℕ) :
    applyReflWord (word r t (n + 1)) v =
      S_mo_72990.refl r (S_mo_72990.refl t (applyReflWord (word r t n) v)) := rfl

theorem wordRefl {p q : ℕ} (r t : LatVec p q) (hr : isUnitRoot r) (ht : isUnitRoot t) (n : ℕ) :
    isReflWord (word r t n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨hr, ht, ih⟩

theorem wordFix {p q : ℕ} (r t v : LatVec p q) (hr : bilin v r = 0) (ht : bilin v t = 0) (n : ℕ) :
    applyReflWord (word r t n) v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [applyWord, ih, refl_fix _ _ ht, refl_fix _ _ hr]

theorem sq_inj (m n : ℕ) (h : 2 * (m : ℤ) * m + 1 = 2 * (n : ℤ) * n + 1) : m = n := by
  have : m * m = n * n := by
    have : (m : ℤ) * m = n * n := by linarith
    exact_mod_cast this
  exact Nat.mul_self_inj.mp this

theorem orbA (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (n : ℕ) :
    applyReflWord (word (VA (p := p) (q := q) 1 0 1 1 1 1) (VA 1 0 1 0 0 1) n) (VA 1 0 1 1 0 0) =
      VA 1 0 1 (2 * (n : ℤ) * n + 1) (2 * (n : ℤ) * n) (2 * (n : ℤ)) := by
  induction n with
  | zero => simp [word, applyReflWord]
  | succ n ih =>
    rw [applyWord, ih, reflA 1 0 1 (by omega) (by omega) (by omega) (by norm_num),
      reflA 1 0 1 (by omega) (by omega) (by omega) (by norm_num)]
    congr 1 <;> push_cast <;> ring

theorem orbB (p q : ℕ) (i₁ i₂ j : ℕ) (h1 : i₁ < p) (h2 : i₂ < p) (hj : j < q) (h12 : i₁ ≠ i₂)
    (n : ℕ) :
    applyReflWord (word (VB (p := p) (q := q) i₁ i₂ j 1 1 1) (VB i₁ i₂ j 0 1 0) n)
      (VB i₁ i₂ j 0 0 1) = VB i₁ i₂ j (2 * (n : ℤ) * n) (2 * (n : ℤ)) (2 * (n : ℤ) * n + 1) := by
  induction n with
  | zero => simp [word, applyReflWord]
  | succ n ih =>
    rw [applyWord, ih, reflB i₁ i₂ j h1 h2 hj h12, reflB i₁ i₂ j h1 h2 hj h12]
    congr 1 <;> push_cast <;> ring

end OMA.Sol72990

/-- Reflections in unit roots are isometric involutions (`quad r ^ 2 = 1`); explicit words
`(s_r s_t)^n` with `r = e + f + f'`-type roots act on a rank-3 sublattice as a parabolic element,
moving the basis vector along `(2n²+1, 2n², 2n)` while fixing the orthogonal basis vector, so
the orbits are infinite; in signature `(1,q)`/`(p,1)` the orthogonal complement is definite, so
unit roots there have entries in `{-1,0,1}`. -/
theorem OMA.solution : type_of% @OMA.S_mo_72990.main := by
  open OMA.S_mo_72990 OMA.Sol72990 in
  refine ⟨fun p q r u v hr => part1 p q r u v hr, fun p q hp hq => ?_, fun p q hp hq => ?_,
    ⟨fun q v hv => ?_, fun p v hv => ?_, fun p hp => ?_⟩⟩
  · dsimp only
    have E0 : (posBasis ⟨0, by omega⟩ : LatVec p q) = VA 0 0 1 1 0 0 := by
      ext x <;> simp [posBasis, VA, δ]
    have E1 : (posBasis ⟨1, by omega⟩ : LatVec p q) = VA 1 0 1 1 0 0 := by
      ext x <;> simp [posBasis, VA, δ]
    have bA := bilA (p := p) (q := q) 1 0 1 (by omega) (by omega) (by omega) (by norm_num)
    have fix : ∀ a b c, bilin (VA (p := p) (q := q) 0 0 1 1 0 0) (VA 1 0 1 a b c) = 0 := by
      intro a b c
      rw [bilinE]
      have z1 : ∑ x : Fin p, (VA (p := p) (q := q) 0 0 1 1 0 0).1 x * (VA (p := p) (q := q) 1 0 1 a b c).1 x
          = 0 := Finset.sum_eq_zero fun x _ => by
        simp only [VA, δ]; split_ifs <;> first | omega | ring
      have z2 : ∑ y : Fin q, (VA (p := p) (q := q) 0 0 1 1 0 0).2 y * (VA (p := p) (q := q) 1 0 1 a b c).2 y
          = 0 := Finset.sum_eq_zero fun y _ => by simp [VA]
      rw [z1, z2]; ring
    refine ⟨by rw [E0, quad, bilA 0 0 1 (by omega) (by omega) (by omega) (by norm_num)]; ring,
      by rw [E1, quad, bA]; ring, word (VA 1 0 1 1 1 1) (VA 1 0 1 0 0 1), fun n => ⟨?_, ?_, ?_, ?_⟩,
      fun m n h => ?_⟩
    · exact wordRefl _ _ (Or.inr (by rw [quad, bA]; ring)) (Or.inr (by rw [quad, bA]; ring)) n
    · rw [E0]; exact wordFix _ _ _ (fix _ _ _) (fix _ _ _) n
    · rw [E1, orbA p q hp hq, quad, bA]; ring
    · rw [E1, orbA p q hp hq]; simp [VA, δ]
    · rw [E1, orbA p q hp hq, orbA p q hp hq] at h
      have := congrFun (congrArg Prod.fst h) ⟨1, by omega⟩
      simp [VA, δ] at this
      exact sq_inj m n (by linarith)
  · dsimp only
    have F0 : (negBasis ⟨0, by omega⟩ : LatVec p q) = VB 0 1 0 0 0 1 := by
      ext x <;> simp [negBasis, VB, δ]
    have F1 : (negBasis ⟨1, by omega⟩ : LatVec p q) = VB 0 1 1 0 0 1 := by
      ext x <;> simp [negBasis, VB, δ]
    have bB := bilB (p := p) (q := q) 0 1 1 (by omega) (by omega) (by omega) (by norm_num)
    have fix : ∀ a b c, bilin (VB (p := p) (q := q) 0 1 0 0 0 1) (VB 0 1 1 a b c) = 0 := by
      intro a b c
      rw [bilinE]
      have z1 : ∑ x : Fin p, (VB (p := p) (q := q) 0 1 0 0 0 1).1 x * (VB (p := p) (q := q) 0 1 1 a b c).1 x
          = 0 := Finset.sum_eq_zero fun x _ => by simp [VB]
      have z2 : ∑ y : Fin q, (VB (p := p) (q := q) 0 1 0 0 0 1).2 y * (VB (p := p) (q := q) 0 1 1 a b c).2 y
          = 0 := Finset.sum_eq_zero fun y _ => by
        simp only [VB, δ]; split_ifs <;> first | omega | ring
      rw [z1, z2]; ring
    refine ⟨by rw [F0, quad, bilB 0 1 0 (by omega) (by omega) (by omega) (by norm_num)]; ring,
      by rw [F1, quad, bB]; ring, word (VB 0 1 1 1 1 1) (VB 0 1 1 0 1 0), fun n => ⟨?_, ?_, ?_, ?_⟩,
      fun m n h => ?_⟩
    · exact wordRefl _ _ (Or.inl (by rw [quad, bB]; ring)) (Or.inl (by rw [quad, bB]; ring)) n
    · rw [F0]; exact wordFix _ _ _ (fix _ _ _) (fix _ _ _) n
    · rw [F1, orbB p q 0 1 1 (by omega) (by omega) (by omega) (by norm_num), quad, bB]; ring
    · rw [F1, orbB p q 0 1 1 (by omega) (by omega) (by omega) (by norm_num)]; simp [VB, δ]
    · rw [F1, orbB p q 0 1 1 (by omega) (by omega) (by omega) (by norm_num),
        orbB p q 0 1 1 (by omega) (by omega) (by omega) (by norm_num)] at h
      have := congrFun (congrArg Prod.snd h) ⟨1, by omega⟩
      simp [VB, δ] at this
      exact sq_inj m n (by linarith)
  · have h0 : v.1 0 = 0 := by
      rw [bilinE] at hv; simpa [posBasis] using hv
    have hq : quad v = -∑ j, v.2 j * v.2 j := by
      rw [quad, bilinE]; simp [h0]
    have hnn : 0 ≤ ∑ j, v.2 j * v.2 j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
    refine ⟨by rw [hq]; linarith, ⟨fun h => ?_, fun h => by rw [h, quad, bilinE]; simp [vecZero]⟩, fun hr j => ?_⟩
    · rw [hq, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _] at h
      ext i
      · rw [Fin.fin_one_eq_zero i, h0]; rfl
      · exact mul_self_eq_zero.mp (h i (Finset.mem_univ _))
    · have hs : ∑ j, v.2 j * v.2 j = 1 := by
        rcases hr with h | h <;> rw [hq] at h <;> linarith
      have := Finset.single_le_sum (fun j _ => mul_self_nonneg (v.2 j)) (Finset.mem_univ j)
      constructor <;> nlinarith
  · have h0 : v.2 0 = 0 := by
      rw [bilinE] at hv; simpa [negBasis] using hv
    have hq : quad v = ∑ i, v.1 i * v.1 i := by
      rw [quad, bilinE]; simp [h0]
    have hnn : 0 ≤ ∑ i, v.1 i * v.1 i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine ⟨by rw [hq]; linarith, ⟨fun h => ?_, fun h => by rw [h, quad, bilinE]; simp [vecZero]⟩, fun hr i => ?_⟩
    · rw [hq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h
      ext j
      · exact mul_self_eq_zero.mp (h j (Finset.mem_univ _))
      · rw [Fin.fin_one_eq_zero j, h0]; rfl
    · have hs : ∑ i, v.1 i * v.1 i = 1 := by
        rcases hr with h | h <;> rw [hq] at h <;> linarith
      have := Finset.single_le_sum (fun i _ => mul_self_nonneg (v.1 i)) (Finset.mem_univ i)
      constructor <;> nlinarith
  · dsimp only
    have E0 : (posBasis ⟨0, by omega⟩ : LatVec p 1) = VB 0 1 0 1 0 0 := by
      ext x <;> simp [posBasis, VB, δ]
    have G0 : (negBasis ⟨0, by omega⟩ : LatVec p 1) = VB 1 2 0 0 0 1 := by
      ext x <;> simp [negBasis, VB, δ]
    have bB := bilB (p := p) (q := 1) 1 2 0 (by omega) (by omega) (by omega) (by norm_num)
    have fix : ∀ a b c, bilin (VB (p := p) (q := 1) 0 1 0 1 0 0) (VB 1 2 0 a b c) = 0 := by
      intro a b c
      rw [bilinE]
      have z1 : ∑ x : Fin p, (VB (p := p) (q := 1) 0 1 0 1 0 0).1 x * (VB (p := p) (q := 1) 1 2 0 a b c).1 x
          = 0 := Finset.sum_eq_zero fun x _ => by
        simp only [VB, δ]; split_ifs <;> first | omega | ring
      have z2 : ∑ y : Fin 1, (VB (p := p) (q := 1) 0 1 0 1 0 0).2 y * (VB (p := p) (q := 1) 1 2 0 a b c).2 y
          = 0 := Finset.sum_eq_zero fun y _ => by simp [VB]
      rw [z1, z2]; ring
    refine ⟨by rw [E0, quad, bilB 0 1 0 (by omega) (by omega) (by omega) (by norm_num)]; ring,
      word (VB 1 2 0 1 1 1) (VB 1 2 0 0 1 0), fun n => ⟨?_, ?_, ?_⟩, fun m n h => ?_⟩
    · exact wordRefl _ _ (Or.inl (by rw [quad, bB]; ring)) (Or.inl (by rw [quad, bB]; ring)) n
    · rw [E0]; exact wordFix _ _ _ (fix _ _ _) (fix _ _ _) n
    · rw [G0, orbB p 1 1 2 0 (by omega) (by omega) (by omega) (by norm_num)]; simp [VB, δ]
    · rw [G0, orbB p 1 1 2 0 (by omega) (by omega) (by omega) (by norm_num),
        orbB p 1 1 2 0 (by omega) (by omega) (by omega) (by norm_num)] at h
      have := congrFun (congrArg Prod.snd h) ⟨0, by omega⟩
      simp [VB, δ] at this
      exact sq_inj m n (by linarith)
