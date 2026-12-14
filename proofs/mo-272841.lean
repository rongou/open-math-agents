import OMAStatements.S_mo_272841
import Mathlib
-- Credit: @pankajarm

namespace OMA.X178w5A
open OMA.S_mo_272841

variable {k : Type} [Field k]

def pr {n : ℕ} (f b : Fin n → k) : k := ∑ r, f r * b r

lemma sumNat_eq (m : ℕ) (f : ℕ → k) : sumNat m f = ∑ r ∈ Finset.range m, f r := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma sumNat_fin (n : ℕ) (g : Fin n → k) :
    sumNat n (fun r => if hr : r < n then g ⟨r, hr⟩ else 0) = ∑ r : Fin n, g r := by
  rw [sumNat_eq, Finset.sum_range]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [dif_pos r.2]

lemma pr_addL {n : ℕ} (f g b : Fin n → k) : pr (fun r => f r + g r) b = pr f b + pr g b := by
  simp [pr, add_mul, Finset.sum_add_distrib]
lemma pr_addR {n : ℕ} (f b c : Fin n → k) : pr f (fun r => b r + c r) = pr f b + pr f c := by
  simp [pr, mul_add, Finset.sum_add_distrib]
lemma pr_smulL {n : ℕ} (a : k) (f b : Fin n → k) : pr (fun r => a * f r) b = a * pr f b := by
  simp [pr, Finset.mul_sum, mul_assoc]
lemma pr_smulR {n : ℕ} (a : k) (f b : Fin n → k) : pr f (fun r => a * b r) = a * pr f b := by
  simp only [pr, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_); ring
lemma pr_comm {n : ℕ} (f b : Fin n → k) : pr f b = pr b f := by
  simp [pr, mul_comm]
lemma pr_zeroL {n : ℕ} (b : Fin n → k) : pr (fun _ => (0 : k)) b = 0 := by simp [pr]
lemma pr_zeroR {n : ℕ} (b : Fin n → k) : pr b (fun _ => (0 : k)) = 0 := by simp [pr]
lemma pr_stdR {n : ℕ} (f : Fin n → k) (j : Fin n) : pr f (stdBasis n j) = f j := by
  simp [pr, stdBasis]
lemma pr_stdL {n : ℕ} (f : Fin n → k) (j : Fin n) : pr (stdBasis n j) f = f j := by
  rw [pr_comm, pr_stdR]

lemma decomp {n : ℕ} (c : Fin n → k) : c = ∑ r, c r • stdBasis n r := by
  funext i; simp [stdBasis, Finset.sum_apply]

lemma keyP {n : ℕ} (L : (Fin n → k) → (Fin n → k))
    (hadd : ∀ u v, L (fun i => u i + v i) = fun i => L u i + L v i)
    (hsm : ∀ u (a : k), L (fun i => a * u i) = fun i => a * L u i) (g c : Fin n → k) :
    pr (fun r => pr g (L (stdBasis n r))) c = pr g (L c) := by
  let L' : (Fin n → k) →ₗ[k] (Fin n → k) :=
    { toFun := L, map_add' := fun u v => hadd u v, map_smul' := fun a u => hsm u a }
  have h1 : L c = ∑ r, c r • L (stdBasis n r) := by
    have := map_sum L' (fun r => c r • stdBasis n r) Finset.univ
    simp only [map_smul] at this
    rw [← decomp c] at this
    exact this
  rw [h1]
  simp only [pr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun i _ => ?_)); ring

def lo {n : ℕ} (x : Fin (n + n) → k) : Fin n → k := fun i => x ⟨i.1, by omega⟩
def hi {n : ℕ} (x : Fin (n + n) → k) : Fin n → k := fun i => x ⟨n + i.1, by omega⟩
def mk2 {n : ℕ} (b f : Fin n → k) : Fin (n + n) → k :=
  fun idx => if h : idx.1 < n then b ⟨idx.1, h⟩ else f ⟨idx.1 - n, by omega⟩

lemma lo_mk {n : ℕ} (b f : Fin n → k) : lo (mk2 b f) = b := by
  funext i; simp [lo, mk2]
lemma hi_mk {n : ℕ} (b f : Fin n → k) : hi (mk2 b f) = f := by
  funext i; simp [hi, mk2]

lemma ext2 {n : ℕ} {x y : Fin (n + n) → k} (h1 : lo x = lo y) (h2 : hi x = hi y) : x = y := by
  funext idx
  by_cases h : idx.1 < n
  · have := congrFun h1 ⟨idx.1, h⟩
    simpa [lo] using this
  · have := congrFun h2 ⟨idx.1 - n, by omega⟩
    simp only [hi] at this
    have e : (⟨n + (idx.1 - n), by omega⟩ : Fin (n + n)) = idx := by ext; simp; omega
    rw [e] at this; exact this

lemma lo_smul {n : ℕ} (a : k) (x : Fin (n + n) → k) : lo (fun i => a * x i) = fun i => a * lo x i := rfl
lemma hi_smul {n : ℕ} (a : k) (x : Fin (n + n) → k) : hi (fun i => a * x i) = fun i => a * hi x i := rfl
lemma lo_add {n : ℕ} (x y : Fin (n + n) → k) : lo (fun i => x i + y i) = fun i => lo x i + lo y i := rfl
lemma hi_add {n : ℕ} (x y : Fin (n + n) → k) : hi (fun i => x i + y i) = fun i => hi x i + hi y i := rfl

section
variable {n : ℕ} (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k))

lemma lo_mul (x y : Fin (n + n) → k) : lo (trivExtMul mulB (stdBasis n) x y) = mulB (lo x) (lo y) := by
  funext i; simp [lo, trivExtMul]; rfl

lemma hi_mul (x y : Fin (n + n) → k) : hi (trivExtMul mulB (stdBasis n) x y) =
    fun j => pr (hi y) (mulB (stdBasis n j) (lo x)) + pr (hi x) (mulB (lo y) (stdBasis n j)) := by
  funext j
  simp only [hi, trivExtMul]
  rw [dif_neg (by simp)]
  rw [sumNat_eq, Finset.sum_range]
  have e : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := by ext; simp
  simp only [Fin.is_lt, dif_pos, e, pr, Finset.sum_add_distrib]; rfl

lemma lo_one (oneB : Fin n → k) : lo (trivExtOne oneB) = oneB := by
  funext i; simp [lo, trivExtOne]
lemma hi_one (oneB : Fin n → k) : hi (trivExtOne oneB) = fun _ => 0 := by
  funext i; simp [hi, trivExtOne]
lemma form_eq (oneB : Fin n → k) (x : Fin (n + n) → k) : trivExtForm oneB x = pr (hi x) oneB := by
  rw [trivExtForm, sumNat_eq, Finset.sum_range, pr_comm]; simp only [Fin.is_lt, dif_pos]; rfl

end

theorem part1 (n : ℕ) (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (oneB : Fin n → k)
    (h : isAssocUnitalAlg mulB oneB) :
    isSymmetricAlg (trivExtMul mulB (stdBasis n)) (trivExtOne oneB) (trivExtForm oneB) := by
  obtain ⟨hsl, hsr, hal, har, hass, hone⟩ := h
  have Lr : ∀ b : Fin n → k, ∀ g c : Fin n → k,
      pr (fun r => pr g (mulB (stdBasis n r) b)) c = pr g (mulB c b) :=
    fun b g c => keyP (fun u => mulB u b) (fun u v => hal u v b) (fun u a => hsl u b a) g c
  have Ll : ∀ b : Fin n → k, ∀ g c : Fin n → k,
      pr (fun r => pr g (mulB b (stdBasis n r))) c = pr g (mulB b c) :=
    fun b g c => keyP (fun u => mulB b u) (fun u v => har b u v) (fun u a => hsr b u a) g c
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a
    apply ext2
    · rw [lo_mul, lo_smul, lo_smul, lo_mul, hsl]
    · rw [hi_mul, hi_smul, lo_smul, hi_smul, hi_mul]
      funext j
      rw [hsr, pr_smulL, pr_smulR]; ring
  · intro x y a
    apply ext2
    · rw [lo_mul, lo_smul, lo_smul, lo_mul, hsr]
    · rw [hi_mul, hi_smul, lo_smul, hi_smul, hi_mul]
      funext j
      rw [hsl, pr_smulL, pr_smulR]; ring
  · intro x y z
    apply ext2
    · rw [lo_mul, lo_add, lo_add, lo_mul, lo_mul, hal]
    · rw [hi_mul, hi_add, lo_add, hi_add, hi_mul, hi_mul]
      funext j
      rw [har, pr_addL, pr_addR]; ring
  · intro x y z
    apply ext2
    · rw [lo_mul, lo_add, lo_add, lo_mul, lo_mul, har]
    · rw [hi_mul, hi_add, lo_add, hi_add, hi_mul, hi_mul]
      funext j
      rw [hal, pr_addL, pr_addR]; ring
  · intro x y z
    apply ext2
    · rw [lo_mul, lo_mul, lo_mul, lo_mul, hass]
    · rw [hi_mul, hi_mul, lo_mul, hi_mul, lo_mul, hi_mul]
      funext j
      rw [pr_addL, pr_addL, Lr, Ll, Lr, Ll, hass, hass, hass]; ring
  · intro x
    constructor
    · apply ext2
      · rw [lo_mul, lo_one, (hone _).1]
      · rw [hi_mul, hi_one, lo_one]
        funext j
        rw [(hone _).2, pr_stdR, pr_zeroL, add_zero]
    · apply ext2
      · rw [lo_mul, lo_one, (hone _).2]
      · rw [hi_mul, hi_one, lo_one]
        funext j
        rw [(hone _).1, pr_stdR, pr_zeroL, zero_add]
  · intro x a
    rw [form_eq, form_eq, hi_smul, pr_smulL]
  · intro x y
    rw [form_eq, form_eq, form_eq, hi_add, pr_addL]
  · intro x y
    rw [form_eq, form_eq, hi_mul, hi_mul, pr_addL, pr_addL, Lr, Ll, Lr, Ll, (hone _).1, (hone _).2,
      (hone _).1, (hone _).2]; ring
  · intro x hx
    by_cases hh : ∃ j, hi x j ≠ 0
    · obtain ⟨j, hj⟩ := hh
      refine ⟨mk2 (stdBasis n j) (fun _ => 0), ?_⟩
      rw [form_eq, hi_mul, hi_mk, lo_mk, pr_addL, Lr, Ll, (hone _).2, pr_zeroL, pr_stdR, zero_add]
      exact hj
    · push Not at hh
      obtain ⟨i, hi0⟩ := hx
      have hin : i.1 < n := by
        by_contra hc
        apply hi0
        have := hh ⟨i.1 - n, by omega⟩
        simp only [hi] at this
        have e : (⟨n + (i.1 - n), by omega⟩ : Fin (n + n)) = i := by ext; simp; omega
        rw [e] at this; exact this
      refine ⟨mk2 (fun _ => 0) (stdBasis n ⟨i.1, hin⟩), ?_⟩
      rw [form_eq, hi_mul, hi_mk, lo_mk, pr_addL, Lr, Ll, (hone _).1, pr_stdL]
      have : hi x = fun _ => 0 := funext hh
      rw [this, pr_zeroL, add_zero]
      exact hi0

theorem nak : isSymmetricAlg (@nakayama3Mul k _) (@nakayama3One k _) (@nakayama3Form k _) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a; funext i; fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x y a; funext i; fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [nakayama3Mul] <;> ring
  · intro x; constructor <;> funext i <;> fin_cases i <;> simp [nakayama3Mul, nakayama3One]
  · intro x a; simp [nakayama3Form]
  · intro x y; simp [nakayama3Form]
  · intro x y; simp [nakayama3Form, nakayama3Mul]; ring
  · rintro x ⟨i, hi⟩
    fin_cases i
    · exact ⟨stdBasis 3 2, by simpa [nakayama3Form, nakayama3Mul, stdBasis] using hi⟩
    · exact ⟨stdBasis 3 1, by simpa [nakayama3Form, nakayama3Mul, stdBasis] using hi⟩
    · exact ⟨stdBasis 3 0, by simpa [nakayama3Form, nakayama3Mul, stdBasis] using hi⟩

theorem penny : isSymmetricAlg (@pennyMul k _) (@pennyOne k _) (@pennyForm k _) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a; funext i; fin_cases i <;> simp [pennyMul] <;> ring
  · intro x y a; funext i; fin_cases i <;> simp [pennyMul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [pennyMul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [pennyMul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [pennyMul] <;> ring
  · intro x; constructor <;> funext i <;> fin_cases i <;> simp [pennyMul, pennyOne]
  · intro x a; simp [pennyForm]; ring
  · intro x y; simp [pennyForm]; ring
  · intro x y; simp [pennyForm, pennyMul]; ring
  · rintro x ⟨i, hi⟩
    fin_cases i
    · exact ⟨stdBasis 7 2, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 1, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 0, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 4, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 3, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 6, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩
    · exact ⟨stdBasis 7 5, by simpa [pennyForm, pennyMul, stdBasis] using hi⟩

theorem pennyIdem : (∀ i : Fin 7, stdBasis 7 0 i + stdBasis 7 3 i = (@pennyOne k _) i) ∧
       pennyMul (stdBasis 7 0) (stdBasis 7 0) = (stdBasis 7 0 : Fin 7 → k) ∧
       pennyMul (stdBasis 7 3) (stdBasis 7 3) = (stdBasis 7 3 : Fin 7 → k) ∧
       pennyMul (stdBasis 7 0 : Fin 7 → k) (stdBasis 7 3) = (fun _ => 0) ∧
       pennyMul (stdBasis 7 3 : Fin 7 → k) (stdBasis 7 0) = (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [stdBasis, pennyOne]
  all_goals (funext i; fin_cases i <;> simp [stdBasis, pennyMul])

theorem quat : isSymmetricAlg quatMul quatOne quatForm := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y a; funext i; fin_cases i <;> simp [quatMul] <;> ring
  · intro x y a; funext i; fin_cases i <;> simp [quatMul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [quatMul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [quatMul] <;> ring
  · intro x y z; funext i; fin_cases i <;> simp [quatMul] <;> ring
  · intro x; constructor <;> funext i <;> fin_cases i <;> simp [quatMul, quatOne]
  · intro x a; simp [quatForm]
  · intro x y; simp [quatForm]
  · intro x y; simp [quatForm, quatMul]; ring
  · rintro x ⟨i, hi⟩
    fin_cases i
    · exact ⟨stdBasis 4 0, by simpa [quatForm, quatMul, stdBasis] using hi⟩
    · exact ⟨fun j => - stdBasis 4 1 j, by simpa [quatForm, quatMul, stdBasis] using hi⟩
    · exact ⟨fun j => - stdBasis 4 2 j, by simpa [quatForm, quatMul, stdBasis] using hi⟩
    · exact ⟨fun j => - stdBasis 4 3 j, by simpa [quatForm, quatMul, stdBasis] using hi⟩

lemma normsq (x : Fin 4 → ℚ) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 → x = fun _ => 0 := by
  intro h
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  funext i; fin_cases i <;> simp [h0, h1, h2, h3]

theorem quatNZD (x y : Fin 4 → ℚ) : quatMul x y = (fun _ => 0) → x = (fun _ => 0) ∨ y = (fun _ => 0) := by
  intro h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp only [quatMul] at e0 e1 e2 e3
  have key : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) = 0 := by
    have : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) =
      (x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3) ^ 2 + (x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2) ^ 2
      + (x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1) ^ 2 + (x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0) ^ 2 := by ring
    rw [this, e0, e1, e2, e3]; ring
  rcases mul_eq_zero.mp key with h | h
  · exact Or.inl (normsq x h)
  · exact Or.inr (normsq y h)

theorem quatIdem (e : Fin 4 → ℚ) : quatMul e e = e → e = (fun _ => 0) ∨ e = quatOne := by
  intro h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp only [quatMul] at e0 e1 e2 e3
  by_cases hh : e 0 = 1 / 2
  · exfalso
    rw [hh] at e0
    nlinarith [sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3)]
  · have hne : 2 * e 0 - 1 ≠ 0 := by intro c; apply hh; linarith
    have z1 : e 1 = 0 := by
      have : (2 * e 0 - 1) * e 1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    have z2 : e 2 = 0 := by
      have : (2 * e 0 - 1) * e 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    have z3 : e 3 = 0 := by
      have : (2 * e 0 - 1) * e 3 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    rw [z1, z2, z3] at e0
    have : e 0 * (e 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with c | c
    · left; funext i; fin_cases i <;> simp [c, z1, z2, z3]
    · right; funext i; fin_cases i <;> simp [quatOne, z1, z2, z3] <;> linarith
end OMA.X178w5A

theorem OMA.solution : type_of% @OMA.S_mo_272841.main := by
  refine ⟨fun k _ n mulB oneB h => OMA.X178w5A.part1 n mulB oneB h,
    fun k _ => OMA.X178w5A.nak, fun k _ => ⟨OMA.X178w5A.penny, OMA.X178w5A.pennyIdem⟩,
    OMA.X178w5A.quat, OMA.X178w5A.quatNZD, OMA.X178w5A.quatIdem,
    OMA.X178w5A.part1 4 _ _ OMA.X178w5A.quat.1⟩
