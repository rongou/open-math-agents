import OMAStatements.S_mo_51393

open OMA.S_mo_51393

namespace OMA.P_mo_51393

lemma sub_t {A : Type} (f g : A → Word A) (j : A) :
    sub f g (FreeGroup.of (true, j)) = g j := by
  simp [sub]

lemma sub_f {A : Type} (f g : A → Word A) (j : A) :
    sub f g (FreeGroup.of (false, j)) = f j := by
  simp [sub]

lemma unit_pow (w : FreeGroup Unit) : ∃ k : ℤ, w = FreeGroup.of () ^ k := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp⟩
  | of u => exact ⟨1, by cases u; simp⟩
  | inv_of u _ => exact ⟨-1, by cases u; simp⟩
  | mul x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by rw [zpow_add]⟩

def chi : FreeGroup Unit →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

lemma chi_pow (k : ℤ) : chi (FreeGroup.of () ^ k) = Multiplicative.ofAdd k := by
  simp only [chi, map_zpow, FreeGroup.lift_apply_of]
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one]

lemma chi_inj : Function.Injective chi := by
  intro a b h
  obtain ⟨k, rfl⟩ := unit_pow a
  obtain ⟨l, rfl⟩ := unit_pow b
  rw [chi_pow, chi_pow] at h
  have : k = l := by simpa using h
  rw [this]

lemma left_hom :
    chi.comp (sub (fun _ => (FreeGroup.of ())⁻¹) FreeGroup.of) =
      (chi.comp (sub FreeGroup.of (fun _ => 1)))⁻¹ * chi.comp (sub (fun _ => 1) FreeGroup.of) := by
  apply FreeGroup.ext_hom
  rintro ⟨b, u⟩
  cases b <;> simp [sub]

lemma right_hom :
    chi.comp (sub FreeGroup.of (fun _ => (FreeGroup.of ())⁻¹)) =
      chi.comp (sub FreeGroup.of (fun _ => 1)) * (chi.comp (sub (fun _ => 1) FreeGroup.of))⁻¹ := by
  apply FreeGroup.ext_hom
  rintro ⟨b, u⟩
  cases b <;> simp [sub]

abbrev ax : Word (Bool × Bool) := FreeGroup.of (false, false)
abbrev bx : Word (Bool × Bool) := FreeGroup.of (true, false)
abbrev ay : Word (Bool × Bool) := FreeGroup.of (false, true)
abbrev by' : Word (Bool × Bool) := FreeGroup.of (true, true)

def cx : Word (Bool × Bool) := ax * bx
def cy : Word (Bool × Bool) :=
  ay * by' * (ax * by' * ax⁻¹ * by'⁻¹) * (ay * by' * ay⁻¹ * by'⁻¹)

def cc : Comult Bool := fun i => cond i cy cx

def pi : FreeGroup Bool →* DihedralGroup 3 :=
  FreeGroup.lift (fun b => cond b (DihedralGroup.sr 0) (DihedralGroup.r 1))

lemma pi_t : pi (FreeGroup.of true) = DihedralGroup.sr 0 := by simp [pi]
lemma pi_f : pi (FreeGroup.of false) = DihedralGroup.r 1 := by simp [pi]

lemma noL : ∀ u v : DihedralGroup 3,
    ¬ (v * DihedralGroup.sr 0 * (u * DihedralGroup.sr 0 * u⁻¹ * (DihedralGroup.sr 0)⁻¹) *
      (v * DihedralGroup.sr 0 * v⁻¹ * (DihedralGroup.sr 0)⁻¹) = 1 ∧
      u * DihedralGroup.r 1 = 1) := by
  decide

lemma noR : ∀ v : DihedralGroup 3,
    ¬ (DihedralGroup.sr 0 * v * (DihedralGroup.r 1 * v * (DihedralGroup.r 1)⁻¹ * v⁻¹) *
      (DihedralGroup.sr 0 * v * (DihedralGroup.sr 0)⁻¹ * v⁻¹) = 1) := by
  decide

end OMA.P_mo_51393

open OMA.P_mo_51393 in
theorem OMA.solution : type_of% @OMA.S_mo_51393.main := by
  refine ⟨fun c hc => ⟨⟨fun _ => (FreeGroup.of ())⁻¹, fun i => ?_⟩,
    ⟨fun _ => (FreeGroup.of ())⁻¹, fun i => ?_⟩⟩, ⟨cc, ?_, ?_, ?_⟩⟩
  · apply chi_inj
    have h := congrArg (fun φ : FreeGroup (Bool × Unit) →* Multiplicative ℤ => φ (c i)) left_hom
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply] at h
    rw [h, (hc i).1, (hc i).2]
    simp
  · apply chi_inj
    have h := congrArg (fun φ : FreeGroup (Bool × Unit) →* Multiplicative ℤ => φ (c i)) right_hom
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply] at h
    rw [h, (hc i).1, (hc i).2]
    simp
  · intro i
    cases i <;> simp [cc, cx, cy, map_mul, map_inv, sub_t, sub_f]
  · rintro ⟨f, hf⟩
    have h1 : sub f FreeGroup.of cx = 1 := hf false
    have h2 : sub f FreeGroup.of cy = 1 := hf true
    simp only [cx, cy, map_mul, map_inv, sub_t, sub_f] at h1 h2
    have g1 := congrArg pi h1
    have g2 := congrArg pi h2
    simp only [map_mul, map_inv, map_one, pi_t, pi_f] at g1 g2
    exact noL (pi (f false)) (pi (f true)) ⟨g2, g1⟩
  · rintro ⟨f, hf⟩
    have h2 : sub FreeGroup.of f cy = 1 := hf true
    simp only [cy, map_mul, map_inv, sub_t, sub_f] at h2
    have g2 := congrArg pi h2
    simp only [map_mul, map_inv, map_one, pi_t, pi_f] at g2
    exact noR (pi (f true)) g2
