import OMAStatements.S_mo_364375
import Mathlib

open OMA.S_mo_364375
open scoped BigOperators

namespace OMA.P_mo_364375
variable (D : BruhatTitsData)

instance : Group D.N := by
  letI : Mul D.N := ⟨D.mul⟩
  letI : One D.N := ⟨D.one⟩
  letI : Inv D.N := ⟨D.inv⟩
  exact Group.ofLeftAxioms D.mul_assoc D.one_mul D.inv_mul

instance : Group D.W := by
  letI : Mul D.W := ⟨D.wmul⟩
  letI : One D.W := ⟨D.wone⟩
  letI : Inv D.W := ⟨D.winv⟩
  exact Group.ofLeftAxioms D.wmul_assoc D.wone_mul D.winv_mul

instance : AddCommGroup D.V := by
  letI : Add D.V := ⟨D.vadd⟩
  letI : Zero D.V := ⟨D.vzero⟩
  letI : Neg D.V := ⟨D.vneg⟩
  exact { AddGroup.ofLeftAxioms D.vadd_assoc D.vzero_add
    (fun v => (D.vadd_comm _ _).trans (D.vadd_neg v)) with
    add_comm := D.vadd_comm }

instance : Fintype D.W := by
  letI := D.wDecEq
  exact ⟨D.wElems.toFinset, fun w => List.mem_toFinset.mpr (D.wElems_complete w)⟩

def p : D.N →* D.W where
  toFun := D.proj
  map_mul' := D.proj_mul
  map_one' := by
    have h : D.proj D.one = D.proj D.one * D.proj D.one :=
      (congrArg D.proj (D.one_mul D.one)).symm.trans (D.proj_mul _ _)
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)

def a (w : D.W) : D.V →+ D.V where
  toFun := D.wAct w
  map_add' := D.wAct_add w
  map_zero' := by
    have h : D.wAct w 0 = D.wAct w 0 + D.wAct w 0 :=
      (congrArg (D.wAct w) (D.vzero_add D.vzero)).symm.trans (D.wAct_add _ _ _)
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] lemma a_one (v : D.V) : a D 1 v = v := D.wAct_one v
lemma a_mul (g h : D.W) (v : D.V) : a D (g*h) v = a D g (a D h v) := D.wAct_mul g h v

lemma ns (m : ℕ) (v : D.V) : m • v = natVSMul D.vadd D.vzero m v := by
  induction m with
  | zero => rfl
  | succ m ih => rw [succ_nsmul, ih]; rfl

lemma cardpos : 0 < Fintype.card D.W := by
  letI : Nonempty D.W := ⟨D.wone⟩
  exact Fintype.card_pos

lemma scale_inj {x y : D.V} (h : Fintype.card D.W • x = Fintype.card D.W • y) : x = y := by
  apply sub_eq_zero.mp
  apply D.vadd_torsion_free _ (cardpos D)
  rw [← ns D, nsmul_sub, h, sub_self]
  rfl

def mean (f : D.W → D.V) : D.V :=
  D.vdiv (Fintype.card D.W) (cardpos D) (∑ w, f w)

lemma mean_spec (f : D.W → D.V) : Fintype.card D.W • mean D f = ∑ w, f w := by
  rw [ns]
  exact D.vdiv_mul _ _ _

lemma mean_eq (f : D.W → D.V) (x : D.V)
    (h : Fintype.card D.W • x = ∑ w, f w) : mean D f = x :=
  scale_inj D ((mean_spec D f).trans h.symm)

lemma sum_shift (f : D.W → D.V) (g : D.W) :
    (∑ w : D.W, f (g*w)) = ∑ w, f w :=
  Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ (fun _ => rfl)

lemma nu_eq (x y : D.N) (hx : p D x = 1) (hy : p D y = 1) (h : x = y) :
    D.nu x hx = D.nu y hy := by subst y; rfl

variable (s : D.W → D.N) (hs : ∀ w, p D (s w) = w)

def k (n : D.N) (w : D.W) : D.N := n * s w * (s (p D n * w))⁻¹

lemma k_mem (hs : ∀ w, p D (s w) = w) (n : D.N) (w : D.W) : p D (k D s n w) = 1 := by
  simp [k, hs]

def c (hs : ∀ w, p D (s w) = w) (n : D.N) (w : D.W) : D.V := D.nu (k D s n w) (k_mem D s hs n w)

lemma c_torus (t : D.N) (ht : p D t = 1) (w : D.W) : c D s hs t w = D.nu t ht := by
  apply nu_eq D
  simp [k, ht]

lemma c_mul (n m : D.N) (w : D.W) :
    c D s hs (n*m) w = c D s hs n (p D m*w) + a D (p D n) (c D s hs m w) := by
  have h₁ := k_mem D s hs m w
  have h₂ := k_mem D s hs n (p D m*w)
  have hc : p D (n * k D s m w * n⁻¹) = 1 := by simp [h₁]
  have hp : p D ((n * k D s m w * n⁻¹) * k D s n (p D m*w)) = 1 := by simp [hc,h₂]
  have he : k D s (n*m) w = (n * k D s m w * n⁻¹) * k D s n (p D m*w) := by
    simp only [k, map_mul, mul_assoc]
    group
  calc
    _ = D.nu _ hp := nu_eq D _ _ _ _ he
    _ = D.nu _ hc + D.nu _ h₂ := D.nu_mul _ _ _ _ _
    _ = _ := by rw [add_comm]; congr 1; exact D.nu_conj n _ h₁ hc

def b (hs : ∀ w, p D (s w) = w) (n : D.N) := mean D (c D s hs n)

lemma b_mul (n m : D.N) : b D s hs (n*m) = b D s hs n + a D (p D n) (b D s hs m) := by
  apply mean_eq
  rw [nsmul_add, ← map_nsmul, show Fintype.card D.W • b D s hs n = ∑ w, c D s hs n w from mean_spec D _, show Fintype.card D.W • b D s hs m = ∑ w, c D s hs m w from mean_spec D _, map_sum]
  simp only [c_mul, Finset.sum_add_distrib, sum_shift]

lemma b_torus (t : D.N) (ht : p D t = 1) : b D s hs t = D.nu t ht := by
  apply mean_eq
  simp [c_torus D s hs t ht]

def build (hs : ∀ w, p D (s w) = w) : AffineAction D where
  act n v := a D (p D n) v + b D s hs n
  act_one v := by
    change a D (p D 1) v + b D s hs 1 = v
    have h := b_mul D s hs (1 : D.N) 1
    simp only [one_mul, map_one, a_one] at h
    have h' : b D s hs 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    simp [h']
  act_mul n m v := by
    change a D (p D (n*m)) v + b D s hs (n*m) = _
    simp only [map_mul, a_mul, b_mul, map_add]
    abel
  is_affine_lin n v := by
    change a D (p D n) v + b D s hs n = a D (p D n) v + (a D (p D n) 0 + b D s hs n)
    simp
  torus_trans t ht v := by
    change a D (p D t) v + b D s hs t = v + D.nu t ht
    rw [b_torus D s hs t ht, show p D t = 1 from ht, a_one]

lemma affine_form (r : AffineAction D) (n : D.N) (v : D.V) :
    r.act n v = a D (p D n) v + r.act n 0 := r.is_affine_lin n v

lemma kernel (r : AffineAction D) (n : D.N) :
    (∀ v, r.act n v = v) ↔ InMaxCompact D n := by
  constructor
  · intro h
    have hz := h 0
    have hp : p D n = 1 := D.wAct_faithful _ (fun v => by
      have he := h v
      rw [affine_form, hz, add_zero] at he
      exact he)
    refine ⟨hp, ?_⟩
    have ht := r.torus_trans n hp D.vzero
    change r.act n 0 = 0 + D.nu n hp at ht
    change D.nu n hp = 0
    simpa [hz] using ht.symm
  · rintro ⟨ht,hz⟩ v
    have he := r.torus_trans n ht v
    change r.act n v = v + D.nu n ht at he
    change D.nu n ht = 0 at hz
    simpa [hz] using he

lemma unique_up_to (hs : ∀ w, p D (s w) = w) (r₁ r₂ : AffineAction D) :
    ∃ v₀ : D.V,
      (∀ n v, r₂.act n v = D.vadd (r₁.act n (D.vadd v (D.vneg v₀))) v₀) ∧
      ((∀ u : D.V, (∀ w : D.W, D.wAct w u = u) → u = D.vzero) →
       ∀ v₁ : D.V, (∀ n v, r₂.act n v = D.vadd (r₁.act n (D.vadd v (D.vneg v₁))) v₁) → v₁ = v₀) := by
  let d := fun n : D.N => r₂.act n 0 - r₁.act n 0
  have dm (n m : D.N) : d (n*m) = d n + a D (p D n) (d m) := by
    change r₂.act (D.mul n m) 0 - r₁.act (D.mul n m) 0 = _
    rw [r₂.act_mul, r₁.act_mul, affine_form D r₂ n, affine_form D r₁ n]
    simp only [d, map_sub]
    abel
  have dt (t : D.N) (ht : p D t = 1) : d t = 0 := by
    dsimp [d]
    rw [r₂.torus_trans t ht, r₁.torus_trans t ht, sub_self]
  have dn (n : D.N) (w : D.W) : d (n*s w) = d (s (p D n*w)) := by
    have he : n*s w = k D s n w * s (p D n*w) := by simp [k]
    rw [he, dm, dt _ (k_mem D s hs n w), k_mem D s hs n w, a_one, zero_add]
  let v₀ := mean D (fun w => d (s w))
  have hdiff (n : D.N) : d n = v₀ - a D (p D n) v₀ := by
    apply scale_inj D
    have h : (∑ w : D.W, d (n*s w)) = ∑ w, d (s w) := by
      calc
        _ = ∑ w, d (s (p D n*w)) := Finset.sum_congr rfl (fun w _ => dn n w)
        _ = _ := sum_shift D (fun w => d (s w)) (p D n)
    simp only [dm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at h
    calc
      Fintype.card D.W • d n = (∑ w, d (s w)) - ∑ w, a D (p D n) (d (s w)) := eq_sub_of_add_eq h
      _ = Fintype.card D.W • (v₀ - a D (p D n) v₀) := by
        rw [nsmul_sub, ← map_nsmul, show Fintype.card D.W • v₀ = ∑ w, d (s w) from mean_spec D _, map_sum]
  have conj (x : D.V) (h : ∀ n, d n = x - a D (p D n) x) (n : D.N) (v : D.V) :
      r₂.act n v = D.vadd (r₁.act n (D.vadd v (D.vneg x))) x := by
    change r₂.act n v = r₁.act n (v + -x) + x
    rw [affine_form D r₂ n, affine_form D r₁ n, map_add, map_neg]
    have he : r₂.act n 0 = x - a D (p D n) x + r₁.act n 0 := sub_eq_iff_eq_add.mp (h n)
    rw [he]
    abel
  refine ⟨v₀, conj _ hdiff, ?_⟩
  intro hf v₁ h₁
  have he (n : D.N) : d n = v₁ - a D (p D n) v₁ := by
    have hh := h₁ n D.vzero
    change r₂.act n 0 = r₁.act n (0 + -v₁) + v₁ at hh
    rw [zero_add, affine_form D r₁ n, map_neg] at hh
    simp only [d, hh]
    abel
  apply sub_eq_zero.mp
  apply hf
  intro w
  obtain ⟨n, hn⟩ := D.proj_surj w
  change p D n = w at hn
  have hh := (he n).symm.trans (hdiff n)
  rw [hn] at hh
  change a D w (v₁-v₀) = v₁-v₀
  rw [map_sub]
  have hsum := congrArg (fun z : D.V => z + (a D w v₁ - v₀)) hh
  change v₁ - a D w v₁ + (a D w v₁ - v₀) = v₀ - a D w v₀ + (a D w v₁ - v₀) at hsum
  calc
    a D w v₁ - a D w v₀ = v₀ - a D w v₀ + (a D w v₁ - v₀) := by abel
    _ = v₁ - a D w v₁ + (a D w v₁ - v₀) := hsum.symm
    _ = v₁ - v₀ := by abel

lemma section_property (hs : ∀ w, p D (s w) = w) (hc : ∀ g h : D.W, InMaxCompact D (D.mul (D.mul (s g) (s h)) (D.inv (s (D.wmul g h))))) :
    ∀ w : D.W, b D s hs (s w) = 0 := by
  intro w
  apply mean_eq
  have h (x : D.W) : c D s hs (s w) x = 0 := by
    obtain ⟨ht,hz⟩ := hc w x
    have he : k D s (s w) x = s w * s x * (s (w*x))⁻¹ := by simp [k, hs]
    exact (nu_eq D _ _ _ ht he).trans hz
  simp [h]
end OMA.P_mo_364375

open OMA.P_mo_364375

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_364375.main := by
  intro D
  classical
  let s : D.W → D.N := fun w => Classical.choose (D.proj_surj w)
  have hs (w : D.W) : p D (s w) = w := Classical.choose_spec (D.proj_surj w)
  refine ⟨⟨build D s hs, kernel D _⟩, fun r₁ r₂ => unique_up_to D s hs r₁ r₂, ?_⟩
  intro t ht hc
  change ∀ w, p D (t w) = w at ht
  have hb := section_property D t ht hc
  refine ⟨build D t ht, ?_, ?_⟩
  · intro w
    change a D (p D (t w)) 0 + b D t ht (t w) = 0
    simp [hb]
  · intro n hn w v
    change p D n = 1 at hn
    change a D (p D (n*t w)) v + b D t ht (n*t w) = a D w v + D.nu n hn
    rw [b_mul, b_torus D t ht n hn, hb, map_zero, add_zero, map_mul, show p D n = 1 from hn, ht, one_mul]
