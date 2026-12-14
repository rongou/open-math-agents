import OMAStatements.S_mo_125549
import Mathlib

-- Problem: mo-125549
-- Upstream: https://mathoverflow.net/questions/125549
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux125549

open OMA.S_mo_125549

abbrev Q4 (R : Type) := R × R × R × R

def bf {R : Type} [CommRing R] (x y : Q4 R) : R :=
  x.1 * y.2.2.1 + x.2.2.1 * y.1 + x.2.1 * y.2.2.2 + x.2.2.2 * y.2.1

def rf {R : Type} [CommRing R] (w x : Q4 R) : Q4 R :=
  (x.1 + bf x w * w.1, x.2.1 + bf x w * w.2.1, x.2.2.1 + bf x w * w.2.2.1,
    x.2.2.2 + bf x w * w.2.2.2)

def rfm (w x : Q4 ℤ) : Q4 ℤ :=
  (x.1 - bf x w * w.1, x.2.1 - bf x w * w.2.1, x.2.2.1 - bf x w * w.2.2.1,
    x.2.2.2 - bf x w * w.2.2.2)

def red (z : Q4 ℤ) : Q4 (ZMod 3) :=
  ((z.1 : ZMod 3), (z.2.1 : ZMod 3), (z.2.2.1 : ZMod 3), (z.2.2.2 : ZMod 3))

def embR (z : Q4 ℤ) : V ℝ := (![(z.1 : ℝ), (z.2.1 : ℝ)], ![(z.2.2.1 : ℝ), (z.2.2.2 : ℝ)])

theorem form_emb (x y : Q4 ℤ) : form (embR x) (embR y) = ((bf x y : ℤ) : ℝ) := by
  simp [form, embR, bf, Fin.sum_univ_two]; ring

theorem refl_neg (w z : Q4 ℤ) (h : bf w w = -2) :
    reflect (embR w) (embR z) = embR (rf w z) := by
  unfold reflect
  rw [form_emb, form_emb, h]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [embR, rf] <;> ring

theorem refl_pos (w z : Q4 ℤ) (h : bf w w = 2) :
    reflect (embR w) (embR z) = embR (rfm w z) := by
  unfold reflect
  rw [form_emb, form_emb, h]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [embR, rfm]

theorem red_rf (w z : Q4 ℤ) : red (rf w z) = rf (red w) (red z) := by
  simp [red, rf, bf]

theorem red_bf (w z : Q4 ℤ) : bf (red w) (red z) = ((bf w z : ℤ) : ZMod 3) := by
  simp [red, bf]

theorem lattice_emb {w : V ℝ} (hw : w ∈ lattice) : ∃ z : Q4 ℤ, w = embR z := by
  obtain ⟨x, rfl⟩ := hw
  refine ⟨(x.1 0, x.1 1, x.2 0, x.2 1), ?_⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [embed, embR]

theorem emb_mem (z : Q4 ℤ) : embR z ∈ lattice := by
  refine ⟨(![z.1, z.2.1], ![z.2.2.1, z.2.2.2]), ?_⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
    simp [embed, embR]

theorem embR_inj {x y : Q4 ℤ} (h : embR x = embR y) : x = y := by
  have h1 := congrFun (congrArg Prod.fst h) 0
  have h2 := congrFun (congrArg Prod.fst h) 1
  have h3 := congrFun (congrArg Prod.snd h) 0
  have h4 := congrFun (congrArg Prod.snd h) 1
  simp [embR] at h1 h2 h3 h4
  obtain ⟨a, b, c, d⟩ := x
  obtain ⟨a', b', c', d'⟩ := y
  simp_all

def Good : List (Q4 (ZMod 3)) :=
  [(0, 1, 0, 1), (0, 2, 0, 2), (1, 0, 1, 0), (1, 1, 2, 2), (1, 2, 2, 1), (2, 0, 2, 0),
    (2, 1, 1, 2), (2, 2, 1, 1)]

theorem closure : ∀ s ∈ Good, ∀ w : Q4 (ZMod 3), bf w w = 1 → rf w s ∈ Good := by
  decide +kernel

def Sz : Q4 ℤ := (-1, -1, -1, 0)
def Tz : Q4 ℤ := (-1, -1, 0, -1)

theorem main_inv : ∀ roots : List (V ℝ), (∀ w ∈ roots, w ∈ lattice ∧ form w w = -2) →
    ∃ z1 : Q4 ℤ, action roots (embR (1, 0, 1, 0)) = embR z1 ∧ red z1 ∈ Good := by
  intro roots
  induction roots with
  | nil =>
    intro _
    exact ⟨_, rfl, by decide +kernel⟩
  | cons w ws ih =>
    intro h
    obtain ⟨z1, h1, hG⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    obtain ⟨hwl, hwf⟩ := h w List.mem_cons_self
    obtain ⟨wz, rfl⟩ := lattice_emb hwl
    rw [form_emb] at hwf
    have hb : bf wz wz = -2 := by exact_mod_cast hwf
    have hb3 : bf (red wz) (red wz) = 1 := by
      rw [red_bf, hb]; decide
    have hstep := closure _ hG (red wz) hb3
    refine ⟨rf wz z1, ?_, ?_⟩
    · change reflect (embR wz) (action ws _) = _
      rw [h1, refl_neg _ _ hb]
    · rw [red_rf]
      exact hstep

theorem act_ST (z : Q4 ℤ) : action [embR Sz, embR Tz] (embR z) = embR (rfm Sz (rfm Tz z)) := by
  change reflect (embR Sz) (reflect (embR Tz) (embR z)) = _
  rw [refl_pos Tz _ (by decide), refl_pos Sz _ (by decide)]

theorem invol (z : Q4 ℤ) : rfm Sz (rfm Tz (rfm Tz (rfm Sz z))) = z := by
  obtain ⟨a, b, c, d⟩ := z
  simp only [rfm, bf, Sz, Tz, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

end OMA.Aux125549

open OMA.S_mo_125549 OMA.Aux125549 in
theorem OMA.solution : type_of% @OMA.S_mo_125549.main := by
  refine ⟨embR Sz, embR Tz, emb_mem _, emb_mem _, ?_, ?_, ?_, ?_⟩
  · rw [form_emb]; norm_num [bf, Sz]
  · rw [form_emb]; norm_num [bf, Tz]
  · apply Set.eq_of_subset_of_subset
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := lattice_emb hx
      rw [act_ST]
      exact emb_mem _
    · intro y hy
      obtain ⟨z, rfl⟩ := lattice_emb hy
      refine ⟨embR (rfm Tz (rfm Sz z)), emb_mem _, ?_⟩
      rw [act_ST, invol]
  · rintro ⟨roots, hr, heq⟩
    obtain ⟨z1, h1, hG⟩ := main_inv roots hr
    rw [heq, act_ST] at h1
    have e1 := embR_inj h1
    subst e1
    revert hG
    decide +kernel
