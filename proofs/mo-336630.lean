import OMAStatements.S_mo_336630
import Mathlib

open OMA.S_mo_336630

namespace OMA.P_mo_336630

variable {k : Type} [CommRing k]

noncomputable def alg : RawLaurent k → AddMonoidAlgebra k Int
  | [] => 0
  | (d,c)::f => AddMonoidAlgebra.single d c + alg f

lemma alg_coeff (f : RawLaurent k) (m : Int) : (alg f).coeff m = lCoeff f m := by
  induction f with
  | nil => simp [alg, lCoeff]
  | cons x f ih =>
    obtain ⟨d,c⟩ := x
    simp only [alg, lCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ih]

lemma alg_append (f g : RawLaurent k) : alg (f ++ g) = alg f + alg g := by
  induction f with
  | nil => simp [alg]
  | cons x f ih => obtain ⟨d,c⟩ := x; simp [alg, ih, add_assoc]

lemma alg_row (d : Int) (c : k) (g : RawLaurent k) :
    alg (g.map fun t => (d + t.1, c * t.2)) = AddMonoidAlgebra.single d c * alg g := by
  induction g with
  | nil => simp [alg]
  | cons x g ih => obtain ⟨e,a⟩ := x; simp only [List.map_cons, Prod.fst, Prod.snd, alg, ih, mul_add, AddMonoidAlgebra.single_mul_single]

lemma alg_mul (f g : RawLaurent k) : alg (lMul f g) = alg f * alg g := by
  induction f with
  | nil => simp [alg, lMul]
  | cons x f ih =>
    obtain ⟨d,c⟩ := x
    change alg ((g.map fun t => (d + t.1, c * t.2)) ++ lMul f g) = _
    rw [alg_append, alg_row, ih, alg, add_mul]

lemma coeff_add (f g : RawLaurent k) (m : Int) :
    lCoeff (lAdd f g) m = lCoeff f m + lCoeff g m := by
  simp only [← alg_coeff, lAdd, alg_append, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

lemma coeff_neg (f : RawLaurent k) (m : Int) : lCoeff (lNeg f) m = -lCoeff f m := by
  induction f with
  | nil => simp [lNeg, lCoeff]
  | cons x f ih =>
    obtain ⟨d,c⟩ := x
    simp only [lNeg, List.map_cons, lCoeff] at ih ⊢
    rw [ih]
    split <;> simp [add_comm]

lemma coeff_filter (P : Int → Bool) (f : RawLaurent k) (m : Int) :
    lCoeff (f.filter fun t => P t.1) m = if P m then lCoeff f m else 0 := by
  induction f with
  | nil => simp [lCoeff]
  | cons x f ih =>
    obtain ⟨d,c⟩ := x
    by_cases h : d = m
    · subst d; cases hp : P m <;> simp [List.filter_cons, hp, lCoeff, ih]
    · cases hd : P d <;> cases hm : P m <;> simp [List.filter_cons, hd, hm, lCoeff, h, ih]

lemma reg_mul (f g : RawLaurent k) (hf : IsRegCuspU0 f) (hg : IsRegCuspU0 g) :
    IsRegCuspU0 (lMul f g) := by
  have aux (m : Int) (hm : m < 0 ∨ m = 1) : lCoeff (lMul f g) m = 0 := by
    rw [← alg_coeff, alg_mul, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro d hd
    rw [alg_coeff, alg_coeff]
    by_cases h : d < 0 ∨ d = 1
    · rcases h with h|h
      · rw [hf.1 d h, zero_mul]
      · rw [h, hf.2, zero_mul]
    · have hh : -d + m < 0 ∨ -d + m = 1 := by omega
      rcases hh with hh|hh
      · rw [hg.1 _ hh, mul_zero]
      · rw [hh, hg.2, mul_zero]
  exact ⟨fun m hm => aux m (.inl hm), aux 1 (.inr rfl)⟩

lemma domain [IsDomain k] (f g : RawLaurent k) (h : LEq (lMul f g) []) :
    LEq f [] ∨ LEq g [] := by
  have hz : alg f * alg g = 0 := by
    rw [← alg_mul]
    ext m
    simpa [alg_coeff, lCoeff] using h m
  rcases mul_eq_zero.mp hz with hf|hg
  · left; intro m; rw [← alg_coeff, hf]; simp [lCoeff]
  · right; intro m; rw [← alg_coeff, hg]; simp [lCoeff]

lemma surj {K : Type} [Field K] (p : K × K × K) (hp : OnCuspidalCubic p) :
    ∃ q : Option K, Proj2Eq p (nuCusp q) := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨hn,h⟩ := hp
  change y*y*z = x*x*x at h
  change x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 at hn
  by_cases hz : z = 0
  · subst z
    have hx : x = 0 := by simpa [mul_eq_zero] using h.symm
    have hy : y ≠ 0 := by simpa [hx] using hn
    exact ⟨none,y⁻¹,y, by simp [hy], by simp [nuCusp,hx], by simp [nuCusp,hy], by simp [nuCusp]⟩
  · by_cases hx : x = 0
    · subst x
      have hy : y = 0 := by simpa [hz, mul_eq_zero] using h
      exact ⟨some 0,z⁻¹,z, by simp [hz], by simp [nuCusp], by simp [nuCusp,hy], by simp [nuCusp,hz]⟩
    · have hs : (y/x)*(y/x) = z⁻¹*x := by
        field_simp
        linear_combination h
      refine ⟨some (y/x),z⁻¹,z,by simp [hz],hs,?_,by simp [nuCusp,hz]⟩
      change (y/x)*(y/x)*(y/x) = z⁻¹*y
      rw [hs]
      field_simp

lemma inj {K : Type} [Field K] (a b : Option K) (h : Proj2Eq (nuCusp a) (nuCusp b)) : a = b := by
  obtain ⟨u,v,hu,hx,hy,hz⟩ := h
  have un : u ≠ 0 := by intro e; simp [e] at hu
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => simp [nuCusp] at hz
  | some a =>
    cases b with
    | none =>
      have hz' : u = 0 := by simpa [nuCusp] using hz.symm
      exact (un hz').elim
    | some b =>
      simp [nuCusp] at hx hy hz
      subst u
      simp only [one_mul] at hx hy
      apply congrArg some
      by_cases ha : a = 0
      · subst a
        have hb : b = 0 := by simpa using hx
        exact hb.symm
      · have hb : b*b ≠ 0 := by rw [hx]; exact mul_ne_zero ha ha
        apply mul_left_cancel₀ hb
        calc
          b*b*a = a*a*a := by rw [hx]
          _ = b*b*b := hy.symm

lemma const_coeff (f : RawLaurent k) (hf : IsRegU0 f) (hg : IsRegU1 f) :
    LEq f (lMonomial (lCoeff f 0) 0) := by
  intro m
  rcases lt_trichotomy m 0 with h|h|h
  · simp [lMonomial, lCoeff, hf _ h, show 0 ≠ m by omega]
  · subst m; simp [lMonomial, lCoeff]
  · simp [lMonomial, lCoeff, hg _ h, show 0 ≠ m by omega]

lemma split_coeff (h : RawLaurent k) :
    ∃ f g : RawLaurent k, IsRegU0 f ∧ IsRegU1 g ∧ LEq h (lAdd f g) ∧ lCoeff f 1 = lCoeff h 1 := by
  refine ⟨h.filter (fun t => decide (0 ≤ t.1)), h.filter (fun t => decide (t.1 < 0)), ?_, ?_, ?_, ?_⟩
  · intro m hm; rw [coeff_filter (fun d => decide (0 ≤ d)) h m]; simp [show ¬ 0 ≤ m by omega]
  · intro m hm; rw [coeff_filter (fun d => decide (d < 0)) h m]; simp [show ¬ m < 0 by omega]
  · intro m; rw [coeff_add, coeff_filter (fun d => decide (0 ≤ d)) h m, coeff_filter (fun d => decide (d < 0)) h m]
    by_cases hm : m < 0 <;> simp [hm, show 0 ≤ m ↔ ¬ m < 0 by omega]
  · rw [coeff_filter (fun d => decide (0 ≤ d)) h 1]; simp

end OMA.P_mo_336630

open OMA.P_mo_336630

theorem OMA.solution : type_of% @OMA.S_mo_336630.main := by
  constructor
  · intro k _ hn hi
    letI : Nontrivial k := ⟨⟨1,0,hn⟩⟩
    letI : Field k := Field.ofIsUnitOrEqZero fun a => (hi a).elim Or.inr (fun h => Or.inl (isUnit_iff_exists_inv.mpr h))
    have cub (q : Option k) : OnCuspidalCubic (nuCusp q) := by
      cases q <;> simp [OnCuspidalCubic, IsNonZeroP2, nuCusp] <;> ring
    have cusp (h : RawLaurent k) : IsCuspCoboundary h ↔ lCoeff h 1 = 0 := by
      constructor
      · rintro ⟨f,g,hf,hg,he⟩
        rw [he 1, coeff_add, hf.2, hg 1 (by decide), add_zero]
      · intro hh
        obtain ⟨f,g,hf,hg,he,h1⟩ := split_coeff h
        exact ⟨f,g,⟨hf,h1.trans hh⟩,hg,he⟩
    refine ⟨⟨cub,surj,inj,?_,?_,?_⟩,⟨const_coeff,?_,?_,cusp,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
    · refine ⟨?_,?_⟩
      · intro m hm; simp [lMonomial,lCoeff,show (0:Int) ≠ m by omega]
      · simp [lMonomial,lCoeff]
    · intro f g hf hg
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,reg_mul f g hf hg⟩
      · intro m hm; simp [coeff_add,hf.1 m hm,hg.1 m hm]
      · simp [coeff_add,hf.2,hg.2]
      · intro m hm; simp [coeff_neg,hf.1 m hm]
      · simp [coeff_neg,hf.2]
    · intro f g _ _; exact domain f g
    · intro h
      obtain ⟨f,g,hf,hg,he,_⟩ := split_coeff h
      exact ⟨f,g,hf,hg,he⟩
    · intro f hf; exact const_coeff f hf.1
    · intro c; simp [lMonomial,lCoeff]
    · rw [cusp]; simp [lMonomial,lCoeff]
    · intro p
      constructor
      · rintro ⟨h0,h1⟩ m
        by_cases hm : m < 0
        · simpa [lCoeff] using h0 m hm
        · have hh := h1 (-m-2) (by omega)
          simpa [lCoeff, show -(-m-2+2) = m by omega] using hh
      · intro h
        exact ⟨fun m _ => h m,fun m _ => h _⟩
    · intro a b; simp [dualMul,gaEmbed, add_comm]
    · intro a b h; simpa [gaEmbed] using congrArg Prod.snd h
    · intro A Φ he hc p q hp hq
      obtain ⟨a,ha⟩ := surj p hp
      obtain ⟨b,hb⟩ := surj q hq
      exact (he _ _ ha).trans ((hc a b).trans (he _ _ hb).symm)
  · refine ⟨ZMod 3,inferInstance,one_ne_zero,?_⟩
    intro x
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr ⟨x⁻¹,mul_inv_cancel₀ h⟩
