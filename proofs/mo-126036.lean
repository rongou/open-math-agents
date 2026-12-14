import OMAStatements.S_mo_126036
import Mathlib

-- Problem: mo-126036
-- Upstream: https://mathoverflow.net/questions/126036
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_126036
open OMA.S_mo_126036

theorem listSum_eq {L : Type} [AddMonoid L] (l : List L) : listSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listSum, ih]

def fieldHom {Γ L : Type} [Field L] {g : FiniteGroup Γ}
    (F : GaloisFieldAction Γ L g) (s : Γ) : L →+* L where
  toFun := F.act s
  map_zero' := F.act_zero s
  map_one' := F.act_one_elem s
  map_add' := F.act_add s
  map_mul' := F.act_mul s

theorem left_perm {Γ : Type} (g : FiniteGroup Γ) (s : Γ) :
    (g.elems.map (g.mul s)).Perm g.elems := by
  have cancel (x : Γ) : g.mul (g.inv s) (g.mul s x) = x := by
    rw [← g.mul_assoc, g.inv_mul_cancel, g.one_mul]
  have inj : Function.Injective (g.mul s) := by
    intro x y h
    simpa only [cancel] using congrArg (g.mul (g.inv s)) h
  apply (List.perm_ext_iff_of_nodup (g.nodup_elems.map inj) g.nodup_elems).2
  intro x
  constructor
  · intro _
    exact g.mem_elems x
  · intro _
    apply List.mem_map.mpr
    exact ⟨g.mul (g.inv s) x, g.mem_elems _, by
      rw [← g.mul_assoc, g.mul_inv_cancel, g.one_mul]⟩

theorem shift_sum {Γ L : Type} [AddCommMonoid L] (g : FiniteGroup Γ)
    (s : Γ) (f : Γ → L) :
    (g.elems.map (fun t => f (g.mul s t))).sum = (g.elems.map f).sum := by
  simpa only [List.map_map, Function.comp_def] using ((left_perm g s).map f).sum_eq

theorem add_h90 (Γ L : Type) [Field L] (g : FiniteGroup Γ)
    (F : GaloisFieldAction Γ L g) (θ : L)
    (hθ : listSum (g.elems.map (fun t => F.act t θ)) = 1) :
    TrivialH1 (addGalAction F) := by
  intro c hc
  change ∀ s t, c (g.mul s t) = c s + F.act s (c t) at hc
  let f : Γ → L := fun t => c t * F.act t θ
  let S : L := (g.elems.map f).sum
  refine ⟨-S, ?_⟩
  intro s
  change c s = -(-S) + F.act s (-S)
  have hs : S = c s + F.act s S := by
    calc
      S = (g.elems.map (fun t => f (g.mul s t))).sum := (shift_sum g s f).symm
      _ = (g.elems.map (fun t => c s * F.act (g.mul s t) θ +
          F.act s (f t))).sum := by
        congr 1
        apply List.map_congr_left
        intro t _
        simp only [f, hc, F.act_mul_group, F.act_mul, add_mul]
      _ = c s + F.act s S := by
        rw [List.sum_map_add, List.sum_map_mul_left]
        rw [shift_sum g s (fun t => F.act t θ), ← listSum_eq, hθ, mul_one]
        congr 1
        change _ = fieldHom F s ((g.elems.map f).sum)
        rw [map_list_sum, List.map_map]
        rfl
  have hn : F.act s (-S) = -F.act s S := (fieldHom F s).map_neg S
  rw [neg_neg, hn]
  linear_combination -hs

theorem mul_h90 (Γ L : Type) [Field L] (g : FiniteGroup Γ)
    (F : GaloisFieldAction Γ L g) (c : Γ → {x : L // x ≠ 0})
    (hc : IsOneCocycle (unitGalAction F) c) (θ : L)
    (hθ : listSum (g.elems.map (fun t => (c t).1 * F.act t θ)) ≠ 0) :
    IsOneCoboundary (unitGalAction F) c := by
  let f : Γ → L := fun t => (c t).1 * F.act t θ
  let S : L := (g.elems.map f).sum
  have hS : S ≠ 0 := by simpa only [listSum_eq] using hθ
  have hcc (s t : Γ) : (c (g.mul s t)).1 = (c s).1 * F.act s (c t).1 :=
    congrArg Subtype.val (hc s t)
  have hs (s : Γ) : S = (c s).1 * F.act s S := by
    calc
      S = (g.elems.map (fun t => f (g.mul s t))).sum := (shift_sum g s f).symm
      _ = (g.elems.map (fun t => (c s).1 * F.act s (f t))).sum := by
        congr 1
        apply List.map_congr_left
        intro t _
        simp only [f, hcc, F.act_mul_group, F.act_mul, mul_assoc]
      _ = (c s).1 * F.act s S := by
        rw [List.sum_map_mul_left]
        congr 1
        change _ = fieldHom F s ((g.elems.map f).sum)
        rw [map_list_sum, List.map_map]
        rfl
  refine ⟨⟨S⁻¹, inv_ne_zero hS⟩, ?_⟩
  intro s
  apply Subtype.ext
  change (c s).1 = (S⁻¹)⁻¹ * F.act s S⁻¹
  have hi : F.act s S⁻¹ = (F.act s S)⁻¹ := map_inv₀ (fieldHom F s) S
  have hne : F.act s S ≠ 0 := by
    change (fieldHom F s) S ≠ 0
    simpa only [map_zero] using (fieldHom F s).injective.ne hS
  rw [inv_inv, hi]
  calc
    (c s).1 = ((c s).1 * F.act s S) * (F.act s S)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
    _ = S * (F.act s S)⁻¹ := by rw [← hs s]

abbrev actionGroup {Γ G : Type} {g : FiniteGroup Γ} (A : GalAction Γ G g) : Group G where
  mul := A.mul
  one := A.one
  inv := A.inv
  mul_assoc := A.mul_assoc
  one_mul := A.one_mul
  mul_one := A.mul_one
  inv_mul_cancel := A.inv_mul_cancel

theorem ses_h1 {Γ N E Q : Type} {g : FiniteGroup Γ}
    (AN : GalAction Γ N g) (AE : GalAction Γ E g) (AQ : GalAction Γ Q g)
    (ses : GalSES AN AE AQ) (hN : TrivialH1 AN) (hQ : TrivialH1 AQ) :
    TrivialH1 AE := by
  classical
  let : Group N := actionGroup AN
  let : Group E := actionGroup AE
  let : Group Q := actionGroup AQ
  let inc : N →* E := MonoidHom.mk' ses.incl ses.incl_mul
  let proj : E →* Q := MonoidHom.mk' ses.proj ses.proj_mul
  let actN (s : Γ) : N →* N := MonoidHom.mk' (AN.act s) (AN.act_mul_elem s)
  let actE (s : Γ) : E →* E := MonoidHom.mk' (AE.act s) (AE.act_mul_elem s)
  let actQ (s : Γ) : Q →* Q := MonoidHom.mk' (AQ.act s) (AQ.act_mul_elem s)
  have ia (s : Γ) (n : N) : inc (actN s n) = actE s (inc n) := ses.incl_act s n
  have pa (s : Γ) (e : E) : proj (actE s e) = actQ s (proj e) := ses.proj_act s e
  have aa (s t : Γ) (e : E) : actE (g.mul s t) e = actE s (actE t e) :=
    AE.act_mul_group s t e
  intro c hc
  change ∀ s t, c (g.mul s t) = c s * actE s (c t) at hc
  have hpc : IsOneCocycle AQ (fun s => proj (c s)) := by
    intro s t
    change proj (c (g.mul s t)) = proj (c s) * actQ s (proj (c t))
    rw [hc, map_mul, pa]
  obtain ⟨q, hq⟩ := hQ _ hpc
  change ∀ s, proj (c s) = q⁻¹ * actQ s q at hq
  obtain ⟨e, he⟩ := ses.proj_surj q
  change proj e = q at he
  let d (s : Γ) : E := e * c s * (actE s e)⁻¹
  have hd (s : Γ) : proj (d s) = 1 := by
    simp only [d, map_mul, map_inv, pa, he, hq]
    group
  have hdc (s t : Γ) : d (g.mul s t) = d s * actE s (d t) := by
    simp only [d, hc, aa, map_mul, map_inv]
    group
  have hn (s : Γ) : ∃ n : N, inc n = d s := (ses.exact (d s)).1 (hd s)
  choose n hn using hn
  have hnc : IsOneCocycle AN n := by
    intro s t
    apply ses.incl_inj
    change inc (n (g.mul s t)) = inc (n s * actN s (n t))
    rw [map_mul, ia, hn, hn, hn, hdc]
  obtain ⟨b, hb⟩ := hN n hnc
  change ∀ s, n s = b⁻¹ * actN s b at hb
  refine ⟨inc b * e, ?_⟩
  intro s
  change c s = (inc b * e)⁻¹ * actE s (inc b * e)
  have h := hn s
  rw [hb, map_mul, map_inv, ia] at h
  change (inc b)⁻¹ * actE s (inc b) = e * c s * (actE s e)⁻¹ at h
  calc
    c s = e⁻¹ * (e * c s * (actE s e)⁻¹) * actE s e := by group
    _ = _ := by rw [← h, map_mul, mul_inv_rev]; group

theorem filtration_h1 {Γ L : Type} [Field L] {g : FiniteGroup Γ}
    {F : GaloisFieldAction Γ L g} (ha : TrivialH1 (addGalAction F))
    {U : Type} {AU : GalAction Γ U g} (h : UnipotentFiltered L F AU) :
    TrivialH1 AU := by
  induction h with
  | base A htriv =>
    intro c _
    refine ⟨A.one, fun s => ?_⟩
    exact (htriv _).trans (htriv _).symm
  | step ses _ ih => exact ses_h1 _ _ _ ses ih ha

end OMA.Aux_mo_126036

namespace OMA.Aux_mo_126036
open OMA.S_mo_126036
open scoped BigOperators

theorem dot_sum {r : Nat} (u v : Fin r → Int) :
    vecDot u v = ∑ i, u i * v i := by
  induction r with
  | zero => simp [vecDot]
  | succ r ih => rw [vecDot, Fin.sum_univ_succ, ih]

theorem comb_sum {m : Nat} (c a : Fin m → Int) :
    linComb c a = ∑ i, c i * a i := by
  induction m with
  | zero => simp [linComb]
  | succ m ih => rw [linComb, Fin.sum_univ_succ, ih]

theorem dot_append {r m : Nat} (u v : Fin r → Int) (a b : Fin m → Int) :
    vecDot (Fin.append u a) (Fin.append v b) = vecDot u v + vecDot a b := by
  simp [dot_sum, Fin.sum_univ_add]

def basis {m : Nat} (i j : Fin m) : Int := if i = j then 1 else 0

theorem comb_basis {m : Nat} (c : Fin m → Int) (j : Fin m) :
    linComb c (fun i => basis i j) = c j := by
  rw [comb_sum]
  simp [basis, mul_ite]

def rootExt {r m : Nat} (Ψ : RootDatum r m) : RootDatum (r + m) m where
  roots i := Fin.append (Ψ.roots i) (fun _ => 0)
  coroots i := Fin.append (Ψ.coroots i) (basis i)
  cartan_two i := by
    rw [dot_append, Ψ.cartan_two i]
    simp [dot_sum]

theorem rootExt_sc {r m : Nat} (Ψ : RootDatum r m) :
    IsSimplyConnectedCoroots (rootExt Ψ).coroots := by
  intro v k hk h
  obtain ⟨c, hc⟩ := h
  have cc (j : Fin m) : c j = k * v (Fin.natAdd r j) := by
    have h := hc (Fin.natAdd r j)
    simpa only [rootExt, Fin.append_right, comb_basis] using h.symm
  refine ⟨fun j => v (Fin.natAdd r j), fun j => ?_⟩
  apply mul_left_cancel₀ hk
  have hv : k * v j = linComb c (fun i => (rootExt Ψ).coroots i j) := hc j
  rw [hv, comb_sum, comb_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cc, mul_assoc]

theorem rootExt_kernel {r m : Nat} (w : Fin (r + m) → Int) :
    (∀ j : Fin r, w (Fin.castAdd m j) = 0) ↔
      ∃ t : Fin m → Int, Fin.append (fun _ : Fin r => 0) t = w := by
  constructor
  · intro h
    refine ⟨fun j => w (Fin.natAdd r j), ?_⟩
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, h]
    · rw [Fin.append_right]
  · rintro ⟨t, rfl⟩ j
    exact Fin.append_left _ _ _

end OMA.Aux_mo_126036

namespace OMA.Aux_mo_126036
open OMA.S_mo_126036
open Polynomial

noncomputable def polyVal {F : Type} [Field F] : List F → Polynomial F
  | [] => 0
  | a :: p => C a + X * polyVal p

theorem coeff_val {F : Type} [Field F] (p : List F) (i : Nat) :
    (polyVal p).coeff i = polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [polyVal, polyCoeff]
  | cons a p ih =>
    cases i with
    | zero => simp [polyVal, polyCoeff]
    | succ i => simp [polyVal, polyCoeff, coeff_X_mul, ih]

theorem val_add {F : Type} [Field F] (p q : List F) :
    polyVal (polyAdd p q) = polyVal p + polyVal q := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyVal]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyVal]
    | cons b q =>
      simp only [polyAdd, polyVal, ih, map_add, mul_add]
      abel

theorem val_smul {F : Type} [Field F] (a : F) (p : List F) :
    polyVal (polySmul a p) = C a * polyVal p := by
  induction p with
  | nil => simp [polySmul, polyVal]
  | cons b p ih =>
    simp only [polySmul, polyVal, ih, map_mul]
    ring

theorem val_mul {F : Type} [Field F] (p q : List F) :
    polyVal (polyMul p q) = polyVal p * polyVal q := by
  induction p with
  | nil => simp [polyMul, polyVal]
  | cons a p ih =>
    simp only [polyMul, val_add, val_smul, polyVal, ih, map_zero, zero_add]
    ring

def involHom {F : Type} [Field F] (I : FieldInvolution F) : F →+* F where
  toFun := I.σ
  map_zero' := I.map_zero
  map_one' := I.map_one
  map_add' := I.map_add
  map_mul' := I.map_mul

theorem val_map {F : Type} [Field F] (I : FieldInvolution F) (p : List F) :
    polyVal (polyMap I.σ p) = (polyVal p).map (involHom I) := by
  induction p with
  | nil => simp [polyMap, polyVal]
  | cons a p ih =>
    simp only [polyMap, polyVal, ih, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
    rfl

theorem val_ne_zero {F : Type} [Field F] (p : List F) (h : ¬ polyEquiv p []) :
    polyVal p ≠ 0 := by
  intro hz
  apply h
  intro i
  rw [← coeff_val, hz]
  simp [polyCoeff]

theorem val_eq {F : Type} [Field F] {p q : List F} (h : polyEquiv p q) :
    polyVal p = polyVal q := by
  ext i
  rw [coeff_val, coeff_val, h i]

theorem map_ne_zero_aux {F : Type} [Field F] (I : FieldInvolution F)
    (p : Polynomial F) (hp : p ≠ 0) : p.map (involHom I) ≠ 0 := by
  intro h
  apply hp
  ext i
  apply (involHom I).injective
  have h' := congrArg (fun z : Polynomial F => z.coeff i) h
  simpa only [coeff_map, coeff_zero, map_zero] using h'

theorem degree_map_aux {F : Type} [Field F] (I : FieldInvolution F)
    (p : Polynomial F) (hp : p ≠ 0) :
    (p.map (involHom I)).natTrailingDegree = p.natTrailingDegree := by
  let f := involHom I
  change (p.map f).natTrailingDegree = p.natTrailingDegree
  have hmp := map_ne_zero_aux I p hp
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_map]
    exact fun h => (coeff_natTrailingDegree_ne_zero.mpr hp) (f.injective (h.trans (map_zero f).symm))
  · apply natTrailingDegree_le_of_ne_zero
    intro h
    have hh := coeff_natTrailingDegree_ne_zero.mpr hmp
    apply hh
    rw [coeff_map, h, map_zero]

theorem norm_obstruction (F : Type) [Field F] (I : FieldInvolution F) :
    IsRatInvariant I ([0, 1], [1]) ∧ ¬ IsRatNorm I ([0, 1], [1]) := by
  constructor
  · unfold IsRatInvariant
    simp only [polyMap, I.map_zero, I.map_one]
    intro i
    rfl
  · rintro ⟨p, q, hp, hq, he⟩
    have h := val_eq he
    change polyVal (polyMul [0, 1] (polyMul q (polyMap I.σ q))) =
      polyVal (polyMul (polyMul p (polyMap I.σ p)) [1]) at h
    simp only [val_mul, val_map, polyVal, map_zero, map_one, mul_zero, add_zero,
      zero_add, mul_one] at h
    have hp' := val_ne_zero p hp
    have hq' := val_ne_zero q hq
    have hpm := map_ne_zero_aux I _ hp'
    have hqm := map_ne_zero_aux I _ hq'
    have hd := congrArg (fun z : Polynomial F => z.natTrailingDegree) h
    rw [natTrailingDegree_mul X_ne_zero (mul_ne_zero hq' hqm), natTrailingDegree_X,
      natTrailingDegree_mul hq' hqm, natTrailingDegree_mul hp' hpm,
      degree_map_aux I _ hq', degree_map_aux I _ hp'] at hd
    omega

end OMA.Aux_mo_126036

open OMA.S_mo_126036 OMA.Aux_mo_126036 in
theorem OMA.solution : type_of% @OMA.S_mo_126036.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro Γ L _ _ g F hθ
    obtain ⟨θ, hθ⟩ := hθ
    have ha := add_h90 Γ L g F θ hθ
    exact ⟨ha, fun _ _ _ AN AE AQ ses hn hq => ses_h1 AN AE AQ ses hn hq,
      fun _ _ h => filtration_h1 ha h⟩
  · intro Γ L _ _ g F c hc hθ
    obtain ⟨θ, hθ⟩ := hθ
    exact mul_h90 Γ L g F c hc θ hθ
  · intro D h2 h1
    have hs (x : D.H1XG) : ∃ y : D.H1XtG, D.piX y = x :=
      D.exactX x (h2 _)
    refine ⟨hs, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := hs x
    rw [D.comm, h1 (D.restG y), D.piK_base]
  · intro r m Ψ
    refine ⟨rootExt Ψ, fun w j => w (Fin.castAdd m j),
      fun t => Fin.append (fun _ : Fin r => 0) t, ?_, ?_, ?_, ?_, ?_, ?_, rootExt_sc Ψ⟩
    · intro v
      refine ⟨Fin.append v (fun _ : Fin m => 0), ?_⟩
      funext j
      exact Fin.append_left _ _ _
    · intro t1 t2 h
      funext j
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd r j)
    · exact rootExt_kernel
    · intro i
      funext j
      exact Fin.append_left _ _ _
    · intro i t
      simp only [rootExt, dot_append]
      simp [dot_sum]
    · intro i j
      simp only [rootExt, dot_append]
      simp [dot_sum]
  · intro F _ _ I
    exact norm_obstruction F I
