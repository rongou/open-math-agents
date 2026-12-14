import OMAStatements.S_mo_479362
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_479362.Pf

instance hz (C : DGCat) (X Y : C.Obj) : Zero (C.Hom X Y) := ⟨C.zero⟩
instance ha (C : DGCat) (X Y : C.Obj) : Add (C.Hom X Y) := ⟨C.add⟩
instance hn (C : DGCat) (X Y : C.Obj) : Neg (C.Hom X Y) := ⟨C.neg⟩

instance hacg (C : DGCat) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) where
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero f := by
    show C.add f C.zero = f
    rw [C.add_comm]; exact C.zero_add f
  add_comm := C.add_comm
  neg_add_cancel f := by
    show C.add (C.neg f) f = C.zero
    rw [C.add_comm]; exact C.add_neg_cancel f
  nsmul := nsmulRec
  zsmul := zsmulRec

section
variable {C : DGCat} {X Y Z : C.Obj}

theorem c_add (f g : C.Hom X Y) : C.add f g = f + g := rfl
theorem c_neg (f : C.Hom X Y) : C.neg f = -f := rfl
theorem c_zero : (C.zero : C.Hom X Y) = 0 := rfl
theorem c_sub (f g : C.Hom X Y) : C.sub f g = f - g := by
  show f + -g = f - g
  rw [sub_eq_add_neg]

def dH : C.Hom X Y →+ C.Hom X Y := AddMonoidHom.mk' C.d C.d_add

theorem d_zero' : C.d (0 : C.Hom X Y) = 0 := (dH (C := C)).map_zero
theorem d_add' (f g : C.Hom X Y) : C.d (f + g) = C.d f + C.d g := C.d_add f g
theorem d_neg' (f : C.Hom X Y) : C.d (-f) = -C.d f := (dH (C := C)).map_neg f
theorem d_sub' (f g : C.Hom X Y) : C.d (f - g) = C.d f - C.d g := (dH (C := C)).map_sub f g
theorem d_zsmul' (n : ℤ) (f : C.Hom X Y) : C.d (n • f) = n • C.d f :=
  (dH (C := C)).map_zsmul n f
theorem d_sum' {ι : Type} (s : Finset ι) (f : ι → C.Hom X Y) :
    C.d (∑ i ∈ s, f i) = ∑ i ∈ s, C.d (f i) := map_sum (dH (C := C)) f s

def compL (g : C.Hom X Y) : C.Hom Y Z →+ C.Hom X Z :=
  AddMonoidHom.mk' (fun f => C.comp f g) (fun a b => C.comp_add_left a b g)
def compR (f : C.Hom Y Z) : C.Hom X Y →+ C.Hom X Z :=
  AddMonoidHom.mk' (C.comp f) (C.comp_add_right f)

theorem comp_add_l (f1 f2 : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp (f1 + f2) g = C.comp f1 g + C.comp f2 g := C.comp_add_left f1 f2 g
theorem comp_add_r (f : C.Hom Y Z) (g1 g2 : C.Hom X Y) :
    C.comp f (g1 + g2) = C.comp f g1 + C.comp f g2 := C.comp_add_right f g1 g2
theorem comp_zero_l (g : C.Hom X Y) : C.comp (0 : C.Hom Y Z) g = 0 := (compL g).map_zero
theorem comp_zero_r (f : C.Hom Y Z) : C.comp f (0 : C.Hom X Y) = 0 := (compR f).map_zero
theorem comp_neg_l (f : C.Hom Y Z) (g : C.Hom X Y) : C.comp (-f) g = -C.comp f g :=
  (compL g).map_neg f
theorem comp_neg_r (f : C.Hom Y Z) (g : C.Hom X Y) : C.comp f (-g) = -C.comp f g :=
  (compR f).map_neg g
theorem comp_sub_l (f1 f2 : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp (f1 - f2) g = C.comp f1 g - C.comp f2 g := (compL g).map_sub f1 f2
theorem comp_sub_r (f : C.Hom Y Z) (g1 g2 : C.Hom X Y) :
    C.comp f (g1 - g2) = C.comp f g1 - C.comp f g2 := (compR f).map_sub g1 g2
theorem comp_zsmul_l (n : ℤ) (f : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp (n • f) g = n • C.comp f g := (compL g).map_zsmul n f
theorem comp_zsmul_r (n : ℤ) (f : C.Hom Y Z) (g : C.Hom X Y) :
    C.comp f (n • g) = n • C.comp f g := (compR f).map_zsmul n g
theorem comp_sum_l {ι : Type} (s : Finset ι) (f : ι → C.Hom Y Z) (g : C.Hom X Y) :
    C.comp (∑ i ∈ s, f i) g = ∑ i ∈ s, C.comp (f i) g := map_sum (compL g) f s
theorem comp_sum_r {ι : Type} (s : Finset ι) (f : C.Hom Y Z) (g : ι → C.Hom X Y) :
    C.comp f (∑ i ∈ s, g i) = ∑ i ∈ s, C.comp f (g i) := map_sum (compR f) g s

end

def sg (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

theorem sg_add (a b : ℤ) : sg (a + b) = sg a * sg b := by
  simp only [sg]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
    simp [Int.add_emod, ha, hb]

theorem sg_sub1 (a : ℤ) : sg (a - 1) = - sg a := by
  simp only [sg]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    simp [Int.sub_emod, ha]

theorem sg_cases (n : ℤ) : sg n = 1 ∨ sg n = -1 := by
  unfold sg; split <;> simp

theorem sg_zero : sg 0 = 1 := rfl

section
variable {C : DGCat} {X Y Z W : C.Obj}

theorem ks_eq (n : ℤ) (x : C.Hom X Y) : koszulSign C.neg n x = sg n • x := by
  unfold koszulSign sg
  by_cases h : n % 2 = 0
  · simp [h]
  · simp only [h, if_false]
    have : (n % 2 == 0) = false := by simpa using h
    rw [this]; simp only [Bool.false_eq_true, if_false, neg_smul, one_smul]; rfl

theorem isDeg_ks {n : ℤ} (m : ℤ) {x : C.Hom X Y} (h : C.isDeg n x) :
    C.isDeg n (koszulSign C.neg m x) := by
  unfold koszulSign; split
  · exact h
  · exact C.isDeg_neg h

theorem isDeg_sub {n : ℤ} {x y : C.Hom X Y} (hx : C.isDeg n x) (hy : C.isDeg n y) :
    C.isDeg n (C.sub x y) := C.isDeg_add hx (C.isDeg_neg hy)

theorem isDeg_cast {a b : ℤ} {x : C.Hom X Y} (h : C.isDeg a x) (e : a = b) : C.isDeg b x :=
  e ▸ h

theorem d_comp' {p : ℤ} {f : C.Hom Y Z} (hf : C.isDeg p f) (g : C.Hom X Y) :
    C.d (C.comp f g) = C.comp (C.d f) g + sg p • C.comp f (C.d g) := by
  rw [C.d_comp g hf, ks_eq]; rfl

theorem todaRep_eq (p : ℤ) (f : C.Hom Y Z) (hfg : C.Hom X Z) (hgh : C.Hom W Y)
    (h : C.Hom W X) : todaRep C p f hfg hgh h = sg p • C.comp f hgh - C.comp hfg h := by
  unfold todaRep; rw [ks_eq, c_sub]

end

section
variable {C : DGCat}

theorem toda_cocycle {W X Y Z : C.Obj} {p q r : ℤ} {f : C.Hom Y Z} {g : C.Hom X Y}
    {h : C.Hom W X} {hfg : C.Hom X Z} {hgh : C.Hom W Y}
    (hf : IsCocycle C p f) (_hg : IsCocycle C q g) (hh : IsCocycle C r h)
    (h1 : C.isDeg (p + q - 1) hfg) (h1' : C.d hfg = C.comp f g)
    (h2 : C.isDeg (q + r - 1) hgh) (h2' : C.d hgh = C.comp g h) :
    IsCocycle C (p + q + r - 1) (todaRep C p f hfg hgh h) := by
  refine ⟨?_, ?_⟩
  · exact isDeg_sub (isDeg_ks _ (isDeg_cast (C.comp_deg hf.1 h2) (by ring)))
      (isDeg_cast (C.comp_deg h1 hh.1) (by ring))
  · rw [todaRep_eq, d_sub', d_zsmul', d_comp' hf.1, d_comp' h1, hf.2, h2', h1', hh.2]
    simp only [c_zero]
    rw [comp_zero_l, comp_zero_r, C.comp_assoc, zero_add, smul_zero, add_zero,
      smul_smul]
    rcases sg_cases p with hp | hp <;> simp [hp]

theorem toda_bracket {W X Y Z : C.Obj} {p q r : ℤ} {f : C.Hom Y Z} {g : C.Hom X Y}
    {h : C.Hom W X} {hfg : C.Hom X Z} {hgh : C.Hom W Y}
    (hf : IsCocycle C p f) (hg : IsCocycle C q g) (hh : IsCocycle C r h)
    (h1 : C.isDeg (p + q - 1) hfg) (h1' : C.d hfg = C.comp f g)
    (h2 : C.isDeg (q + r - 1) hgh) (h2' : C.d hgh = C.comp g h) :
    InTodaBracket C p q r f g h (todaRep C p f hfg hgh h) := by
  have hc := toda_cocycle hf hg hh h1 h1' h2 h2'
  refine ⟨hc, hfg, hgh, h1, h1', h2, h2', hc, hc, isDeg_sub hc.1 hc.1, 0, C.isDeg_zero _, ?_⟩
  rw [d_zero', c_sub, sub_self]

end

theorem gen (C : DGCat) : TodaJacobiGeneral C := by
  intro X1 X2 X3 X4 X5 X6 p q r s u α β γ δ ε h_ab h_bc h_cd h_de k1 k4 hα hβ hγ hδ hε
    dab eab dbc ebc dcd ecd dde ede m1 m2 m3 dk1 ek1 dk4 ek4
  have cm1 : IsCocycle C (p + q + r - 1) m1 := toda_cocycle hα hβ hγ dab eab dbc ebc
  have cm2 : IsCocycle C (q + r + s - 1) m2 := toda_cocycle hβ hγ hδ dbc ebc dcd ecd
  have cm3 : IsCocycle C (r + s + u - 1) m3 := toda_cocycle hγ hδ hε dcd ecd dde ede
  have ps1 : C.add (koszulSign C.neg (p + q) (C.comp m1 δ))
      (koszulSign C.neg q (C.comp α m2)) = C.d (C.comp h_ab h_cd) := by
    rw [d_comp' dab, eab, ecd]
    simp only [m1, m2, c_add, ks_eq, todaRep_eq, comp_sub_l, comp_sub_r, comp_zsmul_l,
      comp_zsmul_r, C.comp_assoc, smul_sub, smul_smul, sg_add, sg_sub1]
    rcases sg_cases p with hp | hp <;> rcases sg_cases q with hq | hq <;>
      simp only [hp, hq, one_mul, mul_one, neg_mul, mul_neg, neg_neg, one_smul, neg_smul] <;>
      abel
  have ps2 : C.add (koszulSign C.neg (q + r) (C.comp m2 ε))
      (koszulSign C.neg r (C.comp β m3)) = C.d (C.comp h_bc h_de) := by
    rw [d_comp' dbc, ebc, ede]
    simp only [m2, m3, c_add, c_sub, ks_eq, todaRep_eq, comp_sub_l, comp_sub_r, comp_zsmul_l,
      comp_zsmul_r, comp_add_l, comp_add_r, C.comp_assoc, smul_sub, smul_add, smul_smul, sg_add, sg_sub1]
    rcases sg_cases p with hp | hp <;> rcases sg_cases q with hq | hq <;>
      rcases sg_cases r with hr | hr <;>
      simp only [hp, hq, hr, one_mul, mul_one, neg_mul, mul_neg, neg_neg, one_smul,
        neg_smul] <;>
      abel
  obtain ⟨k2, hk2⟩ : ∃ x, x = C.sub (koszulSign C.neg q (C.comp h_ab h_cd))
      (koszulSign C.neg p k1) := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ x, x = C.sub (koszulSign C.neg (q + r) (C.comp h_bc h_de))
      (koszulSign C.neg q k4) := ⟨_, rfl⟩
  have dk2 : C.isDeg (p + q + r + s - 2) k2 := by
    rw [hk2]
    exact isDeg_sub (isDeg_ks _ (isDeg_cast (C.comp_deg dab dcd) (by ring))) (isDeg_ks _ dk1)
  have dk3 : C.isDeg (q + r + s + u - 2) k3 := by
    rw [hk3]
    exact isDeg_sub (isDeg_ks _ (isDeg_cast (C.comp_deg dbc dde) (by ring))) (isDeg_ks _ dk4)
  have ek2 : C.d k2 = C.comp α m2 := by
    have e := ps1
    simp only [c_add, ks_eq] at e
    rw [hk2, c_sub, ks_eq, ks_eq, d_sub', d_zsmul', d_zsmul', ← e, ek1]
    simp only [smul_add, smul_smul, sg_add]
    rcases sg_cases p with hp | hp <;> rcases sg_cases q with hq | hq <;>
      rcases sg_cases r with hr | hr <;>
      simp only [hp, hq, hr, one_mul, mul_one, neg_mul, mul_neg, neg_neg, one_smul,
        neg_smul] <;>
      abel
  have ek3 : C.d k3 = C.comp m2 ε := by
    have e := ps2
    simp only [c_add, ks_eq] at e
    rw [hk3, c_sub, ks_eq, ks_eq, d_sub', d_zsmul', d_zsmul', ← e, ek4]
    simp only [smul_add, smul_smul, sg_add]
    rcases sg_cases p with hp | hp <;> rcases sg_cases q with hq | hq <;>
      rcases sg_cases r with hr | hr <;>
      simp only [hp, hq, hr, one_mul, mul_one, neg_mul, mul_neg, neg_neg, one_smul,
        neg_smul] <;>
      abel
  have key : C.add (C.add (koszulSign C.neg p (todaRep C (p + q + r - 1) m1 k1 h_de ε))
      (todaRep C p α k2 k3 ε)) (koszulSign C.neg q (todaRep C p α h_ab k4 m3)) = C.zero := by
    rw [hk2, hk3]
    simp only [m1, m3, c_zero, c_add, c_sub, ks_eq, todaRep_eq, comp_sub_l, comp_sub_r, comp_zsmul_l,
      comp_zsmul_r, comp_add_l, comp_add_r, C.comp_assoc, smul_sub, smul_add, smul_smul, sg_add, sg_sub1]
    rcases sg_cases p with hp | hp <;> rcases sg_cases q with hq | hq <;>
      rcases sg_cases r with hr | hr <;>
      simp only [hp, hq, hr, one_mul, mul_one, neg_mul, mul_neg, neg_neg, one_smul,
        neg_smul] <;>
      abel
  refine ⟨⟨toda_bracket hα hβ hγ dab eab dbc ebc, toda_bracket hβ hγ hδ dbc ebc dcd ecd,
    toda_bracket hγ hδ hε dcd ecd dde ede⟩, ⟨ps1, ps2⟩, ⟨k2, k3, dk2, ek2, dk3, ek3,
    toda_bracket cm1 hδ hε (isDeg_cast dk1 (by ring)) ek1 dde ede,
    toda_bracket hα cm2 hε (isDeg_cast dk2 (by ring)) ek2 (isDeg_cast dk3 (by ring)) ek3,
    toda_bracket hα hβ cm3 dab eab (isDeg_cast dk4 (by ring)) ek4, key⟩, ?_⟩
  intro k2' k3' dk2' ek2' dk3' ek3'
  refine ⟨C.sub k2' k2, C.sub k3' k3, ⟨isDeg_sub dk2' dk2, ?_⟩, ⟨isDeg_sub dk3' dk3, ?_⟩, ?_⟩
  · rw [c_sub, d_sub', ek2', ek2, sub_self]; rfl
  · rw [c_sub, d_sub', ek3', ek3, sub_self]; rfl
  · have key' := key
    rw [hk2, hk3] at key' ⊢
    simp only [m1, m3, c_zero, c_add, c_sub, ks_eq, todaRep_eq, comp_sub_l, comp_sub_r, comp_zsmul_l,
      comp_zsmul_r, comp_add_l, comp_add_r, C.comp_assoc, smul_sub, smul_add, smul_smul, sg_add, sg_sub1] at key' ⊢
    rw [← sub_eq_zero, ← key']
    rcases sg_cases p with hp | hp <;> rcases sg_cases q with hq | hq <;>
      rcases sg_cases r with hr | hr <;>
      simp only [hp, hq, hr, one_mul, mul_one, neg_mul, mul_neg, neg_neg, one_smul,
        neg_smul] <;>
      abel

theorem ks_zero {C : DGCat} {X Y : C.Obj} (x : C.Hom X Y) : koszulSign C.neg 0 x = x := rfl

theorem deg0 (C : DGCat) : TodaJacobiDegreeZero C := by
  intro X1 X2 X3 X4 X5 X6 α β γ δ ε h_ab h_bc h_cd h_de k1 k4 hα hβ hγ hδ hε
    dab eab dbc ebc dcd ecd dde ede m1 m2 m3 dk1 ek1 dk4 ek4
  have G := gen C X1 X2 X3 X4 X5 X6 0 0 0 0 0 α β γ δ ε h_ab h_bc h_cd h_de k1 k4
    hα hβ hγ hδ hε dab eab dbc ebc dcd ecd dde ede dk1 ek1 dk4 ek4
  obtain ⟨-, -, ⟨k2, k3, -, -, -, -, b1, b2, b3, hsum⟩, -⟩ := G
  refine ⟨_, _, _, b1, b2, b3, ?_⟩
  simpa only [ks_zero] using hsum

theorem dite_add_eq {A : Type} [AddCommGroup A] (c : Prop) [Decidable c] (a : A) (t : c → A) :
    (if h : c then a + t h else a) = a + (if h : c then t h else 0) := by
  split <;> simp

theorem utSum_eq (C : DGCat) {A B : C.Obj} (i j : Fin 6)
    (term : (k : Fin 6) → i.val < k.val → k.val < j.val → C.Hom A B) :
    utSum C i j term = ∑ k : Fin 6,
      (if h : i.val < k.val ∧ k.val < j.val then term k h.1 h.2 else 0) := by
  simp only [utSum, utSum.go]
  rw [Fin.sum_univ_six]
  simp only [c_add, c_zero, dite_add_eq, zero_add]
  rfl

section
variable {C : DGCat} {X : Fin 6 → C.Obj}

def Mt (M : UTMat6 C X) (i j : Fin 6) : C.Hom (X j) (X i) :=
  if h : i.val < j.val then M i j h else 0

def Ft (M : UTMat6 C X) (i j : Fin 6) : C.Hom (X j) (X i) :=
  if h : i.val < j.val then utCurv C M i j h else 0

theorem Mt_deg (M : UTMat6 C X) (hM : ∀ (i j : Fin 6) (hij : i.val < j.val),
    C.isDeg 1 (M i j hij)) (i j : Fin 6) : C.isDeg 1 (Mt M i j) := by
  unfold Mt; split
  · exact hM _ _ _
  · exact C.isDeg_zero 1

theorem sum_MM (M : UTMat6 C X) (i j : Fin 6) :
    utSum C i j (fun k hik hkj => C.comp (M i k hik) (M k j hkj)) =
      ∑ k, C.comp (Mt M i k) (Mt M k j) := by
  rw [utSum_eq]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h1 : i.val < k.val <;> by_cases h2 : k.val < j.val <;>
    simp [Mt, h1, h2, comp_zero_l, comp_zero_r]

theorem Ft_eq (M : UTMat6 C X) (i j : Fin 6) :
    Ft M i j = C.d (Mt M i j) + ∑ k, C.comp (Mt M i k) (Mt M k j) := by
  by_cases h : i.val < j.val
  · rw [Ft, dif_pos h, utCurv, sum_MM, c_add, Mt, dif_pos h]
  · rw [Ft, dif_neg h, Mt, dif_neg h, d_zero', zero_add]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : i.val < k.val
    · have h2 : ¬ k.val < j.val := by omega
      simp [Mt, h2, comp_zero_r]
    · simp [Mt, h1, comp_zero_l]

theorem sum_MF (M : UTMat6 C X) (i j : Fin 6) :
    utSum C i j (fun k hik hkj => C.comp (M i k hik) (utCurv C M k j hkj)) =
      ∑ k, C.comp (Mt M i k) (Ft M k j) := by
  rw [utSum_eq]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h1 : i.val < k.val <;> by_cases h2 : k.val < j.val <;>
    simp [Mt, Ft, h1, h2, comp_zero_l, comp_zero_r]

theorem sum_FM (M : UTMat6 C X) (i j : Fin 6) :
    utSum C i j (fun k hik hkj => C.comp (utCurv C M i k hik) (M k j hkj)) =
      ∑ k, C.comp (Ft M i k) (Mt M k j) := by
  rw [utSum_eq]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases h1 : i.val < k.val <;> by_cases h2 : k.val < j.val <;>
    simp [Mt, Ft, h1, h2, comp_zero_l, comp_zero_r]

theorem bianchi (M : UTMat6 C X) (hM : ∀ (i j : Fin 6) (hij : i.val < j.val),
    C.isDeg 1 (M i j hij)) : BianchiIdentity C X M := by
  intro i j hij
  have e1 : utCurv C M i j hij = Ft M i j := by rw [Ft, dif_pos hij]
  have dc : ∀ a b c : Fin 6, C.d (C.comp (Mt M a b) (Mt M b c)) =
      C.comp (C.d (Mt M a b)) (Mt M b c) - C.comp (Mt M a b) (C.d (Mt M b c)) := by
    intro a b c
    rw [d_comp' (Mt_deg M hM a b)]
    have : sg 1 = -1 := rfl
    rw [this, neg_one_smul, sub_eq_add_neg]
  have sw : ∑ k, ∑ l, C.comp (Mt M i l) (C.comp (Mt M l k) (Mt M k j)) =
      ∑ k, ∑ l, C.comp (Mt M i k) (C.comp (Mt M k l) (Mt M l j)) := Finset.sum_comm
  rw [e1, sum_MF, sum_FM, c_sub, c_add, c_zero]
  simp only [Ft_eq M, d_add', C.d_sq, d_sum', dc, comp_add_l, comp_add_r, comp_sum_l,
    comp_sum_r, C.comp_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, c_zero]
  rw [sw]
  abel

end

def tbl : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 3 => -1
  | 0, 1, 5 => -1
  | 0, 2, 4 => -1
  | 0, 2, 5 => -1
  | 0, 3, 5 => -1
  | 0, 4, 5 => 1
  | 1, 2, 4 => -1
  | 1, 3, 5 => -1
  | 2, 4, 5 => 1
  | _, _, _ => 0

def cc (i j k : Fin 6) : ℤ :=
  if i = j ∨ j = k then 1 else if i < j ∧ j < k then tbl i.val j.val k.val else 0

theorem cc_assoc : ∀ i j k l : Fin 6, cc j k l * cc i j l = cc i j k * cc i k l := by
  decide

theorem cc_left (i j : Fin 6) : cc i j j = 1 := by simp [cc]
theorem cc_right (i j : Fin 6) : cc i i j = 1 := by simp [cc]

abbrev wC : DGCat where
  Obj := Fin 6
  Hom _ _ := ℤ
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  isDeg _ _ _ _ := True
  isDeg_zero _ := trivial
  isDeg_add _ _ := trivial
  isDeg_neg _ := trivial
  d _ := 0
  d_add _ _ := by simp
  d_sq _ := rfl
  d_deg _ := trivial
  id _ := 1
  id_deg _ := trivial
  d_id _ := rfl
  comp {X Y Z} f g := cc X Y Z * f * g
  comp_assoc {W X Y Z} f g h := by
    have := cc_assoc W X Y Z
    linear_combination (f * g * h) * this
  comp_id_left {X Y} f := by simp [cc_left]
  comp_id_right {X Y} f := by simp [cc_right]
  comp_add_left _ _ _ := by ring
  comp_add_right _ _ _ := by ring
  comp_deg _ _ := trivial
  d_comp _ _ := by unfold koszulSign; split <;> simp

theorem witness : NonDegenerateWitness := by
  refine ⟨wC, (0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6), (4 : Fin 6), (5 : Fin 6),
    (1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ), (1 : ℤ),
    (0 : ℤ), (0 : ℤ), (-2 : ℤ), (0 : ℤ), ?_⟩
  dsimp only
  refine ⟨⟨trivial, rfl⟩, ?_, ⟨trivial, rfl⟩, ?_, ⟨trivial, rfl⟩, ?_, ⟨trivial, rfl⟩, ?_,
    ⟨trivial, rfl⟩, ?_, trivial, ?_, trivial, ?_, trivial, ?_, trivial, ?_, ?_, ?_, ?_,
    trivial, ?_, trivial, ?_, trivial, ?_, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact toda_bracket ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ trivial (by decide)
        trivial (by decide)
    | (rintro ⟨-, h, -, hh⟩; change (0 : ℤ) = _ at hh; revert hh; decide)
    | decide

end OMA.S_mo_479362.Pf

theorem OMA.solution : type_of% @OMA.S_mo_479362.main :=
  ⟨fun _ _ M hM => OMA.S_mo_479362.Pf.bianchi M hM, OMA.S_mo_479362.Pf.gen,
    OMA.S_mo_479362.Pf.deg0, OMA.S_mo_479362.Pf.witness⟩
