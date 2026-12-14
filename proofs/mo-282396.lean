import OMAStatements.S_mo_282396
import Mathlib

-- Problem: mo-282396
-- Upstream: https://mathoverflow.net/questions/282396
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_282396

theorem OMA.mo282396_icl {G : Type} (M : Grp G) (a b : G) :
    M.mul (M.inv a) (M.mul a b) = b := by
  rw [← M.mul_assoc, M.mul_left_inv, M.one_mul]

theorem OMA.mo282396_mcl {G : Type} (M : Grp G) (a b : G) :
    M.mul a (M.mul (M.inv a) b) = b := by
  rw [← M.mul_assoc, M.mul_right_inv, M.one_mul]

theorem OMA.mo282396_invmul {G : Type} (M : Grp G) (x y : G) :
    M.inv (M.mul x y) = M.mul (M.inv y) (M.inv x) := by
  have h1 : M.mul (M.mul x y) (M.mul (M.inv y) (M.inv x)) = M.one := by
    simp only [M.mul_assoc, OMA.mo282396_mcl, M.mul_right_inv]
  calc M.inv (M.mul x y)
      = M.mul (M.inv (M.mul x y)) (M.mul (M.mul x y) (M.mul (M.inv y) (M.inv x))) := by
        rw [h1, M.mul_one]
    _ = M.mul (M.inv y) (M.inv x) := OMA.mo282396_icl M _ _

theorem OMA.mo282396_refl {G Gamma : Type} {GG : GaloisGroup G Gamma} (P : KParabolic GG)
    (n : G) : InDoubleCoset P n n :=
  ⟨GG.grpG.one, GG.grpG.one, P.one_mem, P.one_mem, by rw [GG.grpG.mul_one, GG.grpG.one_mul]⟩

theorem OMA.mo282396_symm {G Gamma : Type} {GG : GaloisGroup G Gamma} (P : KParabolic GG)
    {x y : G} (h : InDoubleCoset P x y) : InDoubleCoset P y x := by
  obtain ⟨p1, p2, h1, h2, hy⟩ := h
  refine ⟨GG.grpG.inv p1, GG.grpG.inv p2, P.inv_mem h1, P.inv_mem h2, ?_⟩
  rw [hy]
  simp only [GG.grpG.mul_assoc, OMA.mo282396_icl, GG.grpG.mul_right_inv, GG.grpG.mul_one]

theorem OMA.mo282396_trans {G Gamma : Type} {GG : GaloisGroup G Gamma} (P : KParabolic GG)
    {x y z : G} (hy : InDoubleCoset P x y) (hz : InDoubleCoset P y z) : InDoubleCoset P x z := by
  obtain ⟨p1, p2, h1, h2, hy⟩ := hy
  obtain ⟨q1, q2, k1, k2, hz⟩ := hz
  refine ⟨GG.grpG.mul q1 p1, GG.grpG.mul p2 q2, P.mul_mem k1 h1, P.mul_mem h2 k2, ?_⟩
  rw [hz, hy]
  simp only [GG.grpG.mul_assoc]

theorem OMA.mo282396_defiff {G Gamma : Type} (GG : GaloisGroup G Gamma) (P : KParabolic GG)
    (n : G) : DoubleCosetDefinedOverK P n ↔ ∀ γ, InDoubleCoset P n (GG.act γ n) := by
  constructor
  · intro h γ
    exact h γ n (OMA.mo282396_refl P n)
  · intro h γ x hx
    obtain ⟨p1, p2, h1, h2, hx⟩ := hx
    obtain ⟨q1, q2, k1, k2, hq⟩ := h γ
    refine ⟨GG.grpG.mul (GG.act γ p1) q1, GG.grpG.mul q2 (GG.act γ p2),
      P.mul_mem (P.galois_stable γ h1) k1, P.mul_mem k2 (P.galois_stable γ h2), ?_⟩
    rw [hx, GG.act_op_mul, GG.act_op_mul, hq]
    simp only [GG.grpG.mul_assoc]

theorem OMA.mo282396_kdef {G Gamma : Type} (GG : GaloisGroup G Gamma) (P : KParabolic GG)
    (n : G) (h : DoubleCosetHasKPoint P n) : DoubleCosetDefinedOverK P n := by
  obtain ⟨g, hk, hg⟩ := h
  have hng := OMA.mo282396_symm P hg
  refine (OMA.mo282396_defiff GG P n).mpr (fun γ => ?_)
  obtain ⟨p1, p2, h1, h2, hn⟩ := hng
  obtain ⟨q1, q2, k1, k2, hg'⟩ := hg
  have e : GG.act γ n = GG.grpG.mul (GG.grpG.mul (GG.act γ p1) g) (GG.act γ p2) := by
    conv_lhs => rw [hn]
    rw [GG.act_op_mul, GG.act_op_mul, hk γ]
  refine ⟨GG.grpG.mul (GG.act γ p1) q1, GG.grpG.mul q2 (GG.act γ p2),
    P.mul_mem (P.galois_stable γ h1) k1, P.mul_mem k2 (P.galois_stable γ h2), ?_⟩
  rw [e, hg']
  simp only [GG.grpG.mul_assoc]

theorem OMA.mo282396_ext (a b : Perm4) (h : ∀ i, a.toFun i = b.toFun i) : a = b := by
  rcases a with ⟨f, g, hl, hr⟩
  rcases b with ⟨f', g', hl', hr'⟩
  have hf : f = f' := funext h
  subst hf
  have hg : g = g' := funext fun i => by
    have := hl' (g i)
    rw [hr] at this
    exact this.symm
  subst hg
  rfl

theorem OMA.mo282396_fin4 (Q : Fin 4 → Prop) (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) :
    ∀ i, Q i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

theorem OMA.mo282396_qlt : ∀ x : Fin 4, ((quatConj.toFun x).val < 2 ↔ x.val < 2) :=
  OMA.mo282396_fin4 _ (by decide) (by decide) (by decide) (by decide)

theorem OMA.mo282396_two : ∀ x : Fin 4, x.val < 2 → x = 0 ∨ x = 1 :=
  OMA.mo282396_fin4 _ (fun _ => Or.inl rfl) (fun _ => Or.inr rfl)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

theorem OMA.mo282396_valne (π : Perm4) (i j : Fin 4) (hij : i ≠ j) :
    (π.toFun i).val ≠ (π.toFun j).val := fun h => hij (by
  have h' : π.toFun i = π.toFun j := Fin.ext h
  rw [← π.left_inv i, h', π.left_inv])

theorem OMA.mo282396_hi (π : Perm4) (hm : P_S2xS2.mem π) :
    2 ≤ (π.toFun 2).val ∧ 2 ≤ (π.toFun 3).val := by
  have hm' : (π.toFun 0).val < 2 ∧ (π.toFun 1).val < 2 := hm
  have d01 := OMA.mo282396_valne π 0 1 (by decide)
  have d02 := OMA.mo282396_valne π 0 2 (by decide)
  have d12 := OMA.mo282396_valne π 1 2 (by decide)
  have d03 := OMA.mo282396_valne π 0 3 (by decide)
  have d13 := OMA.mo282396_valne π 1 3 (by decide)
  omega

theorem OMA.mo282396_part7 : HasSplitRankOneDecomp Q_full sSwap ∧
      DoubleCosetDefinedOverK P_S2xS2 nMid ∧
      ¬ DoubleCosetHasKPoint P_S2xS2 nMid := by
  refine ⟨⟨?_, trivial, ?_, ?_⟩, ?_, ?_⟩
  · intro γ
    cases γ
    · rfl
    · exact OMA.mo282396_ext _ _ (OMA.mo282396_fin4 _ rfl rfl rfl rfl)
  · intro h
    have h' : (sSwap.toFun 0).val < 2 ∧ (sSwap.toFun 1).val < 2 := h
    exact absurd h'.1 (by decide)
  · intro g hk _
    have kc : quatConj.toFun (g.toFun 1) = g.toFun 0 :=
      congrFun (congrArg Perm4.toFun (hk true)) 0
    have kq := OMA.mo282396_qlt (g.toFun 1)
    rw [kc] at kq
    by_cases h0 : (g.toFun 0).val < 2
    · left
      exact ⟨g, perm4Id, And.intro h0 (kq.mp h0), P_S2xS2.one_mem,
        OMA.mo282396_ext _ _ (fun i => rfl)⟩
    · right
      have h1 : ¬ (g.toFun 1).val < 2 := fun h => h0 (kq.mpr h)
      have d02 := OMA.mo282396_valne g 0 2 (by decide)
      have d12 := OMA.mo282396_valne g 1 2 (by decide)
      have d01 := OMA.mo282396_valne g 0 1 (by decide)
      have d03 := OMA.mo282396_valne g 0 3 (by decide)
      have d13 := OMA.mo282396_valne g 1 3 (by decide)
      have d23 := OMA.mo282396_valne g 2 3 (by decide)
      have l0 := (g.toFun 0).isLt
      have l1 := (g.toFun 1).isLt
      have l2 := (g.toFun 2).isLt
      have l3 := (g.toFun 3).isLt
      have h2 : (g.toFun 2).val < 2 := by omega
      have h3 : (g.toFun 3).val < 2 := by omega
      exact ⟨perm4Comp g sSwap, perm4Id, And.intro h2 h3, P_S2xS2.one_mem,
        OMA.mo282396_ext _ _ (OMA.mo282396_fin4 _ rfl rfl rfl rfl)⟩
  · refine (OMA.mo282396_defiff S4Galois P_S2xS2 nMid).mpr (fun γ => ?_)
    cases γ
    · exact OMA.mo282396_refl P_S2xS2 nMid
    · have hc : P_S2xS2.mem quatConj :=
        show (quatConj.toFun 0).val < 2 ∧ (quatConj.toFun 1).val < 2 from
          And.intro (by decide) (by decide)
      exact ⟨quatConj, quatConj, hc, hc, rfl⟩
  · rintro ⟨g, hk, p1, p2, hp1, hp2, hg⟩
    have e : ∀ i, g.toFun i = p1.toFun (nMid.toFun (p2.toFun i)) :=
      fun i => congrFun (congrArg Perm4.toFun hg) i
    have kc : quatConj.toFun (g.toFun 1) = g.toFun 0 :=
      congrFun (congrArg Perm4.toFun (hk true)) 0
    have kq := OMA.mo282396_qlt (g.toFun 1)
    rw [kc] at kq
    have hp1' : (p1.toFun 0).val < 2 ∧ (p1.toFun 1).val < 2 := hp1
    have hp2' : (p2.toFun 0).val < 2 ∧ (p2.toFun 1).val < 2 := hp2
    have hi := OMA.mo282396_hi p1 hp1
    have d := OMA.mo282396_valne p2 0 1 (by decide)
    rcases OMA.mo282396_two _ hp2'.1 with h | h <;>
      rcases OMA.mo282396_two _ hp2'.2 with h' | h'
    · exact d (by rw [h, h'])
    · have a0 : (g.toFun 0).val < 2 := by rw [e, h]; exact hp1'.1
      have a1 : 2 ≤ (g.toFun 1).val := by rw [e, h']; exact hi.1
      exact absurd (kq.mp a0) (by omega)
    · have a0 : 2 ≤ (g.toFun 0).val := by rw [e, h]; exact hi.1
      have a1 : (g.toFun 1).val < 2 := by rw [e, h']; exact hp1'.1
      exact absurd (kq.mpr a1) (by omega)
    · exact d (by rw [h, h'])

theorem OMA.mo282396_part8 : (∀ v : Qi4, quatTau (quatTau v) = negQi4 v) ∧
      ∀ (v : Qi4) (a b : Qi), v ≠ zeroQi4 → a ≠ zeroQi →
        smulQi4 a (quatTau v) ≠ smulQi4 b v := by
  constructor
  · intro v
    rcases v with ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩
    simp [quatTau, negQi4, negQi, conjQi]
  · intro v a b hv ha heq
    rcases v with ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩, ⟨x4, y4⟩⟩
    rcases a with ⟨p, q⟩
    rcases b with ⟨r, s⟩
    simp only [smulQi4, quatTau, mulQi, negQi, conjQi, Qi4.mk.injEq, Qi.mk.injEq] at heq
    obtain ⟨⟨e1r, e1i⟩, ⟨e2r, e2i⟩, ⟨e3r, e3i⟩, ⟨e4r, e4i⟩⟩ := heq
    have hN : 0 < p * p + q * q + r * r + s * s := by
      by_contra hc
      have hc' := not_lt.mp hc
      have np := mul_self_nonneg p
      have nq := mul_self_nonneg q
      have nr := mul_self_nonneg r
      have ns := mul_self_nonneg s
      have hp : p * p = 0 := by linarith
      have hq : q * q = 0 := by linarith
      have hp' := mul_self_eq_zero.mp hp
      have hq' := mul_self_eq_zero.mp hq
      subst hp' hq'
      exact ha rfl
    have z : ∀ t : Int, (p * p + q * q + r * r + s * s) * t = 0 → t = 0 :=
      fun t ht => (mul_eq_zero.mp ht).resolve_left (ne_of_gt hN)
    have hx1 := z x1 (by linear_combination p * e2r + q * e2i - r * e1r - s * e1i)
    have hy1 := z y1 (by linear_combination q * e2r - p * e2i - r * e1i + s * e1r)
    have hx2 := z x2 (by linear_combination (-p) * e1r - q * e1i - r * e2r - s * e2i)
    have hy2 := z y2 (by linear_combination (-q) * e1r + p * e1i - r * e2i + s * e2r)
    have hx3 := z x3 (by linear_combination p * e4r + q * e4i - r * e3r - s * e3i)
    have hy3 := z y3 (by linear_combination q * e4r - p * e4i - r * e3i + s * e3r)
    have hx4 := z x4 (by linear_combination (-p) * e3r - q * e3i - r * e4r - s * e4i)
    have hy4 := z y4 (by linear_combination (-q) * e3r + p * e3i - r * e4i + s * e4r)
    subst hx1 hy1 hx2 hy2 hx3 hy3 hx4 hy4
    exact hv rfl

theorem OMA.solution : type_of% @OMA.S_mo_282396.main := by
  refine ⟨fun GG P n => ⟨OMA.mo282396_defiff GG P n, OMA.mo282396_kdef GG P n⟩,
    ?_, ?_, ?_, ?_, ?_, OMA.mo282396_part7, OMA.mo282396_part8⟩
  · intro G Gamma GG P W_k hBT n
    constructor
    · rintro ⟨g, hk, hg⟩
      obtain ⟨w, p1, p2, hw, h1, _, h2, _, hgw⟩ := hBT.2 g hk
      have hgW : InDoubleCoset P w g := ⟨p1, p2, h1, h2, hgw⟩
      refine ⟨w, hw, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
      · exact OMA.mo282396_trans P hgW
          (OMA.mo282396_trans P (OMA.mo282396_symm P hg) hx)
      · exact OMA.mo282396_trans P hg
          (OMA.mo282396_trans P (OMA.mo282396_symm P hgW) hx)
    · rintro ⟨w, hw, heq⟩
      exact ⟨w, hBT.1 w hw, (heq w).mpr (OMA.mo282396_refl P w)⟩
  · intro G Gamma GG P h n
    exact ⟨n, fun γ => h γ n, OMA.mo282396_refl P n⟩
  · intro G Gamma GG P hH n hs
    obtain ⟨c1, c2, hc1, hc2, hsh⟩ := hs
    obtain ⟨a, ha, hca⟩ := hH c1 hc1
    obtain ⟨b, hb, hcb⟩ := hH c2 hc2
    refine ⟨GG.grpG.mul (GG.grpG.mul a n) (GG.grpG.inv b), fun γ => ?_,
      ⟨a, GG.grpG.inv b, ha, P.inv_mem hb, rfl⟩⟩
    have ea : GG.act γ a = GG.grpG.mul a (c1 γ) := by
      rw [hca γ, OMA.mo282396_mcl]
    have eb : GG.act γ b = GG.grpG.mul b (c2 γ) := by
      rw [hcb γ, OMA.mo282396_mcl]
    rw [GG.act_op_mul, GG.act_op_mul, GG.act_op_inv, ea, eb, hsh γ,
      OMA.mo282396_invmul]
    simp only [GG.grpG.mul_assoc, OMA.mo282396_mcl]
  · intro G Gamma GG P hall Q n hQ hdef
    obtain ⟨g, hk, hg⟩ := hall n hdef
    obtain ⟨p1, p2, h1, h2, hg'⟩ := hg
    refine ⟨g, hk, ?_, ⟨p1, p2, h1, h2, hg'⟩⟩
    rw [hg']
    exact Q.mul_mem (Q.mul_mem (Q.contains_P h1) hQ) (Q.contains_P h2)
  · intro G Gamma GG P Q s hsr n hQ _
    obtain ⟨hsk, _, _, hdec⟩ := hsr
    constructor
    · rintro ⟨g, hk, hg⟩
      have hgQ : Q.mem g := by
        obtain ⟨p1, p2, h1, h2, hg'⟩ := hg
        rw [hg']
        exact Q.mul_mem (Q.mul_mem (Q.contains_P h1) hQ) (Q.contains_P h2)
      rcases hdec g hk hgQ with h | h
      · exact Or.inl (OMA.mo282396_trans P h (OMA.mo282396_symm P hg))
      · exact Or.inr (OMA.mo282396_trans P h (OMA.mo282396_symm P hg))
    · rintro (h | h)
      · exact ⟨GG.grpG.one, GG.act_op_one, OMA.mo282396_symm P h⟩
      · exact ⟨s, hsk, OMA.mo282396_symm P h⟩
