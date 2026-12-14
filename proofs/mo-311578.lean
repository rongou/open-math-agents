import OMAStatements.S_mo_311578
import Mathlib

-- Problem: mo-311578
-- Upstream: https://mathoverflow.net/questions/311578
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_311578

open OMA.S_mo_311578

theorem neg_add_eq (G : AbGroup) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h (x y : G.carrier) (hy : G.add x y = G.zero) : G.neg x = y := by
    calc
      G.neg x = G.add (G.neg x) G.zero := (G.add_zero _).symm
      _ = G.add (G.neg x) (G.add x y) := by rw [hy]
      _ = G.add (G.add (G.neg x) x) y := (G.add_assoc _ _ _).symm
      _ = y := by rw [G.add_comm (G.neg x) x, G.add_neg, G.zero_add]
  apply h
  calc
    G.add (G.add a b) (G.add (G.neg a) (G.neg b)) =
        G.add a (G.add b (G.add (G.neg a) (G.neg b))) := G.add_assoc _ _ _
    _ = G.add a (G.add (G.add b (G.neg a)) (G.neg b)) := by
      rw [G.add_assoc b (G.neg a) (G.neg b)]
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := by
      rw [G.add_comm b (G.neg a), G.add_assoc]
    _ = G.zero := by rw [G.add_neg b, G.add_zero, G.add_neg]

theorem symm_pair (G : AbGroup) (chi : G.carrier → Int) (x y : G.carrier) :
    beauvillePair G chi x y = beauvillePair G chi y x := by
  unfold beauvillePair
  rw [G.add_comm x y]
  ring

theorem first_add (G : AbGroup) (chi : G.carrier → Int) (h : IsQuadraticOn G chi)
    (a b c : G.carrier) :
    beauvillePair G chi (G.add a b) c =
      beauvillePair G chi a c + beauvillePair G chi b c := by
  have hq := h (G.neg a) (G.neg b) (G.neg c)
  unfold beauvillePair
  simp only [neg_add_eq] 
  linarith

theorem pair_difference (G : AbGroup) (I : G.carrier → G.carrier → Int)
    (h : IsBiadditive G I) (a b c d : G.carrier) :
    I (G.add a (G.neg b)) (G.add c (G.neg d)) =
      I a c - I a d - I b c + I b d := by
  have hzL (y : G.carrier) : I G.zero y = 0 := by
    have hh := h.1 G.zero G.zero y
    rw [G.zero_add] at hh
    omega
  have hzR (x : G.carrier) : I x G.zero = 0 := by
    have hh := h.2 x G.zero G.zero
    rw [G.zero_add] at hh
    omega
  have hnL (x y : G.carrier) : I (G.neg x) y = - I x y := by
    have hh := h.1 x (G.neg x) y
    rw [G.add_neg, hzL] at hh
    omega
  have hnR (x y : G.carrier) : I x (G.neg y) = - I x y := by
    have hh := h.2 x y (G.neg y)
    rw [G.add_neg, hzR] at hh
    omega
  simp only [h.1, h.2, hnL, hnR]
  ring

theorem twice_chi (d : Int) : 2 * chiP2 d = (d + 1) * (d + 2) := by
  unfold chiP2
  have hm : ((d + 1) * (d + 2)) % 2 = 0 := by
    by_cases h : (d + 1) % 2 = 0
    · rw [Int.mul_emod, h]
      simp
    · have h' : (d + 2) % 2 = 0 := by omega
      rw [Int.mul_emod, h']
      simp
  have ht := Int.ediv_mul_cancel_of_emod_eq_zero hm
  omega

end OMA.Aux_mo_311578

open OMA.S_mo_311578 OMA.Aux_mo_311578 in
theorem OMA.solution : type_of% @OMA.S_mo_311578.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G chi
    refine ⟨symm_pair G chi, ?_, ?_⟩
    · intro x y chiD chiDD chiInter h1 h2 h3
      unfold beauvillePair
      linarith
    · intro hq
      refine ⟨first_add G chi hq, ?_⟩
      intro x y z
      rw [symm_pair G chi x (G.add y z), first_add G chi hq,
        symm_pair G chi y x, symm_pair G chi z x]
  · intro G I J V hI hJ hV hIJ x y
    obtain ⟨a, b, ha, hb, rfl⟩ := hV x
    obtain ⟨c, d, hc, hd, rfl⟩ := hV y
    rw [pair_difference G I hI, pair_difference G J hJ,
      hIJ a c ha hc, hIJ a d ha hd, hIJ b c hb hc, hIJ b d hb hd]
  · intro a1 b1 a2 b2 c1 d1 c2 d2
    have he : complexBasisDet4 a1 b1 a2 b2 c1 d1 c2 d2 =
        detCRe a1 b1 a2 b2 c1 d1 c2 d2 * detCRe a1 b1 a2 b2 c1 d1 c2 d2 +
        detCIm a1 b1 a2 b2 c1 d1 c2 d2 * detCIm a1 b1 a2 b2 c1 d1 c2 d2 := by
      unfold complexBasisDet4 det3 detCRe detCIm
      ring
    refine ⟨he, ?_⟩
    rw [he]
    intro hn
    rcases hn with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)
  · intro d1 d2
    change chiP2 0 - chiP2 (-d1) - chiP2 (-d2) + chiP2 (-(d1 + d2)) = d1 * d2
    nlinarith only [twice_chi 0, twice_chi (-d1), twice_chi (-d2),
      twice_chi (-(d1 + d2))]
  · intro p1 p2
    rcases p1 with ⟨a, b⟩
    rcases p2 with ⟨c, d⟩
    change (0 + 1) * (0 + 1) - (-a + 1) * (-b + 1) -
      (-c + 1) * (-d + 1) + (-(a + c) + 1) * (-(b + d) + 1) = a * d + b * c
    ring
