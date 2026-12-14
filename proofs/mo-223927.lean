import OMAStatements.S_mo_223927

open OMA.S_mo_223927

namespace OMA.P_mo_223927
lemma moveL {k A : Type} [Field k] [Ring A] [Algebra k A] {a b : A} {c d : k}
    (h : a * b = c • (b * a)) (hc : d * c = 1) : b * a = d • (a * b) := by
  rw [h, smul_smul, hc, one_smul]
lemma moveM {k A : Type} [Field k] [Ring A] [Algebra k A] {a m b : A} {c : k}
    (h : a * b = c • (b * a)) (ha : a * m = 1) (hm : m * a = 1) : b * m = c • (m * b) := by
  calc
    b * m = m * (a * b) * m := by rw [← mul_assoc m a b, hm, one_mul]
    _ = c • (m * b) := by rw [h, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, ha, mul_one]
set_option maxHeartbeats 3000000 in
lemma core {k A : Type} [Field k] [Ring A] [Algebra k A] (q : k) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (e f u v a b c d : A)
    (hab : a * b = 1)
    (hba : b * a = 1)
    (hcd : c * d = 1)
    (hdc : d * c = 1)
    (hac : a * c = c * a)
    (had : a * d = d * a)
    (hbc : b * c = c * b)
    (hbd : b * d = d * b)
    (hae : a * e = q • (e * a))
    (haf : a * f = f * a)
    (hau : a * u = q⁻¹ • (u * a))
    (hav : a * v = v * a)
    (hce : c * e = e * c)
    (hcf : c * f = q • (f * c))
    (hcu : c * u = u * c)
    (hcv : c * v = q⁻¹ • (v * c))
    (heu : e * u - u * e = (q - q⁻¹)⁻¹ • (a * a * d - b * b * c))
    (hfv : f * v - v * f = (q - q⁻¹)⁻¹ • (c * c * b - d * d * a))
    (hev : e * v = v * e)
    (hfu : f * u = u * f)
    (heef : e * e * f - (q + q⁻¹) • (e * f * e) + f * e * e = 0)
    (hffe : f * f * e - (q + q⁻¹) • (f * e * f) + e * f * f = 0)
    (huuv : u * u * v - (q + q⁻¹) • (u * v * u) + v * u * u = 0)
    (hvvu : v * v * u - (q + q⁻¹) • (v * u * v) + u * v * v = 0)
    : let C := ((q - q⁻¹)⁻¹ ^ 2) • (q ^ 3 • (a * a) + q • (c * c * b * b) + q⁻¹ • (d * d))
        + q ^ 2 • (c * u * e) + b * v * f - q • (a * d * (u * v - q • (v * u)) * (e * f - q⁻¹ • (f * e)))
      C * e = e * C ∧ C * f = f * C ∧ C * u = u * C ∧ C * v = v * C ∧
      C * a = a * C ∧ C * b = b * C ∧ C * c = c * C ∧ C * d = d * C := by
  have hqi : q⁻¹ * q = 1 := inv_mul_cancel₀ hq
  have hiq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hq2 : -1 + q ^ 2 ≠ 0 := by
    intro h
    apply mul_ne_zero hd hq
    rw [sub_mul, hqi]
    linear_combination h
  have hq2' : q ^ 2 - 1 ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using hq2
  have rca := hac.symm
  have rda := had.symm
  have rcb := hbc.symm
  have rdb := hbd.symm
  have rea := moveL hae hqi
  have reb := moveM hae hab hba
  have rfa := haf.symm
  have rfb : f * b = b * f := by
    calc f * b = b * (a * f) * b := by rw [← mul_assoc b a f, hba, one_mul]
      _ = b * f := by rw [haf, mul_assoc, mul_assoc, hab, mul_one]
  have rua := moveL hau hiq
  have rub := moveM hau hab hba
  have rva := hav.symm
  have rvb : v * b = b * v := by
    calc v * b = b * (a * v) * b := by rw [← mul_assoc b a v, hba, one_mul]
      _ = b * v := by rw [hav, mul_assoc, mul_assoc, hab, mul_one]
  have r_ec := hce.symm
  have red : e * d = d * e := by
    calc e * d = d * (c * e) * d := by rw [← mul_assoc d c e, hdc, one_mul]
      _ = d * e := by rw [hce, mul_assoc, mul_assoc, hcd, mul_one]
  have rfc := moveL hcf hqi
  have rfd := moveM hcf hcd hdc
  have ruc := hcu.symm
  have rud : u * d = d * u := by
    calc u * d = d * (c * u) * d := by rw [← mul_assoc d c u, hdc, one_mul]
      _ = d * u := by rw [hcu, mul_assoc, mul_assoc, hcd, mul_one]
  have rvc := moveL hcv hiq
  have rvd := moveM hcv hcd hdc
  have reu : e * u = u * e + (q - q⁻¹)⁻¹ • (a * a * d - b * b * c) := by
    rw [← heu]; abel
  have rfv : f * v = v * f + (q - q⁻¹)⁻¹ • (c * c * b - d * d * a) := by
    rw [← hfv]; abel
  have rfee : f * e * e = (q + q⁻¹) • (e * f * e) - e * e * f := by
    linear_combination (norm := abel) heef
  have rffe : f * f * e = (q + q⁻¹) • (f * e * f) - e * f * f := by
    linear_combination (norm := abel) hffe
  have rvuu : v * u * u = (q + q⁻¹) • (u * v * u) - u * u * v := by
    linear_combination (norm := abel) huuv
  have rvvu : v * v * u = (q + q⁻¹) • (v * u * v) - u * v * v := by
    linear_combination (norm := abel) hvvu
  have rcaR (z : A) := congrArg (fun t : A => t * z) rca
  have rdaR (z : A) := congrArg (fun t : A => t * z) rda
  have rcbR (z : A) := congrArg (fun t : A => t * z) rcb
  have rdbR (z : A) := congrArg (fun t : A => t * z) rdb
  have habR (z : A) := congrArg (fun t : A => t * z) hab
  have hbaR (z : A) := congrArg (fun t : A => t * z) hba
  have hcdR (z : A) := congrArg (fun t : A => t * z) hcd
  have hdcR (z : A) := congrArg (fun t : A => t * z) hdc
  have reaR (z : A) := congrArg (fun t : A => t * z) rea
  have rebR (z : A) := congrArg (fun t : A => t * z) reb
  have rfaR (z : A) := congrArg (fun t : A => t * z) rfa
  have rfbR (z : A) := congrArg (fun t : A => t * z) rfb
  have ruaR (z : A) := congrArg (fun t : A => t * z) rua
  have rubR (z : A) := congrArg (fun t : A => t * z) rub
  have rvaR (z : A) := congrArg (fun t : A => t * z) rva
  have rvbR (z : A) := congrArg (fun t : A => t * z) rvb
  have r_ecR (z : A) := congrArg (fun t : A => t * z) r_ec
  have redR (z : A) := congrArg (fun t : A => t * z) red
  have rfcR (z : A) := congrArg (fun t : A => t * z) rfc
  have rfdR (z : A) := congrArg (fun t : A => t * z) rfd
  have rucR (z : A) := congrArg (fun t : A => t * z) ruc
  have rudR (z : A) := congrArg (fun t : A => t * z) rud
  have rvcR (z : A) := congrArg (fun t : A => t * z) rvc
  have rvdR (z : A) := congrArg (fun t : A => t * z) rvd
  have reuR (z : A) := congrArg (fun t : A => t * z) reu
  have rfvR (z : A) := congrArg (fun t : A => t * z) rfv
  have hevR (z : A) := congrArg (fun t : A => t * z) hev
  have hfuR (z : A) := congrArg (fun t : A => t * z) hfu
  have rfeeR (z : A) := congrArg (fun t : A => t * z) rfee
  have rffeR (z : A) := congrArg (fun t : A => t * z) rffe
  have rvuuR (z : A) := congrArg (fun t : A => t * z) rvuu
  have rvvuR (z : A) := congrArg (fun t : A => t * z) rvvu
  simp only [mul_assoc, add_mul, sub_mul, smul_mul_assoc, one_mul] at rcaR rdaR rcbR rdbR habR hbaR hcdR hdcR reaR rebR rfaR rfbR ruaR rubR rvaR rvbR r_ecR redR rfcR rfdR rucR rudR rvcR rvdR reuR rfvR hevR hfuR rfeeR rffeR rvuuR rvvuR
  simp only [mul_assoc] at reu rfv rfee rffe rvuu rvvu
  clear hac had hbc hbd hae haf hau hav hce hcf hcu hcv heu hfv heef hffe huuv hvvu
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [*, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc, one_mul, mul_one] <;>
    match_scalars <;> field_simp <;> ring_nf <;> field_simp <;> ring
end OMA.P_mo_223927
open OMA.P_mo_223927
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_223927.main := by
  intro k _ q hq hd x
  have l1m1 := RingQuot.mkAlgHom_rel (S := k) (Rel.l1m1 (k := k) (q := q))
  have m1l1 := RingQuot.mkAlgHom_rel (S := k) (Rel.m1l1 (k := k) (q := q))
  have l2m2 := RingQuot.mkAlgHom_rel (S := k) (Rel.l2m2 (k := k) (q := q))
  have m2l2 := RingQuot.mkAlgHom_rel (S := k) (Rel.m2l2 (k := k) (q := q))
  have l1l2 := RingQuot.mkAlgHom_rel (S := k) (Rel.l1l2 (k := k) (q := q))
  have l1m2 := RingQuot.mkAlgHom_rel (S := k) (Rel.l1m2 (k := k) (q := q))
  have m1l2 := RingQuot.mkAlgHom_rel (S := k) (Rel.m1l2 (k := k) (q := q))
  have m1m2 := RingQuot.mkAlgHom_rel (S := k) (Rel.m1m2 (k := k) (q := q))
  have l1e1 := RingQuot.mkAlgHom_rel (S := k) (Rel.l1e1 (k := k) (q := q))
  have l1e2 := RingQuot.mkAlgHom_rel (S := k) (Rel.l1e2 (k := k) (q := q))
  have l2e1 := RingQuot.mkAlgHom_rel (S := k) (Rel.l2e1 (k := k) (q := q))
  have l2e2 := RingQuot.mkAlgHom_rel (S := k) (Rel.l2e2 (k := k) (q := q))
  have l1f1 := RingQuot.mkAlgHom_rel (S := k) (Rel.l1f1 (k := k) (q := q))
  have l1f2 := RingQuot.mkAlgHom_rel (S := k) (Rel.l1f2 (k := k) (q := q))
  have l2f1 := RingQuot.mkAlgHom_rel (S := k) (Rel.l2f1 (k := k) (q := q))
  have l2f2 := RingQuot.mkAlgHom_rel (S := k) (Rel.l2f2 (k := k) (q := q))
  have e1f1 := RingQuot.mkAlgHom_rel (S := k) (Rel.e1f1 (k := k) (q := q))
  have e2f2 := RingQuot.mkAlgHom_rel (S := k) (Rel.e2f2 (k := k) (q := q))
  have e1f2 := RingQuot.mkAlgHom_rel (S := k) (Rel.e1f2 (k := k) (q := q))
  have e2f1 := RingQuot.mkAlgHom_rel (S := k) (Rel.e2f1 (k := k) (q := q))
  have serreE12 := RingQuot.mkAlgHom_rel (S := k) (Rel.serreE12 (k := k) (q := q))
  have serreE21 := RingQuot.mkAlgHom_rel (S := k) (Rel.serreE21 (k := k) (q := q))
  have serreF12 := RingQuot.mkAlgHom_rel (S := k) (Rel.serreF12 (k := k) (q := q))
  have serreF21 := RingQuot.mkAlgHom_rel (S := k) (Rel.serreF21 (k := k) (q := q))
  simp only [map_mul, map_add, map_sub, map_zero, map_one, map_smul] at l1m1 m1l1 l2m2 m2l2 l1l2 l1m2 m1l2 m1m2 l1e1 l1e2 l1f1 l1f2 l2e1 l2e2 l2f1 l2f2 e1f1 e2f2 e1f2 e2f1 serreE12 serreE21 serreF12 serreF21
  have h1 := core q hq hd (g k q .E1) (g k q .E2) (g k q .F1) (g k q .F2) (g k q .L1) (g k q .M1) (g k q .L2) (g k q .M2)
    l1m1 m1l1 l2m2 m2l2 l1l2 l1m2 m1l2 m1m2 l1e1 l1e2 l1f1 l1f2 l2e1 l2e2 l2f1 l2f2 e1f1 e2f2 e1f2 e2f1 serreE12 serreE21 serreF12 serreF21
  have h2 := core q hq hd (g k q .E2) (g k q .E1) (g k q .F2) (g k q .F1) (g k q .L2) (g k q .M2) (g k q .L1) (g k q .M1)
    l2m2 m2l2 l1m1 m1l1 l1l2.symm m1l2.symm l1m2.symm m1m2.symm l2e2 l2e1 l2f2 l2f1 l1e2 l1e1 l1f2 l1f1 e2f2 e1f1 e2f1 e1f2 serreE21 serreE12 serreF21 serreF12
  change (casimir k q * g k q .E1 = g k q .E1 * casimir k q ∧
    casimir k q * g k q .E2 = g k q .E2 * casimir k q ∧
    casimir k q * g k q .F1 = g k q .F1 * casimir k q ∧
    casimir k q * g k q .F2 = g k q .F2 * casimir k q ∧
    casimir k q * g k q .L1 = g k q .L1 * casimir k q ∧
    casimir k q * g k q .M1 = g k q .M1 * casimir k q ∧
    casimir k q * g k q .L2 = g k q .L2 * casimir k q ∧
    casimir k q * g k q .M2 = g k q .M2 * casimir k q) at h1
  change (casimir' k q * g k q .E2 = g k q .E2 * casimir' k q ∧
    casimir' k q * g k q .E1 = g k q .E1 * casimir' k q ∧
    casimir' k q * g k q .F2 = g k q .F2 * casimir' k q ∧
    casimir' k q * g k q .F1 = g k q .F1 * casimir' k q ∧
    casimir' k q * g k q .L2 = g k q .L2 * casimir' k q ∧
    casimir' k q * g k q .M2 = g k q .M2 * casimir' k q ∧
    casimir' k q * g k q .L1 = g k q .L1 * casimir' k q ∧
    casimir' k q * g k q .M1 = g k q .M1 * casimir' k q) at h2
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel k q) x
  induction y using FreeAlgebra.induction with
  | grade0 s => simp only [AlgHom.commutes]; exact ⟨(Algebra.commutes s _).symm, (Algebra.commutes s _).symm⟩
  | grade1 z => cases z <;> change (casimir k q * g k q _ = _ ∧ casimir' k q * g k q _ = _) <;> tauto
  | mul a b ha hb => simp only [map_mul]; exact ⟨by rw [← mul_assoc, ha.1, mul_assoc, hb.1, mul_assoc], by rw [← mul_assoc, ha.2, mul_assoc, hb.2, mul_assoc]⟩
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha.1, ha.2, hb.1, hb.2, and_self]
