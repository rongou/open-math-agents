import OMAStatements.S_mo_267630

open OMA.S_mo_267630

private lemma comm_self_zero {A : Type*} [Ring A] (x : A) : comm x x = 0 := by
  simp [OMA.S_mo_267630.comm]

private lemma comm_antisymm {A : Type*} [Ring A] (x y : A) : comm x y = -comm y x := by
  simp [OMA.S_mo_267630.comm]

private lemma comm_add_right {A : Type*} [Ring A] (x y z : A) :
    comm x (y + z) = comm x y + comm x z := by
  simp only [OMA.S_mo_267630.comm]; noncomm_ring

private lemma comm_sub_right {A : Type*} [Ring A] (x y z : A) :
    comm x (y - z) = comm x y - comm x z := by
  simp only [OMA.S_mo_267630.comm]; noncomm_ring

private lemma comm_mul_right {A : Type*} [Ring A] (x y z : A) :
    comm x (y * z) = comm x y * z + y * comm x z := by
  simp only [OMA.S_mo_267630.comm]; noncomm_ring

private lemma comm_ofNat_mul_right {A : Type*} [Ring A] (x y : A) :
    comm x (2 * y) = 2 * comm x y := by
  simp only [OMA.S_mo_267630.comm]; noncomm_ring

private lemma comm_Z_any {A : Type*} [Ring A] [Algebra ℂ A] (r : JacobiRep A) :
    comm r.Z r.H = 0 ∧ comm r.Z r.E = 0 ∧ comm r.Z r.F = 0 ∧
    comm r.Z r.P = 0 ∧ comm r.Z r.Q = 0 ∧ comm r.Z r.Z = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, comm_self_zero r.Z⟩
  · rw [comm_antisymm, r.hHZ, neg_zero]
  · rw [comm_antisymm, r.hEZ, neg_zero]
  · rw [comm_antisymm, r.hFZ, neg_zero]
  · rw [comm_antisymm, r.hPZ, neg_zero]
  · rw [comm_antisymm, r.hQZ, neg_zero]

private lemma comm_P_shifted {A : Type*} [Ring A] [Algebra ℂ A] (r : JacobiRep A) :
    comm r.P (shiftedH r) = 0 ∧ comm r.P (shiftedE r) = 0 ∧ comm r.P (shiftedF r) = 0 := by
  have hPH : comm r.P r.H = -r.P := by rw [comm_antisymm, r.hHP]
  have hPE : comm r.P r.E = 0 := by rw [comm_antisymm, r.hEP, neg_zero]
  have hPF : comm r.P r.F = -r.Q := by rw [comm_antisymm, r.hFP]
  have hQP : comm r.Q r.P = -r.Z := by rw [comm_antisymm, r.hPQ]
  have hPZ := r.hPZ
  have hZP : comm r.Z r.P = 0 := by rw [comm_antisymm, r.hPZ, neg_zero]
  have hZQ : comm r.Z r.Q = 0 := by rw [comm_antisymm, r.hQZ, neg_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftedH
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_mul_right, comm_mul_right, hPZ, hPH, comm_self_zero, r.hPQ]
    have h1 : r.P * r.Z = r.Z * r.P := sub_eq_zero.mp hPZ
    rw [h1]; noncomm_ring
  · unfold shiftedE
    rw [comm_sub_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        hPZ, hPE, comm_self_zero]
    noncomm_ring
  · unfold shiftedF
    rw [comm_add_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        hPZ, hPF, r.hPQ]
    have h1 : r.Q * r.Z = r.Z * r.Q := sub_eq_zero.mp r.hQZ
    rw [h1]; noncomm_ring

private lemma comm_Q_shifted {A : Type*} [Ring A] [Algebra ℂ A] (r : JacobiRep A) :
    comm r.Q (shiftedH r) = 0 ∧ comm r.Q (shiftedE r) = 0 ∧ comm r.Q (shiftedF r) = 0 := by
  have hQH : comm r.Q r.H = r.Q := by rw [comm_antisymm, r.hHQ, neg_neg]
  have hQE : comm r.Q r.E = -r.P := by rw [comm_antisymm, r.hEQ]
  have hQF : comm r.Q r.F = 0 := by rw [comm_antisymm, r.hFQ, neg_zero]
  have hQP : comm r.Q r.P = -r.Z := by rw [comm_antisymm, r.hPQ]
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftedH
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_mul_right, comm_mul_right, r.hQZ, hQH, comm_self_zero, hQP]
    have h1 : r.Q * r.Z = r.Z * r.Q := sub_eq_zero.mp r.hQZ
    rw [mul_neg, h1]; noncomm_ring
  · unfold shiftedE
    rw [comm_sub_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        r.hQZ, hQE, hQP]
    have h1 : r.P * r.Z = r.Z * r.P := sub_eq_zero.mp r.hPZ
    simp only [mul_neg, h1]; noncomm_ring
  · unfold shiftedF
    rw [comm_add_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        r.hQZ, hQF, comm_self_zero]
    noncomm_ring

private lemma comm_Z_shifted {A : Type*} [Ring A] [Algebra ℂ A] (r : JacobiRep A) :
    comm r.Z (shiftedH r) = 0 ∧ comm r.Z (shiftedE r) = 0 ∧ comm r.Z (shiftedF r) = 0 := by
  obtain ⟨hZH, hZE, hZF, hZP, hZQ, hZZ⟩ := comm_Z_any r
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftedH
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_mul_right, comm_mul_right, hZZ, hZH, hZP, hZQ]
    noncomm_ring
  · unfold shiftedE
    rw [comm_sub_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        hZZ, hZE, hZP]
    noncomm_ring
  · unfold shiftedF
    rw [comm_add_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        hZZ, hZF, hZQ]
    noncomm_ring

private lemma comm_H_shifted {A : Type*} [Ring A] [Algebra ℂ A] (r : JacobiRep A) :
    comm r.H (shiftedH r) = 0 ∧
    comm r.H (shiftedE r) = 2 * shiftedE r ∧
    comm r.H (shiftedF r) = -(2 * shiftedF r) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftedH
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_mul_right, comm_mul_right, r.hHZ, comm_self_zero, r.hHP, r.hHQ]
    noncomm_ring
  · unfold shiftedE
    rw [comm_sub_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        r.hHZ, r.hHE, r.hHP]
    noncomm_ring
  · unfold shiftedF
    rw [comm_add_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        r.hHZ, r.hHF, r.hHQ]
    noncomm_ring

private lemma comm_E_shifted {A : Type*} [Ring A] [Algebra ℂ A] (r : JacobiRep A) :
    comm r.E (shiftedH r) = -(2 * shiftedE r) ∧
    comm r.E (shiftedE r) = 0 ∧
    comm r.E (shiftedF r) = shiftedH r := by
  have hEH : comm r.E r.H = -(2 * r.E) := by rw [comm_antisymm, r.hHE]
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftedH shiftedE
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_mul_right, comm_mul_right, r.hEZ, hEH, r.hEP, r.hEQ]
    noncomm_ring
  · unfold shiftedE
    rw [comm_sub_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        r.hEZ, comm_self_zero, r.hEP]
    noncomm_ring
  · unfold shiftedF shiftedH
    rw [comm_add_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        r.hEZ, r.hEF, r.hEQ]
    noncomm_ring

private lemma comm_F_shifted {A : Type*} [Ring A] [Algebra ℂ A] (r : JacobiRep A) :
    comm r.F (shiftedH r) = 2 * shiftedF r ∧
    comm r.F (shiftedE r) = -shiftedH r ∧
    comm r.F (shiftedF r) = 0 := by
  have hFH : comm r.F r.H = 2 * r.F := by rw [comm_antisymm, r.hHF, neg_neg]
  have hFE : comm r.F r.E = -r.H := by rw [comm_antisymm, r.hEF]
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftedH shiftedF
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_mul_right, comm_mul_right, r.hFZ, hFH, r.hFP, r.hFQ]
    noncomm_ring
  · unfold shiftedE shiftedH
    rw [comm_sub_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        r.hFZ, hFE, r.hFP]
    noncomm_ring
  · unfold shiftedF
    rw [comm_add_right, comm_mul_right, comm_ofNat_mul_right, comm_mul_right,
        r.hFZ, comm_self_zero, r.hFQ]
    noncomm_ring

theorem OMA.solution : type_of% @OMA.S_mo_267630.main := by
  intro A _ _ r
  refine ⟨⟨r.hHZ, r.hEZ, r.hFZ, r.hPZ, r.hQZ, comm_self_zero r.Z⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := comm_H_shifted r
    unfold jacobiCasimir
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_ofNat_mul_right, comm_mul_right, comm_mul_right, h1, h2, h3]
    noncomm_ring
  · obtain ⟨h1, h2, h3⟩ := comm_E_shifted r
    unfold jacobiCasimir
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_ofNat_mul_right, comm_mul_right, comm_mul_right, h1, h2, h3]
    noncomm_ring
  · obtain ⟨h1, h2, h3⟩ := comm_F_shifted r
    unfold jacobiCasimir
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_ofNat_mul_right, comm_mul_right, comm_mul_right, h1, h2, h3]
    noncomm_ring
  · obtain ⟨h1, h2, h3⟩ := comm_P_shifted r
    unfold jacobiCasimir
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_ofNat_mul_right, comm_mul_right, comm_mul_right, h1, h2, h3]
    noncomm_ring
  · obtain ⟨h1, h2, h3⟩ := comm_Q_shifted r
    unfold jacobiCasimir
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_ofNat_mul_right, comm_mul_right, comm_mul_right, h1, h2, h3]
    noncomm_ring
  · obtain ⟨h1, h2, h3⟩ := comm_Z_shifted r
    unfold jacobiCasimir
    rw [comm_add_right, comm_add_right, comm_mul_right, comm_ofNat_mul_right,
        comm_ofNat_mul_right, comm_mul_right, comm_mul_right, h1, h2, h3]
    noncomm_ring
