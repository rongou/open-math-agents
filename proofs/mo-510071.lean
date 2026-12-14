import OMAStatements.S_mo_510071
import Mathlib
-- Credit: @pankajarm

namespace X191w6A

def mrg {H : Type} [Mul H] (n : ℕ) (i : Fin n) (g : Fin (n + 1) → H) : Fin n → H :=
  fun j =>
    if hlt : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩
    else if heq : j.1 = i.1 then
      g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
    else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

def cob {H K M : Type} [Mul H] [CommRing K] [AddCommGroup M] [Module K M]
    (act : H → M →ₗ[K] M) (n : ℕ) (c : (Fin n → H) → M) (g : Fin (n + 1) → H) : M :=
  act (g ⟨0, Nat.succ_pos n⟩) (c (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
  (∑ i : Fin n, ((-1 : K) ^ (i.1 + 1)) • c (mrg n i g)) +
  ((-1 : K) ^ (n + 1)) • c (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)

def sn {H : Type} {n : ℕ} (g : Fin n → H) (h : H) : Fin (n + 1) → H :=
  fun j => if hj : j.1 < n then g ⟨j.1, hj⟩ else h

lemma sn_tail {H : Type} {p : ℕ} (g : Fin (p + 1) → H) (h : H) :
    (fun j : Fin (p + 1) => sn g h ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) =
      sn (fun j : Fin p => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h := by
  funext j
  unfold sn
  dsimp only
  split_ifs <;> first | rfl | omega

lemma sn_init {H : Type} {p : ℕ} (g : Fin (p + 1) → H) (h : H) :
    (fun j : Fin (p + 1) => sn g h ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self _)⟩) = g := by
  funext j
  unfold sn
  rw [dif_pos j.2]

lemma sn_mrg_cast {H : Type} [Mul H] {p : ℕ} (g : Fin (p + 1) → H) (h : H) (i : Fin p) :
    mrg (p + 1) (Fin.castSucc i) (sn g h) = sn (mrg p i g) h := by
  funext j
  unfold mrg sn
  simp only [Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

lemma sn_mrg_last {H : Type} [Mul H] {p : ℕ} (g : Fin (p + 1) → H) (h : H) :
    mrg (p + 1) (Fin.last p) (sn g h) =
      sn (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self _)⟩)
        (g (Fin.last p) * h) := by
  funext j
  unfold mrg sn
  simp only [Fin.val_last]
  split_ifs <;> first | rfl | omega

theorem part1 (H K M : Type) [Group H] [CommRing K] [AddCommGroup M] [Module K M]
    (m : ℕ) (e : Fin m ≃ H) (m_inv : K) (hm : (m : K) * m_inv = 1)
    (act : H → M →ₗ[K] M) (p : ℕ) (c : (Fin (p + 1) → H) → M)
    (hc : ∀ g, cob act (p + 1) c g = 0) :
    ∃ b : (Fin p → H) → M, ∀ g, cob act p b g = c g := by
  set k : K := (-1 : K) ^ (p + 1) * m_inv with hk
  let S : (Fin p → H) → M := fun x => ∑ t : Fin m, c (sn x (e t))
  refine ⟨fun x => k • S x, fun g => ?_⟩
  -- summed cocycle identity
  have key : ∀ t : Fin m,
      act (g 0) (c (sn (fun j : Fin p => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (e t))) +
      (∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • c (sn (mrg p i g) (e t))) +
      ((-1 : K) ^ (p + 1)) • c (sn (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self _)⟩)
        (g (Fin.last p) * e t)) +
      ((-1 : K) ^ (p + 2)) • c g = 0 := by
    intro t
    have h := hc (sn g (e t))
    unfold cob at h
    rw [sn_tail, sn_init, Fin.sum_univ_castSucc] at h
    simp only [sn_mrg_cast, sn_mrg_last, Fin.val_castSucc, Fin.val_last] at h
    have h0 : sn g (e t) ⟨0, Nat.succ_pos _⟩ = g 0 := by
      show (if hj : (0:ℕ) < p + 1 then g ⟨0, hj⟩ else e t) = g 0
      rw [dif_pos (Nat.succ_pos p)]; rfl
    rw [h0] at h
    rw [← h]
    abel
  have hsum := Finset.sum_eq_zero (s := Finset.univ) (fun t _ => key t)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have reidx : ∑ t : Fin m, ((-1 : K) ^ (p + 1)) •
      c (sn (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self _)⟩)
        (g (Fin.last p) * e t)) =
      ((-1 : K) ^ (p + 1)) • S (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self _)⟩) := by
    rw [← Finset.smul_sum]
    congr 1
    have := Equiv.sum_comp (e.trans ((Equiv.mulLeft (g (Fin.last p))).trans e.symm))
      (fun t => c (sn (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self _)⟩) (e t)))
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.apply_symm_apply] at this
    exact this
  rw [reidx] at hsum
  have hA : ∑ t : Fin m, act (g 0) (c (sn (fun j : Fin p => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (e t)))
      = act (g 0) (S (fun j : Fin p => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) :=
    (map_sum (act (g 0)) _ _).symm
  have hB : ∑ t : Fin m, ∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • c (sn (mrg p i g) (e t)) =
      ∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • S (mrg p i g) := by
    rw [Finset.sum_comm]
    simp only [S, Finset.smul_sum]
  have hC : ∑ _t : Fin m, ((-1 : K) ^ (p + 2)) • c g = ((m : K) * (-1 : K) ^ (p + 2)) • c g := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [hA, hB, hC] at hsum
  have hX : act (g 0) (S (fun j : Fin p => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      ∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • S (mrg p i g) +
      ((-1 : K) ^ (p + 1)) • S (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self _)⟩)
      = -(((m : K) * (-1 : K) ^ (p + 2)) • c g) := eq_neg_of_add_eq_zero_left hsum
  have hk1 : k * -((m : K) * (-1 : K) ^ (p + 2)) = 1 := by
    rw [hk]
    have : ((-1 : K) ^ (p + 1)) * (-1) ^ (p + 2) = -1 := by
      rw [← pow_add, show p + 1 + (p + 2) = 2 * (p + 1) + 1 by ring, pow_succ, pow_mul]; simp
    linear_combination (-(-1 : K) ^ (p + 1) * (-1) ^ (p + 2)) * hm + (-1 : K) * this
  have hfin : k • (act (g 0) (S (fun j : Fin p => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
      ∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • S (mrg p i g) +
      ((-1 : K) ^ (p + 1)) • S (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self _)⟩))
      = c g := by
    rw [hX, ← neg_smul, smul_smul, hk1, one_smul]
  rw [← hfin]
  unfold cob
  simp only [smul_add, Finset.smul_sum, map_smul, smul_comm k]
  rfl

lemma mrg_comp {G H : Type} [Mul G] [Mul H] (π : G → H)
    (hπ : ∀ g₁ g₂, π (g₁ * g₂) = π g₁ * π g₂) (n : ℕ) (i : Fin n) (g : Fin (n + 1) → G) :
    (fun j => π (mrg n i g j)) = mrg n i (fun j => π (g j)) := by
  funext j
  unfold mrg
  split_ifs <;> simp [hπ]

lemma cob_comp {G H K M : Type} [Mul G] [Mul H] [CommRing K] [AddCommGroup M] [Module K M]
    (π : G → H) (hπ : ∀ g₁ g₂, π (g₁ * g₂) = π g₁ * π g₂) (actH : H → M →ₗ[K] M)
    (n : ℕ) (f : (Fin n → H) → M) (g : Fin (n + 1) → G) :
    cob (fun x => actH (π x)) n (fun y => f (fun j => π (y j))) g =
      cob actH n f (fun j => π (g j)) := by
  unfold cob
  simp only [mrg_comp π hπ]

theorem part2 (G H K M : Type) [Group G] [Group H] [CommRing K] [AddCommGroup M] [Module K M]
    (m : ℕ) (e : Fin m ≃ H) (m_inv : K) (hm : (m : K) * m_inv = 1)
    (π : G → H) (hπ : ∀ g₁ g₂, π (g₁ * g₂) = π g₁ * π g₂)
    (actH : H → M →ₗ[K] M) (p : ℕ)
    (c : (Fin (p + 1) → G) → M) (cH : (Fin (p + 1) → H) → M)
    (hcf : ∀ g, c g = cH (fun j => π (g j))) (hsurj : ∀ h, ∃ g, π g = h)
    (hc : ∀ g, cob (fun x => actH (π x)) (p + 1) c g = 0) :
    ∃ (b : (Fin p → G) → M) (bH : (Fin p → H) → M),
      (∀ g, b g = bH (fun j => π (g j))) ∧
      (∀ g, cob (fun x => actH (π x)) p b g = c g) := by
  have hcfun : c = fun y => cH (fun j => π (y j)) := funext hcf
  have hcH : ∀ h, cob actH (p + 1) cH h = 0 := by
    intro h
    choose s hs using hsurj
    have := hc (fun j => s (h j))
    rw [hcfun, cob_comp π hπ] at this
    simpa [hs] using this
  obtain ⟨bH, hbH⟩ := part1 H K M m e m_inv hm actH p cH hcH
  refine ⟨fun y => bH (fun j => π (y j)), bH, fun g => rfl, fun g => ?_⟩
  rw [cob_comp π hπ, hbH, hcf]

theorem part3 (E : ℕ → ℕ → ℕ → Type)
      [∀ r p q, AddCommGroup (E r p q)]
      (d : ∀ r p q, E r p q →+ E r (p + r) (q - (r - 1)))
      (step : ∀ r q, 2 ≤ r →
        (∀ x : E r 0 q, d r 0 q x = 0) →
        (E r 0 q →+ E (r + 1) 0 q))
      (hz : ∀ r p q, 2 ≤ r → (∀ x : E r p q, x = 0) → ∀ y : E (r + 1) p q, y = 0)
      (hstep : ∀ r q (hr : 2 ≤ r) (hd : ∀ x : E r 0 q, d r 0 q x = 0),
        (∀ x, step r q hr hd x = 0 → x = 0) ∧
        (∀ y, ∃ x, step r q hr hd x = y))
      (h2 : ∀ p q, 1 ≤ p → ∀ x : E 2 p q, x = 0) :
      (∀ r p q, 2 ≤ r → 1 ≤ p → ∀ x : E r p q, x = 0) ∧
      (∀ r p q, 2 ≤ r → ∀ x : E r p q, d r p q x = 0) ∧
      (∀ r q, 2 ≤ r → ∃ (f : E 2 0 q →+ E r 0 q),
        (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y)) := by
  have A : ∀ r p q, 2 ≤ r → 1 ≤ p → ∀ x : E r p q, x = 0 := by
    intro r p q hr hp
    induction r, hr using Nat.le_induction with
    | base => exact h2 p q hp
    | succ r hr ih => exact hz r p q hr ih
  have D : ∀ r p q, 2 ≤ r → ∀ x : E r p q, d r p q x = 0 := by
    intro r p q hr x
    exact A r (p + r) _ hr (by omega) _
  refine ⟨A, D, ?_⟩
  intro r q hr
  induction r, hr using Nat.le_induction with
  | base => exact ⟨AddMonoidHom.id _, fun x hx => hx, fun y => ⟨y, rfl⟩⟩
  | succ r hr ih =>
    obtain ⟨f, hf1, hf2⟩ := ih
    obtain ⟨s1, s2⟩ := hstep r q hr (D r 0 q hr)
    refine ⟨(step r q hr (D r 0 q hr)).comp f, fun x hx => hf1 x (s1 _ hx), fun y => ?_⟩
    obtain ⟨x, rfl⟩ := s2 y
    obtain ⟨z, rfl⟩ := hf2 x
    exact ⟨z, rfl⟩

theorem part4 (G H M : Type) [Group G] [Group H] [AddCommGroup M]
      (m : ℕ) (hm : 0 < m) (e : Fin m ≃ H)
      (π : G → H) (φ : G → M) (φH : H → M)
      (hπ : ∀ g₁ g₂, π (g₁ * g₂) = π g₁ * π g₂)
      (hφ : ∀ g, φ g = φH (π g))
      (hadd : ∀ g₁ g₂, φ (g₁ * g₂) = φ g₁ + φ g₂)
      (_hs : ∀ h, ∃ g, π g = h)
      (htf : ∀ (n : ℕ) (x : M), 0 < n → n • x = 0 → x = 0) (g : G) : φ g = 0 := by
  have hpowφ : ∀ n : ℕ, φ (g ^ n) = n • φ g := by
    intro n
    induction n with
    | zero =>
      have h1 := hadd 1 1
      rw [mul_one] at h1
      simp only [pow_zero, zero_smul]
      exact (left_eq_add.mp h1)
    | succ n ih => rw [pow_succ, hadd, ih, succ_nsmul]
  have hpowπ : ∀ n : ℕ, π (g ^ n) = π g ^ n := by
    intro n
    induction n with
    | zero =>
      have h1 := hπ 1 1
      rw [mul_one] at h1
      simpa using (left_eq_mul.mp h1)
    | succ n ih => rw [pow_succ, hπ, ih, pow_succ]
  letI : Fintype H := Fintype.ofEquiv (Fin m) e
  have hcard : Fintype.card H = m := by
    rw [← Fintype.card_fin m]; exact Fintype.card_congr e.symm
  have h1 : π (g ^ m) = π 1 := by
    rw [hpowπ, ← hcard, pow_card_eq_one, ← pow_zero g, hpowπ 0, pow_zero]
  have h2 : m • φ g = 0 := by
    rw [← hpowφ, hφ, h1, ← hφ, ← pow_zero g, hpowφ, zero_smul]
  exact htf m _ hm h2

theorem solution_aux : type_of% @OMA.S_mo_510071.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H K M _ _ _ _ m e m_inv hm act _ _ p merge coboundary c hc
    exact part1 H K M m e m_inv hm act p c hc
  · intro G H K M _ _ _ _ _ m e m_inv hm π hπ actH _ _ p mergeG coboundaryG c cH hcf hs hc
    exact part2 G H K M m e m_inv hm π hπ actH p c cH hcf hs hc
  · intro E _ d step hz hstep h2
    exact part3 E d step hz hstep h2
  · intro G H M _ _ _ m hm e π φ φH hπ hφ hadd hs htf g
    exact part4 G H M m hm e π φ φH hπ hφ hadd hs htf g

end X191w6A

theorem OMA.solution : type_of% @OMA.S_mo_510071.main := X191w6A.solution_aux
