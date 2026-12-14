import OMAStatements.S_mo_440876
import Mathlib

/-! Disproof of mo-440876: the element a b a b c d b a d c d c of the free product of four copies of
C2 is not a product of order-two elements pairwise non-conjugate in the subgroup they generate. -/
namespace OMA.Helpers
open OMA.S_mo_440876

/-! (a) basics -/

/-- the standard generator -/
def m4408sig (n : ℕ) (i : Fin n) : FreeC2 n :=
  Monoid.CoprodI.of (i := i) (Multiplicative.ofAdd (1 : ZMod 2))

theorem m4408_c2_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  induction x using Multiplicative.rec with
  | ofAdd a =>
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl
    · left; rfl
    · right; rfl

theorem m4408sig_mul_self (n : ℕ) (i : Fin n) : m4408sig n i * m4408sig n i = 1 := by
  unfold m4408sig
  rw [← map_mul]
  have : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  rw [this, map_one]

theorem m4408sig_ne_one (n : ℕ) (i : Fin n) : m4408sig n i ≠ 1 := by
  unfold m4408sig
  intro h
  rw [← map_one (Monoid.CoprodI.of (M := fun _ : Fin n => Multiplicative (ZMod 2)) (i := i))] at h
  have := Monoid.CoprodI.of_injective i h
  exact absurd this (by decide)

theorem m4408_order_two {G : Type*} [Group G] (x : G) (h1 : x * x = 1) (h2 : x ≠ 1) :
    orderOf x = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [pow_two]; exact h1) h2

theorem m4408_conj_order {G : Type*} [Group G] (x u : G) (h1 : x * x = 1) (h2 : x ≠ 1) :
    orderOf (u * x * u⁻¹) = 2 := by
  apply m4408_order_two
  · calc u * x * u⁻¹ * (u * x * u⁻¹) = u * (x * x) * u⁻¹ := by group
      _ = 1 := by rw [h1]; group
  · intro h
    apply h2
    calc x = u⁻¹ * (u * x * u⁻¹) * u := by group
      _ = 1 := by rw [h]; group

theorem m4408sig_order (n : ℕ) (i : Fin n) : orderOf (m4408sig n i) = 2 :=
  m4408_order_two _ (m4408sig_mul_self n i) (m4408sig_ne_one n i)

/-- homomorphism out of C2 sending the generator to an involution -/
def m4408c2hom {K : Type*} [Group K] (k : K) (hk : k * k = 1) :
    Multiplicative (ZMod 2) →* K :=
  MonoidHom.mk' (fun x => if Multiplicative.toAdd x = 0 then 1 else k) (by
    intro a b
    rcases m4408_c2_cases a with rfl | rfl <;> rcases m4408_c2_cases b with rfl | rfl
    all_goals first
      | (simp; done)
      | (rw [show (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1
            from by decide]; simp [hk]))

theorem m4408c2hom_gen {K : Type*} [Group K] (k : K) (hk : k * k = 1) :
    m4408c2hom k hk (Multiplicative.ofAdd (1 : ZMod 2)) = k := by
  simp [m4408c2hom]

/-- homomorphism out of FreeC2 n from involutions -/
def m4408lift {n : ℕ} {K : Type*} [Group K] (k : Fin n → K) (hk : ∀ i, k i * k i = 1) :
    FreeC2 n →* K :=
  Monoid.CoprodI.lift (fun i => m4408c2hom (k i) (hk i))

theorem m4408lift_sig {n : ℕ} {K : Type*} [Group K] (k : Fin n → K) (hk : ∀ i, k i * k i = 1)
    (i : Fin n) : m4408lift k hk (m4408sig n i) = k i := by
  simp [m4408lift, m4408sig, Monoid.CoprodI.lift_of, m4408c2hom_gen]

/-- every element is a product of generators -/
theorem m4408_induction {n : ℕ} {motive : FreeC2 n → Prop} (g : FreeC2 n) (one : motive 1)
    (mul : ∀ i x, motive x → motive (m4408sig n i * x)) : motive g := by
  induction g using Monoid.CoprodI.induction_left with
  | one => exact one
  | mul m x ih =>
    rcases m4408_c2_cases m with rfl | rfl
    · simpa using ih
    · exact mul _ x ih

theorem m4408_gen_list {n : ℕ} (g : FreeC2 n) :
    ∃ L : List (Fin n), (L.map (m4408sig n)).prod = g := by
  induction g using m4408_induction with
  | one => exact ⟨[], rfl⟩
  | mul i x ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨i :: L, by simp [hL]⟩


/-! (b) the certificate -/

section cert
variable {G X A : Type*} [Group G] [AddCommGroup A]

/-- elements of the closure of S act on the fibre over x0 by a translation -/
theorem m4408_cert_closure (θ : G →* Equiv.Perm (X × A)) (x0 : X) (S : Set G)
    (hS : ∀ s ∈ S, ∃ a : A, ∀ v, θ s (x0, v) = (x0, v + a)) :
    ∀ h ∈ Subgroup.closure S, ∃ a : A, ∀ v, θ h (x0, v) = (x0, v + a) := by
  intro h hh
  induction hh using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => exact ⟨0, fun v => by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨ax, hx⟩ := ihx
    obtain ⟨ay, hy⟩ := ihy
    refine ⟨ay + ax, fun v => ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, hy, hx, add_assoc]
  | inv x _ ihx =>
    obtain ⟨ax, hx⟩ := ihx
    refine ⟨-ax, fun v => ?_⟩
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx]
    simp

/-- conjugating by an element of the closure does not change the action on (x0, 0) -/
theorem m4408_cert_conj (θ : G →* Equiv.Perm (X × A)) (x0 : X) (S : Set G)
    (hS : ∀ s ∈ S, ∃ a : A, ∀ v, θ s (x0, v) = (x0, v + a)) (h s : G)
    (hh : h ∈ Subgroup.closure S) (hs : s ∈ S) :
    θ (h * s * h⁻¹) (x0, 0) = θ s (x0, 0) := by
  obtain ⟨ah, hah⟩ := m4408_cert_closure θ x0 S hS h hh
  obtain ⟨as, has⟩ := hS s hs
  have hinv : θ h⁻¹ (x0, 0) = (x0, -ah) := by
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hah]; simp
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, has, hah, has]
  congr 1
  abel

/-- the certificate: distinct values on (x0,0) give pairwise non-conjugate list elements -/
theorem m4408_cert_list (θ : G →* Equiv.Perm (X × A)) (x0 : X) (l : List G)
    (hl : ∀ s ∈ l, ∃ a : A, ∀ v, θ s (x0, v) = (x0, v + a))
    (hinj : ∀ i j : Fin l.length, i ≠ j → θ (l.get i) (x0, 0) ≠ θ (l.get j) (x0, 0)) :
    ∀ i j : Fin l.length, i ≠ j →
      ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j := by
  rintro i j hij ⟨h, hh, he⟩
  apply hinj i j hij
  rw [← he]
  exact (m4408_cert_conj θ x0 {x | x ∈ l} hl h (l.get i) hh (List.get_mem l i)).symm

/-- skew-product involution (x, v) -> (pi x, v + c x) -/
def m4408skew (pi : X → X) (c : X → A) (h : ∀ x, pi (pi x) = x ∧ c (pi x) + c x = 0) :
    Equiv.Perm (X × A) where
  toFun p := (pi p.1, p.2 + c p.1)
  invFun p := (pi p.1, p.2 + c p.1)
  left_inv p := by
    obtain ⟨h1, h2⟩ := h p.1
    have h2' : c p.1 + c (pi p.1) = 0 := by rw [add_comm]; exact h2
    ext
    · simp [h1]
    · simp [add_assoc, h2']
  right_inv p := by
    obtain ⟨h1, h2⟩ := h p.1
    have h2' : c p.1 + c (pi p.1) = 0 := by rw [add_comm]; exact h2
    ext
    · simp [h1]
    · simp [add_assoc, h2']

theorem m4408skew_apply (pi : X → X) (c : X → A) (h : ∀ x, pi (pi x) = x ∧ c (pi x) + c x = 0)
    (x : X) (v : A) : m4408skew pi c h (x, v) = (pi x, v + c x) := rfl

theorem m4408skew_sq (pi : X → X) (c : X → A) (h : ∀ x, pi (pi x) = x ∧ c (pi x) + c x = 0) :
    m4408skew pi c h * m4408skew pi c h = 1 := by
  ext p
  · obtain ⟨h1, h2⟩ := h p.1
    rw [Equiv.Perm.mul_apply]
    show pi (pi p.1) = ((1 : Equiv.Perm (X × A)) p).1
    simp [h1]
  · obtain ⟨h1, h2⟩ := h p.1
    rw [Equiv.Perm.mul_apply]
    show p.2 + c p.1 + c (pi p.1) = ((1 : Equiv.Perm (X × A)) p).2
    rw [add_assoc, add_comm (c p.1), h2]
    simp

end cert

/-- the action of FreeC2 n built from skew involutions -/
def m4408theta {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X) (c : Fin n → X → A)
    (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0) :
    FreeC2 n →* Equiv.Perm (X × A) :=
  m4408lift (fun i => m4408skew (pi i) (c i) (h i)) (fun i => m4408skew_sq _ _ _)

theorem m4408theta_sig {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X)
    (c : Fin n → X → A) (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0) (i : Fin n)
    (x : X) (v : A) : m4408theta pi c h (m4408sig n i) (x, v) = (pi i x, v + c i x) := by
  simp [m4408theta, m4408lift_sig, m4408skew_apply]

/-- m4408theta commutes with translations of A -/
theorem m4408theta_transl {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X)
    (c : Fin n → X → A) (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0)
    (g : FreeC2 n) : ∀ x v, m4408theta pi c h g (x, v) =
      ((m4408theta pi c h g (x, 0)).1, v + (m4408theta pi c h g (x, 0)).2) := by
  induction g using m4408_induction with
  | one => intro x v; simp
  | mul i y ih =>
    intro x v
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih x v, m4408theta_sig,
      m4408theta_sig]
    simp only [Prod.mk.injEq, true_and]
    abel

theorem m4408theta_fix {n : ℕ} {X A : Type*} [AddCommGroup A] (pi : Fin n → X → X)
    (c : Fin n → X → A) (h : ∀ i x, pi i (pi i x) = x ∧ c i (pi i x) + c i x = 0)
    (g : FreeC2 n) (x0 : X) (a : A) (hg : m4408theta pi c h g (x0, 0) = (x0, a)) :
    ∀ v, m4408theta pi c h g (x0, v) = (x0, v + a) := by
  intro v
  rw [m4408theta_transl, hg]

/-! (c) conjugation invariance -/

/-- the property of the statement for a list -/
def m4408good {G : Type*} [Group G] (l : List G) : Prop :=
  (∀ s ∈ l, orderOf s = 2) ∧
    ∀ i j : Fin l.length, i ≠ j →
      ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j

theorem m4408good_map {G : Type*} [Group G] (φ : G ≃* G) (l : List G) (hl : m4408good l) :
    m4408good (l.map φ) := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact (orderOf_injective φ.toMonoidHom φ.injective t).trans (h1 t ht)
  · rintro i j hij ⟨h, hh, he⟩
    have hcl : Subgroup.closure {x | x ∈ l.map φ} = (Subgroup.closure {x | x ∈ l}).map φ.toMonoidHom := by
      rw [MonoidHom.map_closure]
      congr 1
      ext x
      simp
    rw [hcl] at hh
    obtain ⟨h0, hh0, rfl⟩ := Subgroup.mem_map.mp hh
    refine h2 (Fin.cast (List.length_map _) i) (Fin.cast (List.length_map _) j) ?_ ⟨h0, hh0, ?_⟩
    · intro e; apply hij; ext; simpa using congrArg Fin.val e
    · apply φ.injective
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] at he ⊢
      rw [map_mul, map_mul, map_inv]
      exact he

theorem m4408_conj_invariant {n : ℕ} (g u : FreeC2 n)
    (hg : ∃ l : List (FreeC2 n), m4408good l ∧ l.prod = g) :
    ∃ l : List (FreeC2 n), m4408good l ∧ l.prod = u * g * u⁻¹ := by
  obtain ⟨l, hl, rfl⟩ := hg
  refine ⟨l.map (MulAut.conj u), m4408good_map _ l hl, ?_⟩
  rw [← MonoidHom.coe_coe, ← map_list_prod]
  simp

theorem m4408_of_good {n : ℕ} (hall : ∀ g : FreeC2 n, ∃ l : List (FreeC2 n), m4408good l ∧ l.prod = g) :
    ∀ g : FreeC2 n, ∃ l : List (FreeC2 n),
      (∀ s ∈ l, orderOf s = 2) ∧ l.prod = g ∧
      ∀ i j : Fin l.length, i ≠ j →
        ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j := by
  intro g
  obtain ⟨l, ⟨h1, h2⟩, h3⟩ := hall g
  exact ⟨l, h1, h3, h2⟩

/-! (d) test: s0 s1 s0 s1 in FreeC2 2 = s0 * (s1 s0 s1) -/

def m4408tpi : Fin 2 → Fin 2 → Fin 2 := ![fun x => x, fun x => 1 - x]
def m4408tc : Fin 2 → Fin 2 → ZMod 2 × ZMod 2 := ![![(1, 0), (0, 1)], fun _ => 0]

theorem m4408th : ∀ i x, m4408tpi i (m4408tpi i x) = x ∧ m4408tc i (m4408tpi i x) + m4408tc i x = 0 := by
  decide

theorem m4408_test :
    ∃ l : List (FreeC2 2), m4408good l ∧ l.prod = m4408sig 2 0 * m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1 := by
  have hinv : (m4408sig 2 1)⁻¹ = m4408sig 2 1 := inv_eq_of_mul_eq_one_right (m4408sig_mul_self 2 1)
  refine ⟨[m4408sig 2 0, m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1], ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact m4408sig_order 2 0
    · have := m4408_conj_order (m4408sig 2 0) (m4408sig 2 1) (m4408sig_mul_self 2 0)
        (m4408sig_ne_one 2 0)
      rwa [hinv] at this
  · let θ := m4408theta m4408tpi m4408tc m4408th
    have v0 : θ (m4408sig 2 0) (0, 0) = (0, (1, 0)) := by
      simp only [θ, m4408theta_sig]; decide
    have v1 : θ (m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1) (0, 0) = (0, (0, 1)) := by
      simp only [θ, map_mul, Equiv.Perm.mul_apply, m4408theta_sig]; decide
    apply m4408_cert_list θ 0
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨_, m4408theta_fix _ _ _ _ 0 _ v0⟩
      · exact ⟨_, m4408theta_fix _ _ _ _ 0 _ v1⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [List.get_eq_getElem]
        show θ (m4408sig 2 0) (0, 0) ≠ θ (m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1) (0, 0)
        rw [v0, v1]; decide
      · show θ (m4408sig 2 1 * m4408sig 2 0 * m4408sig 2 1) (0, 0) ≠ θ (m4408sig 2 0) (0, 0)
        rw [v0, v1]; decide
      · exact absurd rfl hij
  · simp [mul_assoc]

/-! (e) the general deletion certificate
A word is a list of letters with a flag (true = deleted, gives a list element).  X is any type with
involutions pi; the cocycle marks every fixed pair (x, i). -/

section deletion
variable {n : ℕ} {X : Type*} [DecidableEq X]

/-- cocycle: indicator of the fixed pair (x, i) -/
def m4408coc (pi : Fin n → X → X) (i : Fin n) (x : X) : X × Fin n → ZMod 2 :=
  if pi i x = x then Pi.single (x, i) 1 else 0

theorem m4408coc_h (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) :
    ∀ i x, pi i (pi i x) = x ∧ m4408coc pi i (pi i x) + m4408coc pi i x = 0 := by
  intro i x
  refine ⟨hpi i x, ?_⟩
  unfold m4408coc
  by_cases hx : pi i x = x
  · rw [hx, if_pos hx]
    ext y
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  · have hx' : pi i (pi i x) ≠ pi i x := by rw [hpi]; exact fun h => hx h.symm
    rw [if_neg hx, if_neg hx', add_zero]

/-- the action used by the deletion certificate -/
def m4408thD (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) :
    FreeC2 n →* Equiv.Perm (X × (X × Fin n → ZMod 2)) :=
  m4408theta pi (m4408coc pi) (m4408coc_h pi hpi)

/-- value of a reflection p * sig i * p⁻¹ at (x0, 0) when the walk of p ends at a fixed point -/
theorem m4408thD_refl (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) (x0 : X)
    (p : FreeC2 n) (i : Fin n) (hfix : pi i (m4408thD pi hpi p⁻¹ (x0, 0)).1 =
      (m4408thD pi hpi p⁻¹ (x0, 0)).1) :
    m4408thD pi hpi (p * m4408sig n i * p⁻¹) (x0, 0) =
      (x0, Pi.single ((m4408thD pi hpi p⁻¹ (x0, 0)).1, i) 1) := by
  set q := m4408thD pi hpi p⁻¹ (x0, 0) with hq
  have h1 : m4408thD pi hpi (m4408sig n i) q = (q.1, q.2 + Pi.single (q.1, i) 1) := by
    unfold m4408thD
    rw [m4408theta_sig]
    unfold m4408coc
    rw [if_pos hfix, hfix]
  have h2 : m4408thD pi hpi p q = (x0, 0) := by
    rw [hq, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
  have h3 : m4408thD pi hpi p (q.1, q.2 + Pi.single (q.1, i) 1) =
      (x0, Pi.single (q.1, i) 1) := by
    unfold m4408thD at h2 ⊢
    rw [m4408theta_transl] at h2 ⊢
    have e1 := congrArg Prod.fst h2
    have e2 := congrArg Prod.snd h2
    simp only at e1 e2
    rw [e1]
    simp only [Prod.mk.injEq, true_and]
    rw [add_right_comm, e2, zero_add]
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h3]

theorem m4408_single_ne {Y : Type*} [DecidableEq Y] (a b : Y) (h : a ≠ b) :
    (Pi.single a 1 : Y → ZMod 2) ≠ Pi.single b 1 := by
  intro e
  have := congrFun e a
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h] at this
  exact one_ne_zero this

/-- product of the flagged word -/
def m4408wprod : List (Fin n × Bool) → FreeC2 n
  | [] => 1
  | a :: W => m4408sig n a.1 * m4408wprod W

/-- product of the kept letters -/
def m4408kept : List (Fin n × Bool) → FreeC2 n
  | [] => 1
  | (i, true) :: W => m4408kept W
  | (i, false) :: W => m4408sig n i * m4408kept W

/-- the list elements: reflections at the deleted letters, p = kept prefix -/
def m4408refls (p : FreeC2 n) : List (Fin n × Bool) → List (FreeC2 n)
  | [] => []
  | (i, true) :: W => (p * m4408sig n i * p⁻¹) :: m4408refls p W
  | (i, false) :: W => m4408refls (p * m4408sig n i) W

/-- the conjugators of the list elements -/
def m4408conjs (p : FreeC2 n) : List (Fin n × Bool) → List (FreeC2 n × Fin n)
  | [] => []
  | (i, true) :: W => (p, i) :: m4408conjs p W
  | (i, false) :: W => m4408conjs (p * m4408sig n i) W

theorem m4408refls_eq (p : FreeC2 n) (W : List (Fin n × Bool)) :
    m4408refls p W = (m4408conjs p W).map (fun q => q.1 * m4408sig n q.2 * q.1⁻¹) := by
  induction W generalizing p with
  | nil => rfl
  | cons a W ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · exact ih _
    · simp [m4408refls, m4408conjs, ih]

theorem m4408_wprod_eq (p : FreeC2 n) (W : List (Fin n × Bool)) :
    p * m4408wprod W = (m4408refls p W).prod * p * m4408kept W := by
  induction W generalizing p with
  | nil => simp [m4408wprod, m4408refls, m4408kept]
  | cons a W ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [m4408wprod, m4408refls, m4408kept]
      rw [← mul_assoc, ih]; simp only [mul_assoc]
    · simp only [m4408wprod, m4408refls, m4408kept, List.prod_cons]
      calc p * (m4408sig n i * m4408wprod W) = (p * m4408sig n i * p⁻¹) * (p * m4408wprod W) := by
            group
        _ = _ := by rw [ih]; simp only [mul_assoc]

/-- the deletion certificate: if the kept letters multiply to 1, every deleted letter sits at a
fixed point of its involution in X (walking the kept prefix from x0), and the pairs
(point, letter) are distinct, then the list of reflections is good with product the word. -/
theorem m4408_deletion_cert (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) (x0 : X)
    (W : List (Fin n × Bool)) (hk : m4408kept W = 1)
    (hfix : ∀ q ∈ m4408conjs 1 W,
      pi q.2 (m4408thD pi hpi q.1⁻¹ (x0, 0)).1 = (m4408thD pi hpi q.1⁻¹ (x0, 0)).1)
    (hnd : ((m4408conjs 1 W).map (fun q => ((m4408thD pi hpi q.1⁻¹ (x0, 0)).1, q.2))).Nodup) :
    m4408good (m4408refls 1 W) ∧ (m4408refls 1 W).prod = m4408wprod W := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rw [m4408refls_eq] at hs
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hs
    exact m4408_conj_order _ _ (m4408sig_mul_self n q.2) (m4408sig_ne_one n q.2)
  · apply m4408_cert_list (m4408thD pi hpi) x0
    · intro s hs
      rw [m4408refls_eq] at hs
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      exact ⟨_, m4408theta_fix _ _ _ _ x0 _ (m4408thD_refl pi hpi x0 q.1 q.2 (hfix q hq))⟩
    · intro i j hij
      have hL : (m4408refls 1 W).length = (m4408conjs 1 W).length := by
        rw [m4408refls_eq, List.length_map]
      set C := m4408conjs 1 W with hC
      let i' : Fin C.length := Fin.cast hL i
      let j' : Fin C.length := Fin.cast hL j
      have gi : (m4408refls 1 W).get i = (C.get i').1 * m4408sig n (C.get i').2 * (C.get i').1⁻¹ := by
        simp only [List.get_eq_getElem, i']
        rw [List.getElem_of_eq (m4408refls_eq 1 W), List.getElem_map]
        rfl
      have gj : (m4408refls 1 W).get j = (C.get j').1 * m4408sig n (C.get j').2 * (C.get j').1⁻¹ := by
        simp only [List.get_eq_getElem, j']
        rw [List.getElem_of_eq (m4408refls_eq 1 W), List.getElem_map]
        rfl
      rw [gi, gj, m4408thD_refl pi hpi x0 _ _ (hfix _ (List.get_mem _ _)),
        m4408thD_refl pi hpi x0 _ _ (hfix _ (List.get_mem _ _))]
      intro e
      have e2 := congrArg Prod.snd e
      simp only at e2
      have hij' : i' ≠ j' := by
        intro h; apply hij; ext; have := congrArg Fin.val h; simpa [i', j'] using this
      have key : (((m4408thD pi hpi (C.get i').1⁻¹) (x0, 0)).1, (C.get i').2) =
          (((m4408thD pi hpi (C.get j').1⁻¹) (x0, 0)).1, (C.get j').2) := by
        by_contra hne
        exact m4408_single_ne _ _ hne e2
      have hlm : C.length = (C.map (fun q => ((m4408thD pi hpi q.1⁻¹ (x0, 0)).1, q.2))).length :=
        (List.length_map _).symm
      have := (hnd.get_inj_iff (i := Fin.cast hlm i') (j := Fin.cast hlm j')).mp (by
        simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map]
        simpa [List.get_eq_getElem] using key)
      apply hij'
      ext
      have := congrArg Fin.val this
      simpa using this
  · have := m4408_wprod_eq 1 W
    rw [hk] at this
    simpa using this.symm

end deletion

/-! (f) reduced words -/

section words
variable {n : ℕ}

/-- product of a letter list -/
def m4408lp (L : List (Fin n)) : FreeC2 n := (L.map (m4408sig n)).prod

/-- the normal form word attached to a reduced letter list -/
def m4408wd (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) :
    Monoid.CoprodI.Word (fun _ : Fin n => Multiplicative (ZMod 2)) where
  toList := L.map (fun i => ⟨i, Multiplicative.ofAdd (1 : ZMod 2)⟩)
  ne_one := by
    intro l hl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
  chain_ne := (List.isChain_map _).mpr h

theorem m4408wd_prod (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) :
    (m4408wd L h).prod = m4408lp L := by
  unfold Monoid.CoprodI.Word.prod m4408wd m4408lp
  rw [List.map_map]
  rfl

/-- reduced letter lists with the same product are equal -/
theorem m4408red_inj (L L' : List (Fin n)) (h : L.IsChain (· ≠ ·)) (h' : L'.IsChain (· ≠ ·))
    (e : m4408lp L = m4408lp L') : L = L' := by
  have : m4408wd L h = m4408wd L' h' := by
    apply Monoid.CoprodI.Word.equiv.symm.injective
    change (m4408wd L h).prod = (m4408wd L' h').prod
    rw [m4408wd_prod, m4408wd_prod, e]
  have e2 := congrArg Monoid.CoprodI.Word.toList this
  simp only [m4408wd] at e2
  exact List.map_injective_iff.mpr (fun a b hab => by
    have := congrArg Sigma.fst hab
    simpa using this) e2

theorem m4408red_ne_one (L : List (Fin n)) (h : L.IsChain (· ≠ ·)) (hne : L ≠ []) :
    m4408lp L ≠ 1 := by
  intro e
  exact hne (m4408red_inj L [] h List.isChain_nil (by rw [e]; rfl))

theorem m4408lp_cons (i : Fin n) (L : List (Fin n)) : m4408lp (i :: L) = m4408sig n i * m4408lp L := by
  simp [m4408lp]

theorem m4408lp_append (L L' : List (Fin n)) : m4408lp (L ++ L') = m4408lp L * m4408lp L' := by
  simp [m4408lp]

/-- every element has a reduced word -/
theorem m4408_exists_red (g : FreeC2 n) : ∃ L : List (Fin n), L.IsChain (· ≠ ·) ∧ m4408lp L = g := by
  induction g using m4408_induction with
  | one => exact ⟨[], List.isChain_nil, rfl⟩
  | mul i x ih =>
    obtain ⟨L, hL, rfl⟩ := ih
    cases L with
    | nil => exact ⟨[i], List.isChain_singleton _, by simp [m4408lp]⟩
    | cons j L =>
      by_cases hij : i = j
      · subst hij
        refine ⟨L, hL.tail, ?_⟩
        rw [m4408lp_cons, ← mul_assoc, m4408sig_mul_self, one_mul]
      · exact ⟨i :: j :: L, List.isChain_cons_cons.mpr ⟨hij, hL⟩, rfl⟩

/-- every element is conjugate to a cyclically reduced word -/
theorem m4408_exists_cycred (g : FreeC2 n) : ∃ (u : FreeC2 n) (L : List (Fin n)),
    L.IsChain (· ≠ ·) ∧ (L.length ≤ 1 ∨ L.head? ≠ L.getLast?) ∧ u * g * u⁻¹ = m4408lp L := by
  obtain ⟨L, hL, rfl⟩ := m4408_exists_red g
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ k ih =>
    by_cases hc : L.length ≤ 1 ∨ L.head? ≠ L.getLast?
    · exact ⟨1, L, hL, hc, by simp⟩
    · push Not at hc
      obtain ⟨h2, hhl⟩ := hc
      obtain ⟨a, L1, rfl⟩ : ∃ a L1, L = a :: L1 := by
        cases L with
        | nil => simp at h2
        | cons a L1 => exact ⟨a, L1, rfl⟩
      obtain ⟨M, b, hM⟩ : ∃ M b, L1 = M ++ [b] := by
        rcases List.eq_nil_or_concat L1 with h | ⟨M, b, h⟩
        · subst h; simp at h2
        · exact ⟨M, b, by simpa using h⟩
      subst hM
      have hab : b = a := by
        have h3 : (a :: (M ++ [b])).getLast? = some b := List.getLast?_concat (l := a :: M)
        rw [h3, List.head?_cons] at hhl
        exact (Option.some.inj hhl).symm
      subst hab
      have hMr : M.IsChain (· ≠ ·) := by
        have h1 := hL.tail
        exact (List.isChain_append.mp h1).1
      obtain ⟨u, L', hL', hc', he⟩ := ih M.length (by simp at hlen; omega) M hMr rfl
      refine ⟨u * m4408sig n b, L', hL', hc', ?_⟩
      have hinv : (m4408sig n b)⁻¹ = m4408sig n b := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n b)
      rw [← he, m4408lp_cons, m4408lp_append]
      simp only [m4408lp, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        mul_inv_rev, hinv]
      calc u * m4408sig n b * (m4408sig n b * ((List.map (m4408sig n) M).prod * m4408sig n b)) *
            (m4408sig n b * u⁻¹)
          = u * (m4408sig n b * m4408sig n b) * (List.map (m4408sig n) M).prod *
            (m4408sig n b * m4408sig n b) * u⁻¹ := by group
        _ = _ := by rw [m4408sig_mul_self]; group

end words

/-! (g) transport of good lists along injective homomorphisms (e.g. a subgroup embedding) -/

theorem m4408good_hom {G K : Type*} [Group G] [Group K] (φ : G →* K) (hφ : Function.Injective φ)
    (l : List G) (hl : m4408good l) : m4408good (l.map φ) := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact (orderOf_injective φ hφ t).trans (h1 t ht)
  · rintro i j hij ⟨h, hh, he⟩
    have hcl : Subgroup.closure {x | x ∈ l.map φ} = (Subgroup.closure {x | x ∈ l}).map φ := by
      rw [MonoidHom.map_closure]
      congr 1
      ext x
      simp
    rw [hcl] at hh
    obtain ⟨h0, hh0, rfl⟩ := Subgroup.mem_map.mp hh
    refine h2 (Fin.cast (List.length_map _) i) (Fin.cast (List.length_map _) j) ?_ ⟨h0, hh0, ?_⟩
    · intro e; apply hij; ext; simpa using congrArg Fin.val e
    · apply hφ
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] at he ⊢
      rw [map_mul, map_mul, map_inv]
      exact he

/-! (h) walks: the point reached by p⁻¹ from x0 is the walk of the letters of p -/

section walks
variable {n : ℕ} {X : Type*} [DecidableEq X]

/-- walk of a letter list through the involutions pi (first letter first) -/
def m4408walk (pi : Fin n → X → X) (x : X) : List (Fin n) → X
  | [] => x
  | i :: L => m4408walk pi (pi i x) L

theorem m4408thD_walk (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) (L : List (Fin n)) :
    ∀ (x : X) (v : X × Fin n → ZMod 2),
      (m4408thD pi hpi (m4408lp L)⁻¹ (x, v)).1 = m4408walk pi x L := by
  induction L with
  | nil => intro x v; simp [m4408lp, m4408walk]
  | cons i L ih =>
    intro x v
    have hinv : (m4408sig n i)⁻¹ = m4408sig n i := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n i)
    rw [m4408lp_cons, mul_inv_rev, hinv, map_mul, Equiv.Perm.mul_apply]
    have : m4408thD pi hpi (m4408sig n i) (x, v) = (pi i x, v + m4408coc pi i x) := by
      unfold m4408thD; rw [m4408theta_sig]
    rw [this, ih]
    rfl

/-- kept-prefix letter lists of the deleted positions, with the deleted letter -/
def m4408conjL (P : List (Fin n)) : List (Fin n × Bool) → List (List (Fin n) × Fin n)
  | [] => []
  | (i, true) :: W => (P, i) :: m4408conjL P W
  | (i, false) :: W => m4408conjL (P ++ [i]) W

theorem m4408conjs_eq (P : List (Fin n)) (W : List (Fin n × Bool)) :
    m4408conjs (m4408lp P) W = (m4408conjL P W).map (fun q => (m4408lp q.1, q.2)) := by
  induction W generalizing P with
  | nil => rfl
  | cons a W ih =>
    obtain ⟨i, b⟩ := a
    cases b
    · simp only [m4408conjs, m4408conjL]
      rw [← ih (P ++ [i]), m4408lp_append]
      simp [m4408lp]
    · simp [m4408conjs, m4408conjL, ih]

/-- the deletion certificate stated with walks of letter lists -/
theorem m4408_deletion_cert' (pi : Fin n → X → X) (hpi : ∀ i x, pi i (pi i x) = x) (x0 : X)
    (W : List (Fin n × Bool)) (hk : m4408kept W = 1)
    (hfix : ∀ q ∈ m4408conjL [] W, pi q.2 (m4408walk pi x0 q.1) = m4408walk pi x0 q.1)
    (hnd : ((m4408conjL [] W).map (fun q => (m4408walk pi x0 q.1, q.2))).Nodup) :
    m4408good (m4408refls 1 W) ∧ (m4408refls 1 W).prod = m4408wprod W := by
  have hc : m4408conjs 1 W = (m4408conjL [] W).map (fun q => (m4408lp q.1, q.2)) :=
    m4408conjs_eq [] W
  apply m4408_deletion_cert pi hpi x0 W hk
  · intro q hq
    rw [hc] at hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simp only
    rw [m4408thD_walk]
    exact hfix r hr
  · rw [hc, List.map_map]
    convert hnd using 2
    funext r
    simp only [Function.comp_apply]
    rw [m4408thD_walk]

/-- the billiard on a set R: move along the edge if both ends lie in R, else stay -/
def m4408bil (R : Set (FreeC2 n)) [DecidablePred (· ∈ R)] (i : Fin n) (v : FreeC2 n) : FreeC2 n :=
  if v ∈ R ∧ v * m4408sig n i ∈ R then v * m4408sig n i else v

theorem m4408bil_inv (R : Set (FreeC2 n)) [DecidablePred (· ∈ R)] (i : Fin n) (v : FreeC2 n) :
    m4408bil R i (m4408bil R i v) = v := by
  unfold m4408bil
  by_cases h : v ∈ R ∧ v * m4408sig n i ∈ R
  · rw [if_pos h]
    have h2 : v * m4408sig n i ∈ R ∧ v * m4408sig n i * m4408sig n i ∈ R := by
      rw [mul_assoc, m4408sig_mul_self, mul_one]; exact ⟨h.2, h.1⟩
    rw [if_pos h2, mul_assoc, m4408sig_mul_self, mul_one]
  · rw [if_neg h, if_neg h]

end walks

/-! PHASE 2: the disproof (plan.md, counterexample w = ababcdbadcdc in W_4) -/

section disproof
variable {n : ℕ}

/-! free reduction -/

def m4408rd : List (Fin n) → List (Fin n)
  | [] => []
  | x :: L =>
    match m4408rd L with
    | [] => [x]
    | y :: M => if x = y then M else x :: y :: M

theorem m4408rd_spec (L : List (Fin n)) :
    (m4408rd L).IsChain (· ≠ ·) ∧ m4408lp (m4408rd L) = m4408lp L := by
  induction L with
  | nil => exact ⟨List.isChain_nil, rfl⟩
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [m4408rd]
    split
    · rename_i h
      rw [h] at h1 h2
      exact ⟨List.isChain_singleton _, by rw [m4408lp_cons x L, ← h2, m4408lp_cons]⟩
    · rename_i y M h
      rw [h] at h1 h2
      split_ifs with hxy
      · subst hxy
        refine ⟨h1.tail, ?_⟩
        rw [m4408lp_cons x L, ← h2, m4408lp_cons, ← mul_assoc, m4408sig_mul_self, one_mul]
      · exact ⟨List.isChain_cons_cons.mpr ⟨hxy, h1⟩, by rw [m4408lp_cons x L, ← h2, m4408lp_cons]⟩

theorem m4408lp_rd (L : List (Fin n)) : m4408lp (m4408rd L) = m4408lp L := (m4408rd_spec L).2

theorem m4408rd_ne (L : List (Fin n)) (h : m4408lp L = 1) : m4408rd L = [] := by
  by_contra hne
  exact m4408red_ne_one _ (m4408rd_spec L).1 hne (by rw [m4408lp_rd, h])

theorem m4408lp_reverse (L : List (Fin n)) : m4408lp L.reverse = (m4408lp L)⁻¹ := by
  induction L with
  | nil => simp [m4408lp]
  | cons x L ih =>
    have hinv : (m4408sig n x)⁻¹ = m4408sig n x := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n x)
    rw [List.reverse_cons, m4408lp_append, ih, m4408lp_cons x L, mul_inv_rev, hinv]
    simp [m4408lp]

/-! Lemma A: elements of order two are reflections -/

theorem m4408_refl_list : ∀ (k : ℕ) (L : List (Fin n)), L.length = k → L.IsChain (· ≠ ·) →
    m4408lp L * m4408lp L = 1 → L ≠ [] → ∃ (p : FreeC2 n) (i : Fin n), m4408lp L = p⁻¹ * m4408sig n i * p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro L hlen hL hsq hne
    obtain ⟨i, L1, rfl⟩ : ∃ i L1, L = i :: L1 := by
      cases L with
      | nil => exact absurd rfl hne
      | cons i L1 => exact ⟨i, L1, rfl⟩
    rcases List.eq_nil_or_concat L1 with h0 | ⟨M, j, hM⟩
    · subst h0
      exact ⟨1, i, by simp [m4408lp]⟩
    · rw [List.concat_eq_append] at hM
      subst hM
      by_cases hij : i = j
      · subst hij
        have hMr : M.IsChain (· ≠ ·) := (List.isChain_append.mp hL.tail).1
        have hMne : M ≠ [] := by
          rintro rfl
          have := List.isChain_cons_cons.mp hL
          exact this.1 rfl
        have hinv : (m4408sig n i)⁻¹ = m4408sig n i :=
          inv_eq_of_mul_eq_one_right (m4408sig_mul_self n i)
        have hLe : m4408lp (i :: (M ++ [i])) = m4408sig n i * m4408lp M * m4408sig n i := by
          rw [m4408lp_cons, m4408lp_append]; simp [m4408lp, mul_assoc]
        have hsq' : m4408lp M * m4408lp M = 1 := by
          rw [hLe] at hsq
          have hss := m4408sig_mul_self n i
          calc m4408lp M * m4408lp M
              = m4408sig n i * m4408sig n i * m4408lp M * (m4408sig n i * m4408sig n i) * m4408lp M *
                  (m4408sig n i * m4408sig n i) := by rw [hss]; group
            _ = m4408sig n i * (m4408sig n i * m4408lp M * m4408sig n i *
                  (m4408sig n i * m4408lp M * m4408sig n i)) * m4408sig n i := by group
            _ = 1 := by rw [hsq, mul_one, hss]
        obtain ⟨p, k', hp⟩ := ih M.length (by simp at hlen; omega) M rfl hMr hsq' hMne
        refine ⟨p * m4408sig n i, k', ?_⟩
        rw [hLe, hp, mul_inv_rev, hinv]
        group
      · exfalso
        have hc : (i :: (M ++ [j]) ++ i :: (M ++ [j])).IsChain (· ≠ ·) := by
          rw [List.isChain_append]
          refine ⟨hL, hL, ?_⟩
          intro x hx y hy
          have hx' : x = j := by
            have h3 : (i :: (M ++ [j])).getLast? = some j := List.getLast?_concat (l := i :: M)
            rw [h3] at hx; exact (Option.some.inj hx).symm
          simp at hy
          rw [hx', ← hy]
          exact fun h => hij h.symm
        exact m4408red_ne_one _ hc (by simp) (by rw [m4408lp_append]; exact hsq)

theorem m4408_refl_of_order (s : FreeC2 n) (h : orderOf s = 2) :
    ∃ (p : FreeC2 n) (i : Fin n), s = p⁻¹ * m4408sig n i * p := by
  obtain ⟨L, hL, rfl⟩ := m4408_exists_red s
  have hsq : m4408lp L * m4408lp L = 1 := by
    have := pow_orderOf_eq_one (m4408lp L)
    rw [h, pow_two] at this
    exact this
  have hne : L ≠ [] := by
    rintro rfl
    have : orderOf (m4408lp ([] : List (Fin n))) = 1 := by simp [m4408lp]
    rw [this] at h; exact absurd h (by norm_num)
  exact m4408_refl_list L.length L rfl hL hsq hne

end disproof

/-! Lemma B: the fold along the walls of a subgroup -/

section fold
variable {n : ℕ} (H : Subgroup (FreeC2 n))

open Classical in
/-- bounce if the wall between q and sig i * q lies in H -/
noncomputable def m4408F (i : Fin n) (q : FreeC2 n) : FreeC2 n :=
  if q⁻¹ * m4408sig n i * q ∈ H then q else m4408sig n i * q

theorem m4408F_bounce (i : Fin n) (q : FreeC2 n) (h : q⁻¹ * m4408sig n i * q ∈ H) :
    m4408F H i q = q := by
  unfold m4408F; rw [if_pos h]

theorem m4408F_inside (i : Fin n) (q : FreeC2 n) (h : q⁻¹ * m4408sig n i * q ∉ H) :
    m4408F H i q = m4408sig n i * q := by
  unfold m4408F; rw [if_neg h]

theorem m4408F_invol (i : Fin n) : Function.Involutive (m4408F H i) := by
  intro q
  have hinv : (m4408sig n i)⁻¹ = m4408sig n i := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n i)
  by_cases h : q⁻¹ * m4408sig n i * q ∈ H
  · rw [m4408F_bounce H i q h, m4408F_bounce H i q h]
  · rw [m4408F_inside H i q h]
    have h2 : (m4408sig n i * q)⁻¹ * m4408sig n i * (m4408sig n i * q) ∉ H := by
      have : (m4408sig n i * q)⁻¹ * m4408sig n i * (m4408sig n i * q) = q⁻¹ * m4408sig n i * q := by
        rw [mul_inv_rev, hinv]
        calc q⁻¹ * m4408sig n i * m4408sig n i * (m4408sig n i * q)
            = q⁻¹ * (m4408sig n i * m4408sig n i) * m4408sig n i * q := by group
          _ = q⁻¹ * m4408sig n i * q := by rw [m4408sig_mul_self]; group
      rw [this]; exact h
    rw [m4408F_inside H i _ h2, ← mul_assoc, m4408sig_mul_self, one_mul]

/-- the folded action -/
noncomputable def m4408phi : FreeC2 n →* Equiv.Perm (FreeC2 n) :=
  m4408lift (fun i => (m4408F_invol H i).toPerm) (fun i => by
    ext q; simp [Equiv.Perm.mul_apply, m4408F_invol H i q])

theorem m4408phi_sig (i : Fin n) (q : FreeC2 n) : m4408phi H (m4408sig n i) q = m4408F H i q := by
  simp [m4408phi, m4408lift_sig]

/-- (B1) -/
theorem m4408phi_B1 (g : FreeC2 n) : ∀ q, (g * q)⁻¹ * m4408phi H g q ∈ H := by
  induction g using m4408_induction with
  | one => intro q; simp
  | mul i x ih =>
    intro q
    have hinv : (m4408sig n i)⁻¹ = m4408sig n i := inv_eq_of_mul_eq_one_right (m4408sig_mul_self n i)
    rw [map_mul, Equiv.Perm.mul_apply, m4408phi_sig]
    set r := m4408phi H x q with hr
    have hx := ih q
    by_cases hb : r⁻¹ * m4408sig n i * r ∈ H
    · rw [m4408F_bounce H i r hb]
      have : (m4408sig n i * x * q)⁻¹ * r = ((x * q)⁻¹ * r) * (r⁻¹ * m4408sig n i * r) := by
        rw [mul_assoc, mul_inv_rev, hinv]; group
      rw [this]; exact H.mul_mem hx hb
    · rw [m4408F_inside H i r hb]
      have : (m4408sig n i * x * q)⁻¹ * (m4408sig n i * r) = (x * q)⁻¹ * r := by
        rw [mul_assoc, mul_inv_rev, hinv]
        calc (x * q)⁻¹ * m4408sig n i * (m4408sig n i * r)
            = (x * q)⁻¹ * (m4408sig n i * m4408sig n i) * r := by group
          _ = (x * q)⁻¹ * r := by rw [m4408sig_mul_self]; group
      rw [this]; exact hx

/-- (B2) a reflection lying in H fixes the base point -/
theorem m4408phi_B2 (p : FreeC2 n) (i : Fin n) (ht : p⁻¹ * m4408sig n i * p ∈ H) :
    m4408phi H (p⁻¹ * m4408sig n i * p) 1 = 1 := by
  set q := m4408phi H p 1 with hq
  have h1 : p⁻¹ * q ∈ H := by have := m4408phi_B1 H p 1; rwa [mul_one] at this
  have hw : q⁻¹ * m4408sig n i * q ∈ H := by
    have : q⁻¹ * m4408sig n i * q = (p⁻¹ * q)⁻¹ * (p⁻¹ * m4408sig n i * p) * (p⁻¹ * q) := by group
    rw [this]
    exact H.mul_mem (H.mul_mem (H.inv_mem h1) ht) h1
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hq, m4408phi_sig,
    m4408F_bounce H i q hw, hq]
  show (m4408phi H p⁻¹ * m4408phi H p) 1 = 1
  rw [← map_mul, inv_mul_cancel, (m4408phi H).map_one]
  rfl

/-- the stabilizer of the base point -/
def m4408stab : Subgroup (FreeC2 n) where
  carrier := {g | m4408phi H g 1 = 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, Equiv.Perm.mul_apply, hb, ha]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha]

/-- (B3) for a list of order-two elements: the product fixes the base point under the fold of
the subgroup the list generates -/
theorem m4408_fold_fix (l : List (FreeC2 n)) (hl : ∀ s ∈ l, orderOf s = 2) :
    m4408phi (Subgroup.closure {x | x ∈ l}) l.prod 1 = 1 := by
  have hle : Subgroup.closure {x | x ∈ l} ≤ m4408stab (Subgroup.closure {x | x ∈ l}) := by
    rw [Subgroup.closure_le]
    intro s hs
    obtain ⟨p, i, hp⟩ := m4408_refl_of_order s (hl s hs)
    have hmem : s ∈ Subgroup.closure {x | x ∈ l} := Subgroup.subset_closure hs
    show m4408phi _ s 1 = 1
    rw [hp] at hmem ⊢
    exact m4408phi_B2 _ p i hmem
  exact hle (Subgroup.list_prod_mem _ (fun x hx => Subgroup.subset_closure hx))

end fold

/-! Lemma C: the folded path of w (finite search) -/

section dfs
variable {n : ℕ}

/-- search over bounce/inside choices, processing the reversed word; true = every consistent
branch ends with a non-trivial point or with all generators among the bounce walls -/
def m4408dfs : List (Fin n) → List (Fin n) → List (List (Fin n)) → List (List (Fin n)) → Bool
  | [], K, bw, _ => (m4408rd K != []) || (List.finRange n).all (fun i => decide ([i] ∈ bw))
  | x :: Y, K, bw, iw =>
    (decide (m4408rd (K.reverse ++ [x] ++ K) ∈ iw) ||
        m4408dfs Y K (m4408rd (K.reverse ++ [x] ++ K) :: bw) iw) &&
      (decide (m4408rd (K.reverse ++ [x] ++ K) ∈ bw) ||
        m4408dfs Y (x :: K) bw (m4408rd (K.reverse ++ [x] ++ K) :: iw))

theorem m4408wall (K : List (Fin n)) (x : Fin n) :
    m4408lp (m4408rd (K.reverse ++ [x] ++ K)) = (m4408lp K)⁻¹ * m4408sig n x * m4408lp K := by
  rw [m4408lp_rd, m4408lp_append, m4408lp_append, m4408lp_reverse]
  simp [m4408lp]

theorem m4408dfs_sound (H : Subgroup (FreeC2 n)) : ∀ (Y K : List (Fin n)) (bw iw : List (List (Fin n))),
    m4408dfs Y K bw iw = true → (∀ u ∈ bw, m4408lp u ∈ H) → (∀ u ∈ iw, m4408lp u ∉ H) →
    m4408phi H (m4408lp Y.reverse) (m4408lp K) = 1 → ∀ i, m4408sig n i ∈ H := by
  intro Y
  induction Y with
  | nil =>
    intro K bw iw hd hb _ hphi i
    simp only [List.reverse_nil] at hphi
    have hK : m4408lp K = 1 := by
      have : m4408phi H (m4408lp ([] : List (Fin n))) = 1 := by
        show m4408phi H 1 = 1; exact map_one _
      rw [this] at hphi; exact hphi
    have hr := m4408rd_ne K hK
    simp only [m4408dfs, hr, bne_self_eq_false, Bool.false_or, List.all_eq_true,
      decide_eq_true_eq] at hd
    have := hb _ (hd i (List.mem_finRange i))
    simpa [m4408lp] using this
  | cons x Y ih =>
    intro K bw iw hd hb hi hphi
    simp only [m4408dfs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
    obtain ⟨hd1, hd2⟩ := hd
    have hrev : m4408lp (x :: Y).reverse = m4408lp Y.reverse * m4408sig n x := by
      rw [List.reverse_cons, m4408lp_append]; simp [m4408lp]
    rw [hrev, map_mul, Equiv.Perm.mul_apply, m4408phi_sig] at hphi
    by_cases hw : (m4408lp K)⁻¹ * m4408sig n x * m4408lp K ∈ H
    · rw [m4408F_bounce H x _ hw] at hphi
      rcases hd1 with h | h
      · exact absurd (by rw [m4408wall]; exact hw) (hi _ h)
      · apply ih K _ iw h _ hi hphi
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [m4408wall]; exact hw
        · exact hb u hu
    · rw [m4408F_inside H x _ hw] at hphi
      rcases hd2 with h | h
      · exact absurd (by have := hb _ h; rwa [m4408wall] at this) hw
      · apply ih (x :: K) bw _ h hb _ (by rw [m4408lp_cons]; exact hphi)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [m4408wall]; exact hw
        · exact hi u hu

end dfs

/-! the counterexample word -/

def m4408wL : List (Fin 4) := [0, 1, 0, 1, 2, 3, 1, 0, 3, 2, 3, 2]

theorem m4408dfs_w : m4408dfs m4408wL.reverse [] [] [] = true := by decide +kernel

/-- Lemma C: if the fold of H fixes 1 along w then H contains all generators -/
theorem m4408_lemmaC (H : Subgroup (FreeC2 4)) (h : m4408phi H (m4408lp m4408wL) 1 = 1) :
    ∀ i, m4408sig 4 i ∈ H := by
  apply m4408dfs_sound H m4408wL.reverse [] [] [] m4408dfs_w (by simp) (by simp)
  rw [List.reverse_reverse]
  exact h

/-! Lemma D: the full case, via S4 -/

def m4408ks : Fin 4 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 0 3]

theorem m4408ks_sq : ∀ i, m4408ks i * m4408ks i = 1 := by
  intro i; fin_cases i <;> exact Equiv.swap_mul_self _ _

/-- the homomorphism to S4 -/
noncomputable def m4408rho : FreeC2 4 →* Equiv.Perm (Fin 4) := m4408lift m4408ks m4408ks_sq

theorem m4408lift_lp {n : ℕ} {K : Type*} [Group K] (k : Fin n → K) (hk : ∀ i, k i * k i = 1)
    (L : List (Fin n)) : m4408lift k hk (m4408lp L) = (L.map k).prod := by
  induction L with
  | nil => simp [m4408lp]
  | cons x L ih => rw [m4408lp_cons, map_mul, m4408lift_sig, ih]; simp

theorem m4408rho_w : m4408rho (m4408lp m4408wL) = 1 := by
  unfold m4408rho
  rw [m4408lift_lp]
  decide

theorem m4408ks_swap : ∀ i, ∃ u v : Fin 4, u ≠ v ∧ m4408ks i = Equiv.swap u v := by
  intro i; fin_cases i
  · exact ⟨2, 3, by decide, rfl⟩
  · exact ⟨1, 2, by decide, rfl⟩
  · exact ⟨2, 3, by decide, rfl⟩
  · exact ⟨0, 3, by decide, rfl⟩

theorem m4408rho_refl (p : FreeC2 4) (i : Fin 4) :
    ∃ u v : Fin 4, u ≠ v ∧ m4408rho (p⁻¹ * m4408sig 4 i * p) = Equiv.swap u v := by
  obtain ⟨u, v, huv, hk⟩ := m4408ks_swap i
  refine ⟨(m4408rho p)⁻¹ u, (m4408rho p)⁻¹ v, fun h => huv ((m4408rho p)⁻¹.injective h), ?_⟩
  rw [Equiv.swap_apply_apply, inv_inv, map_mul, map_mul, map_inv]
  unfold m4408rho
  rw [m4408lift_sig, hk]

/-- invariant sets as subgroups -/
def m4408inv (S : Fin 4 → Bool) : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {π | ∀ x, S (π x) = S x}
  mul_mem' := by
    intro a b ha hb x
    simp only [Set.mem_ofPred_eq] at ha hb
    rw [Equiv.Perm.mul_apply, ha, hb]
  one_mem' := by intro x; rfl
  inv_mem' := by
    intro a ha x
    simp only [Set.mem_ofPred_eq] at ha
    rw [← ha (a⁻¹ x), ← Equiv.Perm.mul_apply, mul_inv_cancel]
    rfl

def m4408tr : Fin 6 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3]

theorem m4408trn : ∀ u v : Fin 4, u ≠ v → ∃ t, Equiv.swap u v = m4408tr t := by decide

/-- nontrivial Bool vector -/
def m4408nt (b0 b1 b2 b3 : Bool) : Bool := (b0 || b1 || b2 || b3) && !(b0 && b1 && b2 && b3)

theorem m4408fin1 : ∀ t1 : Fin 6, m4408tr t1 = 1 → False := by decide

theorem m4408fin2 : ∀ t1 t2 : Fin 6, m4408tr t1 * m4408tr t2 = 1 →
    ∃ b0 b1 b2 b3 : Bool, m4408nt b0 b1 b2 b3 = true ∧
      ∀ x, ![b0, b1, b2, b3] (m4408tr t1 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (m4408tr t2 x) = ![b0, b1, b2, b3] x := by
  decide +kernel

theorem m4408fin3 : ∀ t1 t2 t3 : Fin 6, m4408tr t1 * (m4408tr t2 * m4408tr t3) = 1 → False := by
  decide +kernel

theorem m4408fin4 : ∀ t1 t2 t3 t4 : Fin 6, m4408tr t1 * (m4408tr t2 * (m4408tr t3 * m4408tr t4)) = 1 →
    ∃ b0 b1 b2 b3 : Bool, m4408nt b0 b1 b2 b3 = true ∧
      ∀ x, ![b0, b1, b2, b3] (m4408tr t1 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (m4408tr t2 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (m4408tr t3 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (m4408tr t4 x) = ![b0, b1, b2, b3] x := by
  decide +kernel

theorem m4408fin_final : ∀ b0 b1 b2 b3 : Bool, m4408nt b0 b1 b2 b3 = true →
    ¬ ∀ x, ![b0, b1, b2, b3] (Equiv.swap 2 3 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (Equiv.swap 1 2 x) = ![b0, b1, b2, b3] x ∧
        ![b0, b1, b2, b3] (Equiv.swap 0 3 x) = ![b0, b1, b2, b3] x := by
  decide

theorem m4408_all_mem {n : ℕ} {K : Subgroup (FreeC2 n)} (h : ∀ i, m4408sig n i ∈ K) (g : FreeC2 n) :
    g ∈ K := by
  induction g using m4408_induction with
  | one => exact K.one_mem
  | mul i x ih => exact K.mul_mem (h i) ih

theorem m4408_rho_tr (s : FreeC2 4) (hs : orderOf s = 2) : ∃ t, m4408rho s = m4408tr t := by
  obtain ⟨p, i, rfl⟩ := m4408_refl_of_order s hs
  obtain ⟨u, v, huv, h⟩ := m4408rho_refl p i
  obtain ⟨t, ht⟩ := m4408trn u v huv
  exact ⟨t, h.trans ht⟩

theorem m4408rho_sig (i : Fin 4) : m4408rho (m4408sig 4 i) = m4408ks i := by
  unfold m4408rho; rw [m4408lift_sig]

theorem m4408_lemmaD (l : List (FreeC2 4)) (hl : ∀ s ∈ l, orderOf s = 2)
    (hprod : m4408rho l.prod = 1) (htop : ∀ i, m4408sig 4 i ∈ Subgroup.closure {x | x ∈ l})
    (hconj : ∀ i j : Fin l.length, i ≠ j →
      ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j) : False := by
  have hall := m4408_all_mem htop
  choose P I hPI using (fun m : Fin l.length => m4408_refl_of_order (l.get m) (hl _ (List.get_mem l m)))
  have hinj : Function.Injective I := by
    intro m m' h
    by_contra hne
    apply hconj m m' hne
    refine ⟨(P m')⁻¹ * P m, hall _, ?_⟩
    rw [hPI m, hPI m', h]
    group
  have hlen : l.length ≤ 4 := by
    have := Fintype.card_le_of_injective I hinj
    simpa using this
  have htr : ∀ s ∈ l, ∃ t, m4408rho s = m4408tr t := fun s hs => m4408_rho_tr s (hl s hs)
  have key : ∃ b0 b1 b2 b3 : Bool, m4408nt b0 b1 b2 b3 = true ∧
      ∀ s ∈ l, ∀ x, ![b0, b1, b2, b3] (m4408rho s x) = ![b0, b1, b2, b3] x := by
    clear hconj hPI hinj htop hall hl
    rcases l with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, l'⟩⟩⟩⟩⟩
    · exact ⟨true, false, false, false, rfl, by simp⟩
    · obtain ⟨t1, h1⟩ := htr s1 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, h1] at hprod
      exact (m4408fin1 t1 hprod).elim
    · obtain ⟨t1, h1⟩ := htr s1 (by simp)
      obtain ⟨t2, h2⟩ := htr s2 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, map_mul, h1, h2] at hprod
      obtain ⟨b0, b1, b2, b3, hn, hinv⟩ := m4408fin2 t1 t2 hprod
      refine ⟨b0, b1, b2, b3, hn, ?_⟩
      intro s hs x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rw [h1]; exact (hinv x).1
      · rw [h2]; exact (hinv x).2
    · obtain ⟨t1, h1⟩ := htr s1 (by simp)
      obtain ⟨t2, h2⟩ := htr s2 (by simp)
      obtain ⟨t3, h3⟩ := htr s3 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, map_mul, h1, h2, h3] at hprod
      exact (m4408fin3 t1 t2 t3 hprod).elim
    · obtain ⟨t1, h1⟩ := htr s1 (by simp)
      obtain ⟨t2, h2⟩ := htr s2 (by simp)
      obtain ⟨t3, h3⟩ := htr s3 (by simp)
      obtain ⟨t4, h4⟩ := htr s4 (by simp)
      simp only [List.prod_cons, List.prod_nil, mul_one, map_mul, h1, h2, h3, h4] at hprod
      obtain ⟨b0, b1, b2, b3, hn, hinv⟩ := m4408fin4 t1 t2 t3 t4 hprod
      refine ⟨b0, b1, b2, b3, hn, ?_⟩
      intro s hs x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · rw [h1]; exact (hinv x).1
      · rw [h2]; exact (hinv x).2.1
      · rw [h3]; exact (hinv x).2.2.1
      · rw [h4]; exact (hinv x).2.2.2
    · simp at hlen; omega
  obtain ⟨b0, b1, b2, b3, hn, hS⟩ := key
  have hle : Subgroup.closure {x | x ∈ l} ≤ (m4408inv ![b0, b1, b2, b3]).comap m4408rho := by
    rw [Subgroup.closure_le]
    intro s hs
    exact hS s hs
  have e0 : ∀ x, ![b0, b1, b2, b3] (m4408rho (m4408sig 4 0) x) = ![b0, b1, b2, b3] x := hle (htop 0)
  have e1 : ∀ x, ![b0, b1, b2, b3] (m4408rho (m4408sig 4 1) x) = ![b0, b1, b2, b3] x := hle (htop 1)
  have e3 : ∀ x, ![b0, b1, b2, b3] (m4408rho (m4408sig 4 3) x) = ![b0, b1, b2, b3] x := hle (htop 3)
  rw [m4408rho_sig] at e0 e1 e3
  exact m4408fin_final b0 b1 b2 b3 hn (fun x => ⟨e0 x, e1 x, e3 x⟩)

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440876.main) := by
  intro h
  obtain ⟨l, hl, hprod, hconj⟩ := h 4 (OMA.Helpers.m4408lp OMA.Helpers.m4408wL)
  have hfix := OMA.Helpers.m4408_fold_fix l hl
  rw [hprod] at hfix
  exact OMA.Helpers.m4408_lemmaD l hl (by rw [hprod]; exact OMA.Helpers.m4408rho_w)
    (OMA.Helpers.m4408_lemmaC _ hfix) hconj
