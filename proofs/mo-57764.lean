import OMAStatements.S_mo_57764
import Mathlib
-- Credit: @pankajarm

namespace OMA.X191A

open OMA.S_mo_57764

abbrev rdRing {A : Type} (R : RingData A) : Ring A :=
  @Ring.ofMinimalAxioms A ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩ R.add_assoc R.zero_add
    (fun a => by
      show R.add (R.neg a) a = R.zero
      rw [R.add_comm]; exact R.add_neg a)
    R.mul_assoc R.one_mul R.mul_one R.left_distrib R.right_distrib

abbrev tsGroup {A : Type} {R : RingData A} {T : Type} (TS : TensorSqData R T) : AddCommGroup T :=
  { @AddGroup.ofLeftAxioms T ⟨TS.add⟩ ⟨TS.neg⟩ ⟨TS.zero⟩ TS.add_assoc TS.zero_add
      (fun a => by
        show TS.add (TS.neg a) a = TS.zero
        rw [TS.add_comm]; exact TS.add_neg a) with
    add_comm := TS.add_comm }

/-! generic ring identities -/

theorem g_mul_zero {A : Type} [Ring A] (a : A) : a * 0 = 0 := mul_zero a
theorem g_zero_mul {A : Type} [Ring A] (a : A) : 0 * a = 0 := zero_mul a
theorem g_mul_neg {A : Type} [Ring A] (a b : A) : a * -b = -(a * b) := mul_neg a b
theorem g_neg_mul {A : Type} [Ring A] (a b : A) : -a * b = -(a * b) := neg_mul a b
theorem g_sub_self {A : Type} [Ring A] (a : A) : a + -a = 0 := add_neg_cancel a

theorem g_prod {A : Type} [Ring A] (a b : A) :
    a * b + -1 = (a + -1) * (b + -1) + ((a + -1) + (b + -1)) := by noncomm_ring

theorem g_add_split {A : Type} [Ring A] (a b : A) :
    a * b + -1 + -((a + -1) + (b + -1)) = (a + -1) * (b + -1) := by noncomm_ring

theorem g_inv {A : Type} [Ring A] (a ai : A) (h : a * ai = 1) :
    ai + -1 = -((a + -1) * ai) := by
  rw [add_mul, h]; noncomm_ring

theorem g_comm {A : Type} [Ring A] (a b ai bi : A) (ha : a * ai = 1) (hb : b * bi = 1) :
    a * b * ai * bi + -1 =
      ((a + -1) * (b + -1) + -((b + -1) * (a + -1))) * (ai * bi) := by
  have e : (a + -1) * (b + -1) + -((b + -1) * (a + -1)) = a * b - b * a := by noncomm_ring
  rw [e, sub_mul]
  have : b * a * (ai * bi) = 1 := by
    rw [mul_assoc, ← mul_assoc a, ha, one_mul, hb]
  rw [this, mul_assoc (a * b) ai bi, sub_eq_add_neg]

theorem g_comm2 {A : Type} [Ring A] (c k : A) : c * k + -c = c * (k + -1) := by noncomm_ring

theorem g_invol {A : Type} [Ring A] (x half : A) (hh : half * (1 + 1) = 1) (hx : x * x = 1) :
    x + -1 = -(half * ((x + -1) * (x + -1))) := by
  have e : (x + -1) * (x + -1) = (1 + 1) * -(x + -1) := by
    have : (x + -1) * (x + -1) = x * x + -(1 + 1) * x + 1 := by noncomm_ring
    rw [this, hx]; noncomm_ring
  rw [e, ← mul_assoc, hh, one_mul, neg_neg]

theorem g_tensor {A T : Type} [Ring A] [AddCommGroup T] (tm : A → A → T)
    (hl : ∀ a₁ a₂ b, tm (a₁ + a₂) b = tm a₁ b + tm a₂ b)
    (hr : ∀ a b₁ b₂, tm a (b₁ + b₂) = tm a b₁ + tm a b₂) (g : A) :
    tm g g + -tm 1 1 = (tm (g + -1) 1 + tm 1 (g + -1)) + tm (g + -1) (g + -1) := by
  have hg : g = (g + -1) + 1 := (neg_add_cancel_right g 1).symm
  generalize g + -1 = b at hg ⊢
  subst hg
  rw [hl, hr, hr]
  abel

/-! ideal powers -/

section
variable {A : Type} {R : RingData A} {I : A → Prop}

theorem ip_mul_left (hI : TwoSidedIdeal R I) (a : A) {n : Nat} {x : A}
    (h : IdealPow R I n x) : IdealPow R I n (R.mul a x) := by
  induction h with
  | zero_deg b => exact IdealPow.zero_deg _
  | zero_mem k =>
    rw [show R.mul a R.zero = R.zero from @g_mul_zero A (rdRing R) a]
    exact IdealPow.zero_mem k
  | prod hx hy _ =>
    rw [← R.mul_assoc]; exact IdealPow.prod (hI.mul_left a hx) hy
  | add _ _ ihu ihv => rw [R.left_distrib]; exact IdealPow.add ihu ihv
  | @neg k u _ ih =>
    rw [show R.mul a (R.neg u) = R.neg (R.mul a u) from @g_mul_neg A (rdRing R) a u]
    exact IdealPow.neg ih

theorem ip_mul_right (b : A) {n : Nat} {x : A}
    (h : IdealPow R I n x) : IdealPow R I n (R.mul x b) := by
  induction h with
  | zero_deg c => exact IdealPow.zero_deg _
  | zero_mem k =>
    rw [show R.mul R.zero b = R.zero from @g_zero_mul A (rdRing R) b]
    exact IdealPow.zero_mem k
  | prod hx _ ih =>
    rw [R.mul_assoc]; exact IdealPow.prod hx ih
  | add _ _ ihu ihv => rw [R.right_distrib]; exact IdealPow.add ihu ihv
  | @neg k u _ ih =>
    rw [show R.mul (R.neg u) b = R.neg (R.mul u b) from @g_neg_mul A (rdRing R) u b]
    exact IdealPow.neg ih

theorem ip_anti {k : Nat} {x : A} (h : IdealPow R I k x) :
    ∀ n, n ≤ k → IdealPow R I n x := by
  induction h with
  | zero_deg a =>
    intro n hn
    rw [show n = 0 by omega]; exact IdealPow.zero_deg _
  | zero_mem k =>
    intro n hn
    rcases n with _ | n
    · exact IdealPow.zero_deg _
    · exact IdealPow.zero_mem n
  | prod hx _ ih =>
    intro n hn
    rcases n with _ | n
    · exact IdealPow.zero_deg _
    · exact IdealPow.prod hx (ih n (by omega))
  | add _ _ ihu ihv =>
    intro n hn
    rcases n with _ | n
    · exact IdealPow.zero_deg _
    · exact IdealPow.add (ihu _ hn) (ihv _ hn)
  | neg _ ih =>
    intro n hn
    rcases n with _ | n
    · exact IdealPow.zero_deg _
    · exact IdealPow.neg (ih _ hn)

theorem ip_mul (hI : TwoSidedIdeal R I) {m n : Nat} {x y : A}
    (hx : IdealPow R I m x) (hy : IdealPow R I n y) : IdealPow R I (m + n) (R.mul x y) := by
  induction hx with
  | zero_deg a => rw [Nat.zero_add]; exact ip_mul_left hI a hy
  | zero_mem k =>
    rw [show k + 1 + n = (k + n) + 1 by omega,
      show R.mul R.zero y = R.zero from @g_zero_mul A (rdRing R) y]
    exact IdealPow.zero_mem _
  | @prod k x' y' hx' _ ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega, R.mul_assoc]
    exact IdealPow.prod hx' ih
  | @add k u v _ _ ihu ihv =>
    rw [R.right_distrib]
    rw [show k + 1 + n = (k + n) + 1 by omega] at ihu ihv ⊢
    exact IdealPow.add ihu ihv
  | @neg k u _ ih =>
    rw [show R.mul (R.neg u) y = R.neg (R.mul u y) from @g_neg_mul A (rdRing R) u y]
    rw [show k + 1 + n = (k + n) + 1 by omega] at ih ⊢
    exact IdealPow.neg ih

theorem ip_one {x : A} (hx : I x) : IdealPow R I 1 x := by
  have := IdealPow.prod (n := 0) hx (IdealPow.zero_deg (R := R) (I := I) R.one)
  rwa [R.mul_one] at this

theorem ip_ideal (hI : TwoSidedIdeal R I) (n : Nat) : TwoSidedIdeal R (IdealPow R I n) := by
  rcases n with _ | n
  · exact ⟨IdealPow.zero_deg _, fun _ _ => IdealPow.zero_deg _, fun _ => IdealPow.zero_deg _,
      fun _ _ _ => IdealPow.zero_deg _, fun _ _ => IdealPow.zero_deg _⟩
  · exact ⟨IdealPow.zero_mem n, IdealPow.add, IdealPow.neg,
      fun a _ h => ip_mul_left hI a h, fun b h => ip_mul_right b h⟩

theorem ip_sub (hI : TwoSidedIdeal R I) {n : Nat} {x y : A}
    (hx : IdealPow R I n x) (hy : IdealPow R I n y) : IdealPow R I n (rsub R x y) :=
  (ip_ideal hI n).add_mem hx ((ip_ideal hI n).neg_mem hy)

end

section grp
variable {G A : Type} {gG : Grp G} {R : RingData A} {I : A → Prop}

theorem iota_inv (ι : AugGroupMap gG R I) (g : G) :
    R.mul (ι.toFun g) (ι.toFun (gG.inv g)) = R.one := by
  rw [← ι.map_mul, gG.mul_inv, ι.map_one]

theorem comm_id (ι : AugGroupMap gG R I) (g h : G) :
    rsub R (ι.toFun (grpComm gG g h)) R.one =
      R.mul (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))
        (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) := by
  unfold grpComm
  rw [ι.map_mul, ι.map_mul, ι.map_mul, ι.map_mul]
  exact @g_comm A (rdRing R) _ _ _ _ (iota_inv ι g) (iota_inv ι h)

theorem prod_id (ι : AugGroupMap gG R I) (u v : G) :
    rsub R (ι.toFun (gG.mul u v)) R.one =
      R.add (R.mul (rsub R (ι.toFun u) R.one) (rsub R (ι.toFun v) R.one))
        (R.add (rsub R (ι.toFun u) R.one) (rsub R (ι.toFun v) R.one)) := by
  rw [ι.map_mul]; exact @g_prod A (rdRing R) _ _

theorem dim_mul (hI : TwoSidedIdeal R I) (ι : AugGroupMap gG R I) {n : Nat} {u v : G}
    (hu : DimSubgroup ι (n + 1) u) (hv : DimSubgroup ι (n + 1) v) :
    DimSubgroup ι (n + 1) (gG.mul u v) := by
  unfold DimSubgroup at *
  rw [prod_id]
  refine IdealPow.add ?_ (IdealPow.add hu hv)
  exact ip_anti (ip_mul hI hu hv) _ (by omega)

theorem dim_one (ι : AugGroupMap gG R I) (n : Nat) : DimSubgroup ι (n + 1) gG.one := by
  unfold DimSubgroup
  rw [ι.map_one, show rsub R R.one R.one = R.zero from R.add_neg _]
  exact IdealPow.zero_mem n

theorem lc_pos {n : Nat} {g : G} (h : LowerCentral gG n g) : 1 ≤ n := by
  cases h <;> omega

end grp

theorem heis_ab {n : Nat} {g : Heis} (h : LowerCentral heisGrp n g) :
    2 ≤ n → g.a = 0 ∧ g.b = 0 := by
  induction h with
  | deg_one g => intro h; omega
  | one_mem n => intro _; exact ⟨rfl, rfl⟩
  | comm _ _ =>
    intro _
    simp only [grpComm, heisGrp]
    constructor <;> ring
  | mul _ _ ihu ihv =>
    intro hn
    obtain ⟨h1, h2⟩ := ihu hn
    obtain ⟨h3, h4⟩ := ihv hn
    simp only [heisGrp]
    constructor <;> omega
  | inv _ ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih hn
    simp only [heisGrp]
    constructor <;> omega

theorem heis_three {n : Nat} {g : Heis} (h : LowerCentral heisGrp n g) :
    3 ≤ n → g = heisGrp.one := by
  induction h with
  | deg_one g => intro h; omega
  | one_mem n => intro _; rfl
  | @comm n g h hh _ =>
    intro hn
    obtain ⟨h1, h2⟩ := heis_ab hh (by omega)
    obtain ⟨a, b, c⟩ := g
    obtain ⟨a', b', c'⟩ := h
    simp only at h1 h2
    subst h1 h2
    simp only [grpComm, heisGrp, Heis.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  | mul _ _ ihu ihv =>
    intro hn
    rw [ihu hn, ihv hn]; exact heisGrp.one_mul _
  | inv _ ih =>
    intro hn
    rw [ih hn]; rfl

theorem heis_comm : grpComm heisGrp heisX heisY = heisZ := by
  simp only [grpComm, heisGrp, heisX, heisY, heisZ, Heis.mk.injEq]
  decide

theorem sol : type_of% @OMA.S_mo_57764.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A R I hI
    refine ⟨ip_ideal hI, fun n x h => ip_anti h n (by omega), fun m n x y hx hy => ip_mul hI hx hy,
      ?_, ?_⟩
    · intro T TS g
      exact @g_tensor A T (rdRing R) (tsGroup TS) TS.tmul TS.tmul_add_left TS.tmul_add_right g
    · intro G gG ι g h
      rw [show rsub R (rsub R (ι.toFun (gG.mul g h)) R.one)
          (R.add (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)) =
          R.mul (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one) by
        rw [ι.map_mul]; exact @g_add_split A (rdRing R) _ _]
      exact IdealPow.prod (ι.aug_mem g) (ip_one (ι.aug_mem h))
  · intro G A gG R I hI ι
    have key : ∀ m n (g h : G), DimSubgroup ι m g → DimSubgroup ι n h →
        IdealPow R I (m + n) (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)) := by
      intro m n g h hg hh
      refine ip_sub hI (ip_mul hI hg hh) ?_
      rw [Nat.add_comm]; exact ip_mul hI hh hg
    refine ⟨comm_id ι, ?_, ?_⟩
    · intro n g _ hl
      induction hl with
      | deg_one g => exact ip_one (ι.aug_mem g)
      | one_mem n => exact dim_one ι n
      | @comm n g h hh ih =>
        unfold DimSubgroup
        rw [comm_id]
        refine ip_mul_right _ ?_
        rw [Nat.add_comm]
        exact key 1 n g h (ip_one (ι.aug_mem g)) (ih (lc_pos hh))
      | mul _ _ ihu ihv => exact dim_mul hI ι (ihu (by omega)) (ihv (by omega))
      | @inv n u _ ih =>
        have hu := ih (by omega)
        unfold DimSubgroup at *
        rw [show rsub R (ι.toFun (gG.inv u)) R.one =
            R.neg (R.mul (rsub R (ι.toFun u) R.one) (ι.toFun (gG.inv u))) from
          @g_inv A (rdRing R) _ _ (iota_inv ι u)]
        exact IdealPow.neg (ip_mul_right _ hu)
    · intro m n g h hg hh
      rw [comm_id]
      rw [show ∀ c k : A, rsub R (R.mul c k) c = R.mul c (rsub R k R.one) from
        fun c k => @g_comm2 A (rdRing R) c k]
      exact ip_mul hI (key m n g h hg hh) (ip_one (ι.aug_mem _))
  · intro G A gG R I hI ι half hh
    have invol : ∀ x : G, gG.mul x x = gG.one → ∀ m : Nat, DimSubgroup ι (m + 1) x := by
      intro x hx m
      have hxx : R.mul (ι.toFun x) (ι.toFun x) = R.one := by rw [← ι.map_mul, hx, ι.map_one]
      have e : rsub R (ι.toFun x) R.one = R.neg (R.mul half
          (R.mul (rsub R (ι.toFun x) R.one) (rsub R (ι.toFun x) R.one))) :=
        @g_invol A (rdRing R) (ι.toFun x) half hh hxx
      induction m with
      | zero => exact ip_one (ι.aug_mem x)
      | succ k ih =>
        unfold DimSubgroup at *
        show IdealPow R I (k + 1 + 1) (rsub R (ι.toFun x) R.one)
        rw [e]
        refine IdealPow.neg (ip_mul_left hI half ?_)
        have := ip_mul hI (ip_one (I := I) (R := R) (ι.aug_mem x)) ih
        rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at this
    refine ⟨fun x hx m hm => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      exact invol x hx k
    · intro g hg
      induction hg with
      | one => exact dim_one ι 1
      | invol hx => exact invol _ hx 1
      | mul _ _ ihu ihv => exact dim_mul hI ι ihu ihv
  · refine ⟨heis_comm, ?_, ?_, fun g hg => heis_three hg (le_refl _)⟩
    · intro h
      simp [heisZ, heisGrp] at h
    · rw [← heis_comm]
      exact LowerCentral.comm (LowerCentral.deg_one heisY)

end OMA.X191A

theorem OMA.solution : type_of% @OMA.S_mo_57764.main := OMA.X191A.sol
