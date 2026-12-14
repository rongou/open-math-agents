import OMAStatements.S_mse_3925067
import Mathlib
noncomputable section
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
abbrev Z5 := ℤ_[5]
abbrev Q5 := ℚ_[5]
open Cardinal
namespace Assembly
lemma Qce {V : Type} [AddCommGroup V] [Module ℚ V]
   (h : #V = 𝔠) : Nonempty (V ≃+ ℝ) := by
 have hQ : Cardinal.lift.{0} #ℚ < Cardinal.lift.{0} #V := by
   simp only [Cardinal.lift_id, Cardinal.mkRat, h]
   exact Cardinal.aleph0_lt_continuum
 have hrank : Module.rank ℚ V = #V := Module.Free.rank_eq_mk_of_infinite_lt ℚ V hQ
 have hR : Module.rank ℚ V = Module.rank ℚ ℝ := by
   rw [hrank, h, Real.rank_rat_real]
 obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq hR
 exact ⟨e.toAddEquiv⟩
lemma Qew {U : Type} [AddCommGroup U] [IsAddTorsionFree U]
   (hdiv : ∀ (n : ℕ) (x : U), n ≠ 0 -> ∃ y : U, n • y = x) (hcard : #U = 𝔠) :
   Nonempty (U ≃+ ℝ) := by
 let φ : U →+ DivisibleHull U := DivisibleHull.coeAddMonoidHom U
 have hinj : Function.Injective φ := fun a b h => DivisibleHull.coe_injective h
 have hsurj : Function.Surjective φ := by
   intro z
   induction z using DivisibleHull.ind with
   | mk m s =>
     obtain ⟨y, hy⟩ := hdiv s.val m (by simp)
     refine ⟨y, ?_⟩
     show DivisibleHull.mk y 1 = DivisibleHull.mk m s
     rw [DivisibleHull.mk_eq_mk_iff_smul_eq_smul]
     simp [hy]
 let e : U ≃+ DivisibleHull U := AddEquiv.ofBijective φ ⟨hinj, hsurj⟩
 have hcard' : #(DivisibleHull U) = 𝔠 := by
   rw [<- hcard]; exact (Cardinal.mk_congr e.toEquiv).symm
 obtain ⟨e'⟩ := Qce hcard'
 exact ⟨e.trans e'⟩
end Assembly
namespace Assembly
structure Q9 (M : Type) [AddCommGroup M] where
 f : M →+ M →+ M
 h : M →+ M
 alt : ∀ x, f x x = 0
 rad_h : ∀ x y z, f (h (f x y)) z = 0
 rad_f : ∀ x y z, f (f x y) z = 0
 no2 : ∀ w : M, w + w = 0 -> w = 0
 half : ∀ x y, h (f x y) + h (f x y) = f x y
variable {M : Type} [AddCommGroup M] (D : Q9 M)
namespace Q9
lemma anti (x y : M) : D.f y x = - D.f x y := by
 have h1 := D.alt (x + y)
 simp only [map_add, AddMonoidHom.add_apply, D.alt, zero_add, add_zero] at h1
 exact eq_neg_of_add_eq_zero_left h1
lemma Qkv (x y z : M) : D.f z (D.h (D.f x y)) = 0 := by
 rw [D.anti, D.rad_h, neg_zero]
end Q9
structure Baer (D : Q9 M) where
 val : M
namespace Baer
variable {D}
lemma ext' {a b : Baer D} (h : a.val = b.val) : a = b := by
 cases a; cases b; simp_all
instance : Group (Baer D) where
 mul a b := ⟨a.val + b.val + D.h (D.f a.val b.val)⟩
 one := ⟨0⟩
 inv a := ⟨-a.val⟩
 mul_assoc a b c := by
   apply ext'
   show (a.val + b.val + D.h (D.f a.val b.val)) + c.val
       + D.h (D.f (a.val + b.val + D.h (D.f a.val b.val)) c.val)
     = a.val + (b.val + c.val + D.h (D.f b.val c.val))
       + D.h (D.f a.val (b.val + c.val + D.h (D.f b.val c.val)))
   simp only [map_add, AddMonoidHom.add_apply, D.rad_h, D.Qkv, add_zero]
   abel
 one_mul a := by
   apply ext'
   show (0 : M) + a.val + D.h (D.f 0 a.val) = a.val
   simp
 mul_one a := by
   apply ext'
   show a.val + 0 + D.h (D.f a.val 0) = a.val
   simp
 inv_mul_cancel a := by
   apply ext'
   show -a.val + a.val + D.h (D.f (-a.val) a.val) = 0
   simp [D.alt]
lemma Qcy (a b : Baer D) : (a * b).val = a.val + b.val + D.h (D.f a.val b.val) := rfl
lemma Qjc (a : Baer D) : (a⁻¹).val = -a.val := rfl
lemma Qb1 (a b : Baer D) : (a * b * a⁻¹ * b⁻¹).val = D.f a.val b.val := by
 simp only [Qcy, Qjc, map_add, map_neg, AddMonoidHom.add_apply, AddMonoidHom.neg_apply,
   D.rad_h, D.alt, neg_zero, add_zero, zero_add]
 rw [D.anti a.val b.val]
 simp only [map_neg, neg_neg]
 conv_rhs => rw [<- D.half a.val b.val]
 abel
end Baer
end Assembly
namespace Assembly
variable {M : Type} [AddCommGroup M] (D : Q9 M)
def autMf : AddSubgroup (AddAut M) where
 carrier := {α | ∀ x y, D.f (α x) (α y) = α (D.f x y)}
 zero_mem' := fun x y => rfl
 add_mem' := by
   intro α β hα hβ x y
   show D.f (α (β x)) (α (β y)) = α (β (D.f x y))
   rw [hα, hβ]
 neg_mem' := by
   intro α hα x y
   show D.f (α.symm x) (α.symm y) = α.symm (D.f x y)
   apply α.injective
   rw [<- hα, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
variable {D}
lemma Qox (α : AddAut M) (hα : ∀ x y, D.f (α x) (α y) = α (D.f x y)) (x y : M) :
   α (D.h (D.f x y)) = D.h (D.f (α x) (α y)) := by
 have h1 : α (D.h (D.f x y)) + α (D.h (D.f x y)) = D.h (D.f (α x) (α y)) + D.h (D.f (α x) (α y)) := by
   rw [<- map_add, D.half, D.half, hα]
 have h2 : (α (D.h (D.f x y)) - D.h (D.f (α x) (α y))) + (α (D.h (D.f x y)) - D.h (D.f (α x) (α y))) = 0 := by
   rw [sub_add_sub_comm, h1, sub_self]
 exact sub_eq_zero.mp (D.no2 _ h2)
namespace Baer
def Qt (φ : MulAut (Baer D)) (x : M) : M := (φ ⟨x⟩).val
lemma Qmg (φ : MulAut (Baer D)) (x y : M) :
   Qt φ (D.h (D.f x y)) = D.h (D.f (Qt φ x) (Qt φ y)) := by
 set w := Qt φ (D.h (D.f x y)) with hw
 have hsq : (⟨D.h (D.f x y)⟩ : Baer D) * ⟨D.h (D.f x y)⟩ = (⟨x⟩ : Baer D) * ⟨y⟩ * (⟨x⟩ : Baer D)⁻¹ * (⟨y⟩ : Baer D)⁻¹ := by
   apply ext'
   rw [Qb1, Qcy]
   simp only [D.alt, map_zero, add_zero]
   exact D.half x y
 have h1 := congrArg (fun g => (φ g).val) hsq
 simp only [map_mul, map_inv] at h1
 rw [Qb1, Qcy, D.alt, map_zero, add_zero] at h1
 have h2 : w + w = D.h (D.f (Qt φ x) (Qt φ y)) + D.h (D.f (Qt φ x) (Qt φ y)) := by
   rw [D.half]; exact h1
 have h3 : (w - D.h (D.f (Qt φ x) (Qt φ y))) + (w - D.h (D.f (Qt φ x) (Qt φ y))) = 0 := by
   rw [sub_add_sub_comm, h2, sub_self]
 exact sub_eq_zero.mp (D.no2 _ h3)
lemma Qn4 (φ : MulAut (Baer D)) (x y : M) :
   Qt φ (x + y) = Qt φ x + Qt φ y := by
 have hdecomp : (⟨x + y⟩ : Baer D) = ⟨x⟩ * ⟨y⟩ * (⟨D.h (D.f x y)⟩ : Baer D)⁻¹ := by
   apply ext'
   simp only [Qcy, Qjc, map_add, map_neg, AddMonoidHom.add_apply, D.Qkv, D.rad_h,
     add_zero, neg_zero, map_zero]
   abel
 have h1 := congrArg (fun g => (φ g).val) hdecomp
 simp only [map_mul, map_inv] at h1
 show (φ ⟨x + y⟩).val = (φ ⟨x⟩).val + (φ ⟨y⟩).val
 rw [h1, Qcy, Qjc, Qcy]
 have hw : (φ ⟨D.h (D.f x y)⟩).val = D.h (D.f (φ ⟨x⟩).val (φ ⟨y⟩).val) := Qmg φ x y
 rw [hw]
 simp only [map_add, map_neg, AddMonoidHom.add_apply, D.Qkv, D.rad_h, add_zero, neg_zero, map_zero]
 abel
lemma Qqd (φ : MulAut (Baer D)) (x y : M) :
   D.f (Qt φ x) (Qt φ y) = Qt φ (D.f x y) := by
 have h1 := congrArg (fun g => (φ g).val)
   (show (⟨D.f x y⟩ : Baer D) = ⟨x⟩ * ⟨y⟩ * (⟨x⟩ : Baer D)⁻¹ * (⟨y⟩ : Baer D)⁻¹ from
     ext' (Qb1 _ _).symm)
 simp only [map_mul, map_inv] at h1
 rw [Qb1] at h1
 exact h1.symm
def Qqe : MulAut (Baer D) ≃* Multiplicative (autMf D) where
 toFun φ := Multiplicative.ofAdd
   ⟨{ toFun := Qt φ
      invFun := Qt φ⁻¹
      left_inv := fun x => by
        show (φ⁻¹ (φ ⟨x⟩)).val = x
        rw [<- MulAut.mul_apply, inv_mul_cancel]; rfl
      right_inv := fun x => by
        show (φ (φ⁻¹ ⟨x⟩)).val = x
        rw [<- MulAut.mul_apply, mul_inv_cancel]; rfl
      map_add' := Qn4 φ },
    fun x y => Qqd φ x y⟩
 invFun α :=
   { toFun := fun a => ⟨((Multiplicative.toAdd α : autMf D) : AddAut M) a.val⟩
     invFun := fun a => ⟨((Multiplicative.toAdd α : autMf D) : AddAut M).symm a.val⟩
     left_inv := fun a => by simp
     right_inv := fun a => by simp
     map_mul' := fun a b => by
       apply ext'
       simp only [Qcy, map_add]
       rw [Qox _ (Multiplicative.toAdd α).2, (Multiplicative.toAdd α).2] }
 left_inv φ := by
   ext a
   cases a; rfl
 right_inv α := by
   rfl
 map_mul' φ ψ := by
   rfl
end Baer
end Assembly
namespace Assembly
variable {M : Type} [AddCommGroup M] (D : Q9 M)
lemma Qjd (e : autMf D ≃+ ℝ) :
   Nonempty (MulAut (Baer D) ≃* Multiplicative ℝ) :=
 ⟨(Baer.Qqe (D := D)).trans (AddEquiv.toMultiplicative e)⟩
end Assembly
namespace Assembly
lemma Qgf {A : Type} [AddGroup A] (hcomm : ∀ a b : A, a + b = b + a)
   (htf : ∀ (n : ℕ) (a : A), n ≠ 0 -> n • a = 0 -> a = 0)
   (hdiv : ∀ (n : ℕ) (a : A), n ≠ 0 -> ∃ b : A, n • b = a)
   (hcard : Cardinal.mk A = Cardinal.continuum) : Nonempty (A ≃+ ℝ) := by
 letI : AddCommGroup A := { (inferInstance : AddGroup A) with add_comm := hcomm }
 haveI : IsAddTorsionFree A := ⟨fun n hn a b hab => by
   have h0 : n • (a - b) = 0 := by
     rw [smul_sub]; exact sub_eq_zero.mpr hab
   exact sub_eq_zero.mp (htf n _ hn h0)⟩
 obtain ⟨e⟩ := Qew hdiv hcard
 exact ⟨{ e with map_add' := fun a b => e.map_add a b }⟩
variable {M : Type} [AddCommGroup M] (D : Q9 M)
lemma Qdh (hcomm : ∀ a b : autMf D, a + b = b + a)
   (htf : ∀ (n : ℕ) (a : autMf D), n ≠ 0 -> n • a = 0 -> a = 0)
   (hdiv : ∀ (n : ℕ) (a : autMf D), n ≠ 0 -> ∃ b : autMf D, n • b = a)
   (hcard : Cardinal.mk (autMf D) = Cardinal.continuum) :
   ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* Multiplicative ℝ) := by
 obtain ⟨e⟩ := Qgf hcomm htf hdiv hcard
 exact ⟨Baer D, inferInstance, Qjd D e⟩
end Assembly
namespace Assembly
variable {M : Type} [AddCommGroup M] (D : Q9 M)
structure Qc (D : Q9 M) where
 k : M →+ M
 rad : ∀ x y, D.f (k x) y = 0
 sq : ∀ x, k (k x) = 0
 kf : ∀ x y, k (D.f x y) = 0
variable {D}
def Qc.aut (t : Qc D) : AddAut M where
 toFun x := x + t.k x
 invFun x := x - t.k x
 left_inv x := by simp [map_add, t.sq]
 right_inv x := by simp [map_sub, t.sq]
 map_add' x y := by simp only [map_add]; abel
lemma Qc.Qh (t : Qc D) (x : M) : t.aut x = x + t.k x := rfl
lemma Qc.Qnf (t : Qc D) : t.aut ∈ autMf D := by
 intro x y
 rw [t.Qh, t.Qh, t.Qh, t.kf, add_zero]
 simp only [map_add, AddMonoidHom.add_apply, t.rad, add_zero]
 rw [D.anti (t.k y) x, t.rad, neg_zero, add_zero]
lemma Qc.Qrm (t s : Qc D) (h1 : ∀ x, t.k (s.k x) = 0) (u : Qc D)
   (hu : ∀ x, u.k x = t.k x + s.k x) : t.aut + s.aut = u.aut := by
 ext x
 show t.aut (s.aut x) = u.aut x
 rw [t.Qh, s.Qh, u.Qh, map_add, h1, hu]
 abel
lemma Qc.Qcm (t : Qc D) : t.aut = 0 ↔ ∀ x, t.k x = 0 := by
 constructor
 . intro h x
   have := congrArg (fun e : AddAut M => e x) h
   simpa [t.Qh] using this
 . intro h
   ext x
   show x + t.k x = x
   rw [h, add_zero]
lemma Qbu (α : AddAut M)
   (hrad : ∀ x y, D.f (α x - x) y = 0)
   (hfix : ∀ x, α (α x - x) = α x - x)
   (hfixf : ∀ x y, α (D.f x y) = D.f x y) :
   ∃ t : Qc D, t.aut = α := by
 refine ⟨⟨{ toFun := fun x => α x - x, map_zero' := by simp,
             map_add' := fun x y => by simp only [map_add]; abel }, hrad, ?_, ?_⟩, ?_⟩
 . intro x
   show α (α x - x) - (α x - x) = 0
   rw [hfix, sub_self]
 . intro x y
   show α (D.f x y) - D.f x y = 0
   rw [hfixf, sub_self]
 . ext x
   show x + (α x - x) = α x
   abel
end Assembly
namespace Template
def dig (k : ℕ) (x : ℚ) : ℤ := ⌊(5 : ℚ) ^ (k + 1) * x⌋ - 5 * ⌊(5 : ℚ) ^ k * x⌋
lemma Qrn (x : ℚ) (n : ℕ) :
   ∑ k ∈ Finset.range n, (dig k x : ℚ) / 5 ^ (k + 1) = (⌊(5 : ℚ) ^ n * x⌋ : ℚ) / 5 ^ n - ⌊x⌋ := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [Finset.sum_range_succ, ih, dig]
   push_cast
   field_simp
   ring
def Lev (n : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (5 : ℚ) ^ n * x = z
lemma Qdy {n : ℕ} {x : ℚ} (h : Lev n x) : (⌊(5 : ℚ) ^ n * x⌋ : ℚ) = (5 : ℚ) ^ n * x := by
 obtain ⟨z, hz⟩ := h; rw [hz, Int.floor_intCast]
lemma Qoy {n : ℕ} {x : ℚ} (h : Lev n x) :
   x = ⌊x⌋ + ∑ k ∈ Finset.range n, (dig k x : ℚ) / 5 ^ (k + 1) := by
 rw [Qrn, Qdy h]
 field_simp
 ring
lemma Qi {n n' : ℕ} {x : ℚ} (h : Lev n x) (hn : n ≤ n') : Lev n' x := by
 obtain ⟨z, hz⟩ := h
 refine ⟨5 ^ (n' - n) * z, ?_⟩
 push_cast
 rw [<- hz, <- mul_assoc, <- pow_add, Nat.sub_add_cancel hn]
lemma Qmh {n k : ℕ} {x : ℚ} (h : Lev n x) (hk : n ≤ k) : dig k x = 0 := by
 have h1 := Qdy (Qi h hk)
 have h2 := Qdy (Qi h (hk.trans (Nat.le_succ k)))
 have : (dig k x : ℚ) = 0 := by
   simp only [dig]; push_cast; rw [h1, h2]; simp only [pow_succ]; ring
 exact_mod_cast this
def Phi (w : ℕ -> ℤ) (n : ℕ) (x : ℚ) : ℤ := ⌊x⌋ + ∑ k ∈ Finset.range n, w k * dig k x
lemma Qh8 (w : ℕ -> ℤ) {n n' : ℕ} {x : ℚ} (h : Lev n x) (hn : n ≤ n') :
   Phi w n' x = Phi w n x := by
 simp only [Phi, add_right_inj]
 symm
 apply Finset.sum_subset (Finset.range_subset_range.mpr hn)
 intro k _ hk
 rw [Qmh h (by simpa using hk), mul_zero]
lemma Qgj (w : ℕ -> ℤ) (m : ℕ) (hw : ∀ k, (3 : ℤ) ^ m ∣ 5 ^ (k + 1) * w k - 1)
   {n : ℕ} {x : ℚ} (h : Lev n x) :
   ∃ q : ℤ, (5 : ℚ) ^ n * ((Phi w n x : ℚ) - x) = (3 : ℚ) ^ m * q := by
 choose c hc using hw
 refine ⟨∑ k ∈ Finset.range n, c k * 5 ^ (n - (k + 1)) * dig k x, ?_⟩
 have hx := Qoy h
 have hdiff : (Phi w n x : ℚ) - x
     = ∑ k ∈ Finset.range n, ((w k : ℚ) * dig k x - (dig k x : ℚ) / 5 ^ (k + 1)) := by
   simp only [Phi]; push_cast; rw [Finset.sum_sub_distrib]; linarith [hx]
 rw [hdiff, Finset.mul_sum]; push_cast; rw [Finset.mul_sum]
 refine Finset.sum_congr rfl (fun k hk => ?_)
 have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
 have hck : ((5 : ℚ) ^ (k + 1)) * (w k : ℚ) - 1 = (3 : ℚ) ^ m * c k := by exact_mod_cast hc k
 have h5 : (5 : ℚ) ^ n = 5 ^ (n - (k + 1)) * 5 ^ (k + 1) := by
   rw [<- pow_add, Nat.sub_add_cancel hkn]
 rw [h5]
 have e : (5 : ℚ) ^ (k + 1) * ((dig k x : ℚ) / 5 ^ (k + 1)) = dig k x :=
   mul_div_cancel₀ _ (by positivity)
 linear_combination ((5 : ℚ) ^ (n - (k + 1)) * (dig k x : ℚ)) * hck - (5 : ℚ) ^ (n - (k + 1)) * e
lemma Qng {ℓ k : ℕ} {a : ℚ} (ha : Lev ℓ a) (hk : ℓ ≤ k) (x : ℚ) : dig k (x - a) = dig k x := by
 obtain ⟨A, hA⟩ := Qi ha hk
 obtain ⟨B, hB⟩ := Qi ha (hk.trans (Nat.le_succ k))
 simp only [dig]
 rw [mul_sub, mul_sub, hA, hB, Int.floor_sub_intCast, Int.floor_sub_intCast]
 have : (B : ℤ) = 5 * A := by
   have h' : ((B : ℤ) : ℚ) = 5 * (A : ℚ) := by
     rw [<- hB, <- hA, pow_succ]; ring
   exact_mod_cast h'
 rw [this]; ring
def Qb7 (ℓ k : ℕ) (j : ℤ) : ℤ := j / (5 ^ (ℓ - (k + 1)) : ℕ) - 5 * (j / (5 ^ (ℓ - k) : ℕ))
lemma Qbk {ℓ k : ℕ} (hk : k ≤ ℓ) (x : ℚ) :
   ⌊(5 : ℚ) ^ k * x⌋ = ⌊(5 : ℚ) ^ ℓ * x⌋ / (5 ^ (ℓ - k) : ℕ) := by
 rw [<- Int.floor_div_natCast]
 congr 1
 push_cast
 rw [show (5 : ℚ) ^ ℓ = 5 ^ (ℓ - k) * 5 ^ k by rw [<- pow_add, Nat.sub_add_cancel hk]]
 field_simp
lemma Qdi {ℓ k : ℕ} (hk : k < ℓ) (x : ℚ) : dig k x = Qb7 ℓ k ⌊(5 : ℚ) ^ ℓ * x⌋ := by
 simp only [dig, Qb7]
 rw [Qbk (Nat.succ_le_of_lt hk), Qbk hk.le]
lemma Qcn (ℓ k : ℕ) (hk : k < ℓ) (j : ℤ) :
   Qb7 ℓ k (j + 5 ^ ℓ) = Qb7 ℓ k j := by
 simp only [Qb7]
 have e1 : (5 : ℤ) ^ ℓ = 5 ^ (k + 1) * ((5 ^ (ℓ - (k + 1)) : ℕ) : ℤ) := by
   push_cast; rw [<- pow_add, Nat.add_sub_cancel' (Nat.succ_le_of_lt hk)]
 have e2 : (5 : ℤ) ^ ℓ = 5 ^ k * ((5 ^ (ℓ - k) : ℕ) : ℤ) := by
   push_cast; rw [<- pow_add, Nat.add_sub_cancel' hk.le]
 have p1 : (((5 ^ (ℓ - (k + 1)) : ℕ) : ℤ)) ≠ 0 := by positivity
 have p2 : (((5 ^ (ℓ - k) : ℕ) : ℤ)) ≠ 0 := by positivity
 conv_lhs => rw [show j + 5 ^ ℓ = j + 5 ^ (k + 1) * ((5 ^ (ℓ - (k + 1)) : ℕ) : ℤ) from by rw [<- e1]]
 rw [Int.add_mul_ediv_right _ _ p1]
 rw [show j + 5 ^ (k + 1) * ((5 ^ (ℓ - (k + 1)) : ℕ) : ℤ) = j + 5 ^ k * ((5 ^ (ℓ - k) : ℕ) : ℤ)
   from by rw [<- e1, e2]]
 rw [Int.add_mul_ediv_right _ _ p2, pow_succ]
 ring
lemma shift (w : ℕ -> ℤ) (m : ℕ) (hw : ∀ k, (3 : ℤ) ^ m ∣ 5 ^ (k + 1) * w k - 1)
   {ℓ : ℕ} {a : ℚ} (ha : Lev ℓ a) :
   ∃ N₀ : ℤ, ∃ G : ℤ -> ℤ, (∀ j, G (j + 5 ^ ℓ) = G j) ∧
     ∀ (n : ℕ) (x : ℚ), ℓ ≤ n -> Lev n x →
       Phi w n (x - a) - Phi w n x = N₀ + 3 ^ m * G ⌊(5 : ℚ) ^ ℓ * x⌋ := by
 obtain ⟨A, hA⟩ := ha
 have hcop : IsCoprime ((5 : ℤ) ^ ℓ) ((3 : ℤ) ^ m) :=
   IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
 obtain ⟨u, v, huv⟩ := hcop
 set N₀ : ℤ := -A * u
 let H : ℤ -> ℤ := fun j => (j - A) / (5 ^ ℓ : ℕ) - j / (5 ^ ℓ : ℕ)
   + ∑ k ∈ Finset.range ℓ, w k * (Qb7 ℓ k (j - A) - Qb7 ℓ k j)
 have hH : ∀ (n : ℕ) (x : ℚ), ℓ ≤ n -> Phi w n (x - a) - Phi w n x = H ⌊(5 : ℚ) ^ ℓ * x⌋ := by
   intro n x hn
   simp only [Phi, H]
   have hfl : ⌊x - a⌋ = (⌊(5 : ℚ) ^ ℓ * x⌋ - A) / (5 ^ ℓ : ℕ) := by
     rw [<- Int.floor_sub_intCast, <- hA, <- Int.floor_div_natCast]
     congr 1; push_cast; field_simp
   have hfl0 : ⌊x⌋ = ⌊(5 : ℚ) ^ ℓ * x⌋ / (5 ^ ℓ : ℕ) := by
     rw [<- Int.floor_div_natCast]; congr 1; push_cast; field_simp
   have hsplit : ∀ y : ℚ, ∑ k ∈ Finset.range n, w k * dig k y
       = ∑ k ∈ Finset.range ℓ, w k * dig k y + ∑ k ∈ Finset.Ico ℓ n, w k * dig k y := by
     intro y; exact (Finset.sum_range_add_sum_Ico _ hn).symm
   rw [hsplit, hsplit, hfl, hfl0]
   have hhigh : ∑ k ∈ Finset.Ico ℓ n, w k * dig k (x - a) = ∑ k ∈ Finset.Ico ℓ n, w k * dig k x :=
     Finset.sum_congr rfl (fun k hk => by rw [Qng ⟨A, hA⟩ (Finset.mem_Ico.mp hk).1])
   have hlow : ∀ k ∈ Finset.range ℓ, w k * dig k (x - a) - w k * dig k x
       = w k * (Qb7 ℓ k (⌊(5 : ℚ) ^ ℓ * x⌋ - A) - Qb7 ℓ k ⌊(5 : ℚ) ^ ℓ * x⌋) := by
     intro k hk
     have hk' := Finset.mem_range.mp hk
     rw [Qdi hk', Qdi hk' x, mul_sub ((5 : ℚ) ^ ℓ) x a, hA,
       Int.floor_sub_intCast, mul_sub]
   rw [hhigh, <- Finset.sum_congr rfl hlow, Finset.sum_sub_distrib]
   ring
 have hHper : ∀ j, H (j + 5 ^ ℓ) = H j := by
   intro j
   simp only [H]
   have p5 : ((5 ^ ℓ : ℕ) : ℤ) ≠ 0 := by positivity
   rw [show j + 5 ^ ℓ - A = (j - A) + 5 ^ ℓ by ring]
   rw [Finset.sum_congr rfl (fun k hk => by
     rw [Qcn ℓ k (Finset.mem_range.mp hk), Qcn ℓ k (Finset.mem_range.mp hk)])]
   have e : (5 : ℤ) ^ ℓ = 1 * ((5 ^ ℓ : ℕ) : ℤ) := by push_cast; ring
   rw [e, Int.add_mul_ediv_right _ _ p5, Int.add_mul_ediv_right _ _ p5]
   ring
 refine ⟨N₀, fun j => (H j - N₀) / 3 ^ m, fun j => by simp only [hHper], ?_⟩
 intro n x hn hx
 rw [hH n x hn]
 have hdvd : (3 : ℤ) ^ m ∣ H ⌊(5 : ℚ) ^ ℓ * x⌋ - N₀ := by
   have hxa : Lev n (x - a) := by
     obtain ⟨zx, hzx⟩ := hx
     obtain ⟨za, hza⟩ := Qi ⟨A, hA⟩ hn
     exact ⟨zx - za, by push_cast; rw [mul_sub, hzx, hza]⟩
   obtain ⟨q1, hq1⟩ := Qgj w m hw hxa
   obtain ⟨q2, hq2⟩ := Qgj w m hw hx
   rw [<- hH n x hn]
   have hq : ((Phi w n (x - a) - Phi w n x - N₀) * 5 ^ n : ℤ)
       = 3 ^ m * (q1 - q2 - 5 ^ (n - ℓ) * A * v) := by
     have h5 : (5 : ℚ) ^ n = 5 ^ (n - ℓ) * 5 ^ ℓ := by rw [<- pow_add, Nat.sub_add_cancel hn]
     have huvQ : (u : ℚ) * 5 ^ ℓ + v * 3 ^ m = 1 := by exact_mod_cast huv
     have key : (((Phi w n (x - a) : ℚ) - Phi w n x - ((-A * u : ℤ) : ℚ)) * 5 ^ n)
         = 3 ^ m * ((q1 : ℚ) - q2 - 5 ^ (n - ℓ) * A * v) := by
       rw [h5] at hq1 hq2 ⊢
       push_cast
       linear_combination hq1 - hq2 - (5 : ℚ) ^ (n - ℓ) * hA + (5 : ℚ) ^ (n - ℓ) * (A : ℚ) * huvQ
     exact_mod_cast key
   have hcop' : IsCoprime ((3 : ℤ) ^ m) ((5 : ℤ) ^ n) :=
     IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))
   exact hcop'.dvd_of_dvd_mul_right ⟨_, hq⟩
 rw [Int.mul_ediv_cancel' hdvd]
 ring
lemma tower (w w' c : ℕ -> ℤ) (m K : ℕ) (hc : ∀ k, w' k - w k = 3 ^ m * c k)
   (hK : ∀ k, K ≤ k -> c k = 0) :
   ∃ g : ℤ -> ℤ, (∀ j, g (j + 5 ^ K) = g j) ∧
     ∀ (n : ℕ) (x : ℚ), K ≤ n -> Phi w' n x - Phi w n x = 3 ^ m * g ⌊(5 : ℚ) ^ K * x⌋ := by
 refine ⟨fun j => ∑ k ∈ Finset.range K, c k * Qb7 K k j, fun j => ?_, fun n x hn => ?_⟩
 . exact Finset.sum_congr rfl (fun k hk => by rw [Qcn K k (Finset.mem_range.mp hk)])
 . simp only [Phi, add_sub_add_left_eq_sub, <- Finset.sum_sub_distrib, <- sub_mul, hc]
   rw [<- Finset.sum_range_add_sum_Ico _ hn, Finset.mul_sum]
   rw [Finset.sum_eq_zero (s := Finset.Ico K n) (fun k hk => by
     rw [hK k (Finset.mem_Ico.mp hk).1, mul_zero, zero_mul]), add_zero]
   refine Finset.sum_congr rfl (fun k hk => ?_)
   rw [Qdi (Finset.mem_range.mp hk)]
   ring
def wt (m k : ℕ) : ℤ :=
 ((((5 : ZMod (3 ^ max m (k + 1))) ^ (k + 1))⁻¹ : ZMod (3 ^ max m (k + 1))).val : ℤ)
lemma Qkw (m k : ℕ) : (3 : ℤ) ^ max m (k + 1) ∣ 5 ^ (k + 1) * wt m k - 1 := by
 set e := max m (k + 1)
 have hcop : Nat.Coprime (5 ^ (k + 1)) (3 ^ e) := Nat.Coprime.pow _ _ (by norm_num)
 have h1 : ((5 ^ (k + 1) : ℕ) : ZMod (3 ^ e)) * ((5 ^ (k + 1) : ℕ) : ZMod (3 ^ e))⁻¹ = 1 :=
   ZMod.coe_mul_inv_eq_one _ hcop
 have h2 : (((5 ^ (k + 1) * wt m k - 1 : ℤ)) : ZMod (3 ^ e)) = 0 := by
   simp only [wt, e]
   push_cast
   rw [ZMod.natCast_val, ZMod.cast_id', id]
   push_cast at h1
   rw [h1, sub_self]
 have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ e)).mp h2
 exact_mod_cast this
lemma Qg4 (m k : ℕ) : (3 : ℤ) ^ m ∣ 5 ^ (k + 1) * wt m k - 1 :=
 (pow_dvd_pow 3 (le_max_left m (k + 1))).trans (Qkw m k)
lemma Qmi (m k : ℕ) : (3 : ℤ) ^ m ∣ wt (m + 1) k - wt m k := by
 have h1 := (pow_dvd_pow 3 (Nat.le_succ m)).trans (Qg4 (m + 1) k)
 have h2 := Qg4 m k
 have h3 : (3 : ℤ) ^ m ∣ (wt (m + 1) k - wt m k) * 5 ^ (k + 1) := by
   have := dvd_sub h1 h2
   rw [show 5 ^ (k + 1) * wt (m + 1) k - 1 - (5 ^ (k + 1) * wt m k - 1)
     = (wt (m + 1) k - wt m k) * 5 ^ (k + 1) by ring] at this
   exact this
 exact (IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num))).dvd_of_dvd_mul_right h3
lemma Qro (m k : ℕ) (hk : m ≤ k) : wt (m + 1) k = wt m k := by
 have e : max (m + 1) (k + 1) = max m (k + 1) := by omega
 unfold wt
 rw [e]
end Template
namespace TemplateF
open Template
instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
lemma Qrp {n n' : ℕ} {a b : ℚ} (ha : Lev n a) (hb : Lev n' b) : Lev (n + n') (a + b) := by
 obtain ⟨A, hA⟩ := Qi ha (Nat.le_add_right n n')
 obtain ⟨B, hB⟩ := Qi hb (Nat.le_add_left n' n)
 exact ⟨A + B, by push_cast; rw [mul_add, hA, hB]⟩
def Psi : AddSubgroup ℚ where
 carrier := {x | ∃ n, Lev n x}
 zero_mem' := ⟨0, 0, by simp⟩
 add_mem' := by
   rintro a b ⟨n, ha⟩ ⟨n', hb⟩
   exact ⟨n + n', Qrp ha hb⟩
 neg_mem' := by
   rintro a ⟨n, A, hA⟩
   exact ⟨n, -A, by push_cast; rw [mul_neg, hA]⟩
def lev (x : ℚ) : ℕ := by
 classical exact if h : ∃ n, Lev n x then Nat.find h else 0
lemma Qdz {x : ℚ} (hx : x ∈ Psi) : Lev (lev x) x := by
 classical
 have h : ∃ n, Lev n x := hx
 simp only [lev, dif_pos h]
 exact Nat.find_spec h
def PhiI (w : ℕ -> ℤ) (x : ℚ) : ℤ := Phi w (lev x) x
lemma Qch (w : ℕ -> ℤ) {n : ℕ} {x : ℚ} (hx : x ∈ Psi) (h : Lev n x) :
   PhiI w x = Phi w n x := by
 have h0 := Qdz hx
 unfold PhiI
 rw [<- Qh8 w h0 (le_max_left (lev x) n), Qh8 w h (le_max_right (lev x) n)]
def inv3 : Z5 := PadicInt.inv (3 : ℕ)
def half : Z5 := PadicInt.inv (2 : ℕ)
lemma Qy : (3 : Z5) * inv3 = 1 := by
 have := PadicInt.mul_inv (p := 5) (z := ((3 : ℕ) : Z5))
   (PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num))
 simpa [inv3] using this
lemma Q0 : (2 : Z5) * half = 1 := by
 have := PadicInt.mul_inv (p := 5) (z := ((2 : ℕ) : Z5))
   (PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num))
 simpa [half] using this
abbrev Pt2 := Psi × Psi
abbrev Fn := Pt2 -> Z5
def coord (i : Fin 2) (x : Pt2) : ℚ := if i = 0 then (x.1 : ℚ) else (x.2 : ℚ)
def xm (i : Fin 2) (m : ℕ) : Fn := fun x => inv3 ^ m * (PhiI (wt m) (coord i x) : Z5)
def Qb (i : Fin 2) : Pt2 :=
 if i = 0 then (⟨1, ⟨0, 1, by simp⟩⟩, 0) else (0, ⟨1, ⟨0, 1, by simp⟩⟩)
def slope (i : Fin 2) : Fn →+ Z5 where
 toFun g := g (Qb i) - g 0
 map_zero' := by simp
 map_add' g h := by simp only [Pi.add_apply]; abel
def IsRat (c : Z5) : Prop := ∃ q : ℚ, (c : Q5) = q
def Const : AddSubgroup Fn where
 carrier := {g | ∃ c : Z5, IsRat c ∧ g = fun _ => c}
 zero_mem' := ⟨0, ⟨0, by simp⟩, rfl⟩
 add_mem' := by
   rintro g h ⟨c, ⟨q, hq⟩, rfl⟩ ⟨d, ⟨r, hr⟩, rfl⟩
   exact ⟨c + d, ⟨q + r, by push_cast; rw [hq, hr]⟩, rfl⟩
 neg_mem' := by
   rintro g ⟨c, ⟨q, hq⟩, rfl⟩
   exact ⟨-c, ⟨-q, by push_cast; rw [hq]⟩, rfl⟩
lemma Qex {g : Fn} (hg : g ∈ Const) (i : Fin 2) : slope i g = 0 := by
 obtain ⟨c, -, rfl⟩ := hg
 simp [slope]
def Q2 (Λ : Subring Z5) (ℓ : ℕ) (G : ℤ -> Z5) : Prop :=
 (∀ j, G (j + 5 ^ ℓ) = G j) ∧ ∀ j, G j ∈ Λ
lemma Qbe (Λ : Subring Z5) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') {G : ℤ -> Z5}
   (hG : Q2 Λ ℓ G) :
   Q2 Λ ℓ' (fun j => G (j / (5 ^ (ℓ' - ℓ) : ℕ))) ∧
     ∀ y : ℚ, G ⌊(5 : ℚ) ^ ℓ * y⌋ = G (⌊(5 : ℚ) ^ ℓ' * y⌋ / (5 ^ (ℓ' - ℓ) : ℕ)) := by
 refine ⟨⟨fun j => ?_, fun j => hG.2 _⟩, fun y => by rw [Qbk h]⟩
 have p5 : ((5 ^ (ℓ' - ℓ) : ℕ) : ℤ) ≠ 0 := by positivity
 have e : (5 : ℤ) ^ ℓ' = 5 ^ ℓ * ((5 ^ (ℓ' - ℓ) : ℕ) : ℤ) := by
   push_cast; rw [<- pow_add, Nat.add_sub_cancel' h]
 simp only
 rw [e, Int.add_mul_ediv_right _ _ p5, hG.1]
def L (Λ : Subring Z5) : AddSubgroup Fn where
 carrier := {g | ∃ ℓ G₁ G₂, Q2 Λ ℓ G₁ ∧ Q2 Λ ℓ G₂ ∧
   ∀ x : Pt2, g x = G₁ ⌊(5 : ℚ) ^ ℓ * coord 0 x⌋ + G₂ ⌊(5 : ℚ) ^ ℓ * coord 1 x⌋}
 zero_mem' := ⟨0, fun _ => 0, fun _ => 0, ⟨fun _ => rfl, fun _ => Λ.zero_mem⟩,
   ⟨fun _ => rfl, fun _ => Λ.zero_mem⟩, fun _ => by simp⟩
 add_mem' := by
   rintro g h ⟨ℓ, G₁, G₂, h1, h2, hg⟩ ⟨ℓ', H₁, H₂, k1, k2, hh⟩
   obtain ⟨a1, b1⟩ := Qbe Λ (le_max_left ℓ ℓ') h1
   obtain ⟨a2, b2⟩ := Qbe Λ (le_max_left ℓ ℓ') h2
   obtain ⟨c1, d1⟩ := Qbe Λ (le_max_right ℓ ℓ') k1
   obtain ⟨c2, d2⟩ := Qbe Λ (le_max_right ℓ ℓ') k2
   refine ⟨max ℓ ℓ', fun j => G₁ (j / (5 ^ (max ℓ ℓ' - ℓ) : ℕ)) + H₁ (j / (5 ^ (max ℓ ℓ' - ℓ') : ℕ)),
     fun j => G₂ (j / (5 ^ (max ℓ ℓ' - ℓ) : ℕ)) + H₂ (j / (5 ^ (max ℓ ℓ' - ℓ') : ℕ)),
     ⟨fun j => by
       have e1 := a1.1 j; have e2 := c1.1 j; simp only at e1 e2 ⊢; rw [e1, e2],
       fun j => Λ.add_mem (a1.2 j) (c1.2 j)⟩,
     ⟨fun j => by
       have e1 := a2.1 j; have e2 := c2.1 j; simp only at e1 e2 ⊢; rw [e1, e2],
       fun j => Λ.add_mem (a2.2 j) (c2.2 j)⟩, fun x => ?_⟩
   simp only [Pi.add_apply, hg, hh, b1, b2, d1, d2]
   ring
 neg_mem' := by
   rintro g ⟨ℓ, G₁, G₂, h1, h2, hg⟩
   refine ⟨ℓ, fun j => -G₁ j, fun j => -G₂ j, ⟨fun j => by simp only; rw [h1.1],
     fun j => Λ.neg_mem (h1.2 j)⟩, ⟨fun j => by simp only; rw [h2.1], fun j => Λ.neg_mem (h2.2 j)⟩,
     fun x => ?_⟩
   simp only [Pi.neg_apply, hg]
   ring
lemma Qh9 (ℓ : ℕ) (i j : Fin 2) :
   ⌊(5 : ℚ) ^ ℓ * coord j (Qb i)⌋ = if i = j then 5 ^ ℓ else 0 := by
 fin_cases i <;> fin_cases j <;> simp [coord, Qb] <;> exact_mod_cast Int.floor_intCast _
lemma Qje (Λ : Subring Z5) {g : Fn} (hg : g ∈ L Λ) (i : Fin 2) : slope i g = 0 := by
 obtain ⟨ℓ, G₁, G₂, h1, h2, hgx⟩ := hg
 simp only [slope, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hgx]
 have z0 : ∀ j : Fin 2, ⌊(5 : ℚ) ^ ℓ * coord j (0 : Pt2)⌋ = 0 := by
   intro j; fin_cases j <;> simp [coord]
 rw [Qh9, Qh9, z0, z0]
 have a1 := h1.1 0; have a2 := h2.1 0
 simp only [zero_add] at a1 a2
 fin_cases i <;> simp [a1, a2]
lemma Qn5 (i j : Fin 2) : coord j (Qb i) = if i = j then 1 else 0 := by
 fin_cases i <;> fin_cases j <;> simp [coord, Qb]
lemma Qqf (w : ℕ -> ℤ) : PhiI w 1 = 1 := by
 rw [Qch w (n := 0) ⟨0, 1, by simp⟩ ⟨1, by simp⟩]; simp [Phi]
lemma Qek (w : ℕ -> ℤ) : PhiI w 0 = 0 := by
 rw [Qch w (n := 0) ⟨0, 0, by simp⟩ ⟨0, by simp⟩]; simp [Phi]
lemma Qba (i j : Fin 2) (m : ℕ) : slope i (xm j m) = if i = j then inv3 ^ m else 0 := by
 have z : coord j (0 : Pt2) = 0 := by fin_cases j <;> simp [coord]
 simp only [slope, AddMonoidHom.coe_mk, ZeroHom.coe_mk, xm, Qn5, z, Qek]
 split_ifs <;> simp [Qqf, Qek]
lemma Qg (i : Fin 2) (x : Pt2) : coord i x ∈ Psi := by
 fin_cases i
 . exact x.1.2
 . exact x.2.2
lemma Qf (m : ℕ) : inv3 ^ m * (3 : Z5) ^ m = 1 := by
 rw [<- mul_pow, mul_comm, Qy, one_pow]
lemma Qoz (Λ : Subring Z5) (i : Fin 2) (m : ℕ) :
   (3 : Z5) • xm i (m + 1) - xm i m ∈ L Λ := by
 set c : ℕ -> ℤ := fun k => (wt (m + 1) k - wt m k) / 3 ^ m
 have hc : ∀ k, wt (m + 1) k - wt m k = 3 ^ m * c k :=
   fun k => (Int.mul_ediv_cancel' (Qmi m k)).symm
 have hK : ∀ k, m ≤ k -> c k = 0 := by
   intro k hk; simp only [c]; rw [Qro m k hk, sub_self, Int.zero_ediv]
 obtain ⟨g, hgper, hg⟩ := tower (wt m) (wt (m + 1)) c m m hc hK
 let G : ℤ -> Z5 := fun j => (g j : Z5)
 have hG : Q2 Λ m G := ⟨fun j => by simp only [G]; rw [hgper], fun j => intCast_mem Λ _⟩
 have h0 : Q2 Λ m (fun _ => 0) := ⟨fun _ => rfl, fun _ => Λ.zero_mem⟩
 have key : ∀ x : Pt2, ((3 : Z5) • xm i (m + 1) - xm i m) x = G ⌊(5 : ℚ) ^ m * coord i x⌋ := by
   intro x
   obtain ⟨n0, hn0⟩ := Qg i x
   set n := max n0 m
   have hl : Lev n (coord i x) := Qi hn0 (le_max_left _ _)
   have e := hg n (coord i x) (le_max_right _ _)
   simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, xm, G]
   rw [Qch _ (Qg i x) hl, Qch _ (Qg i x) hl]
   have e' : ((Phi (wt (m + 1)) n (coord i x) : ℤ) : Z5)
       = (Phi (wt m) n (coord i x) : Z5) + 3 ^ m * (g ⌊(5 : ℚ) ^ m * coord i x⌋ : Z5) := by
     rw [<- sub_eq_iff_eq_add']; exact_mod_cast e
   rw [e', pow_succ]
   linear_combination (↑(g ⌊(5 : ℚ) ^ m * coord i x⌋) : Z5) * Qf m
     + (inv3 ^ m * ((Phi (wt m) n (coord i x) : Z5) + 3 ^ m * (g ⌊(5 : ℚ) ^ m * coord i x⌋ : Z5)))
       * Qy
 fin_cases i
 . exact ⟨m, G, fun _ => 0, hG, h0, fun x => by rw [key]; simp⟩
 . exact ⟨m, fun _ => 0, G, h0, hG, fun x => by rw [key]; simp⟩
lemma Qhp : ((inv3 : Z5) : Q5) = (3 : Q5)⁻¹ := by
 have h := congrArg (fun z : Z5 => (z : Q5)) Qy
 simp only [PadicInt.coe_mul, PadicInt.coe_one] at h
 have h3 : ((3 : Z5) : Q5) = 3 := by norm_cast
 rw [h3] at h
 exact (eq_inv_of_mul_eq_one_right h)
lemma Qgk (i : Fin 2) (x a : Pt2) : coord i (x - a) = coord i x - coord i a := by
 fin_cases i <;> simp [coord]
lemma Qj6 (Λ : Subring Z5) (i : Fin 2) (m : ℕ) (a : Pt2) :
   ∃ c ∈ Const, ∃ l ∈ L Λ, (fun x => xm i m (x - a)) - xm i m = c + l := by
 obtain ⟨ℓ, ha⟩ := Qg i a
 obtain ⟨N₀, G, hGper, hG⟩ := shift (wt m) m (Qg4 m) ha
 let c : Z5 := inv3 ^ m * (N₀ : Z5)
 have hc : IsRat c := ⟨((3 : ℚ)⁻¹) ^ m * N₀, by
   simp only [c, PadicInt.coe_mul, PadicInt.coe_pow, Qhp, PadicInt.coe_intCast]; push_cast; rfl⟩
 let GZ : ℤ -> Z5 := fun j => (G j : Z5)
 have hGZ : Q2 Λ ℓ GZ := ⟨fun j => by simp only [GZ]; rw [hGper], fun j => intCast_mem Λ _⟩
 have h0 : Q2 Λ ℓ (fun _ => 0) := ⟨fun _ => rfl, fun _ => Λ.zero_mem⟩
 have key : ∀ x : Pt2, xm i m (x - a) - xm i m x = c + GZ ⌊(5 : ℚ) ^ ℓ * coord i x⌋ := by
   intro x
   obtain ⟨n0, hn0⟩ := Qg i x
   set n := max n0 ℓ
   have hx : Lev n (coord i x) := Qi hn0 (le_max_left _ _)
   have hxa : Lev n (coord i x - coord i a) := by
     obtain ⟨X, hX⟩ := hx; obtain ⟨A, hA⟩ := Qi ha (le_max_right n0 ℓ)
     exact ⟨X - A, by push_cast; rw [mul_sub, hX, hA]⟩
   have e := hG n (coord i x) (le_max_right _ _) hx
   simp only [xm, Qgk]
   rw [Qch _ (Psi.sub_mem (Qg i x) (Qg i a)) hxa, Qch _ (Qg i x) hx]
   have e' : ((Phi (wt m) n (coord i x - coord i a) : ℤ) : Z5)
       = (Phi (wt m) n (coord i x) : Z5) + N₀ + 3 ^ m * (G ⌊(5 : ℚ) ^ ℓ * coord i x⌋ : Z5) := by
     have := congrArg (fun z : ℤ => (z : Z5)) e
     push_cast at this
     linear_combination this
   rw [e']
   simp only [c, GZ]
   linear_combination (↑(G ⌊(5 : ℚ) ^ ℓ * coord i x⌋) : Z5) * Qf m
 refine ⟨fun _ => c, ⟨c, hc, rfl⟩, ?_⟩
 fin_cases i
 . refine ⟨_, ⟨ℓ, GZ, fun _ => 0, hGZ, h0, fun x => rfl⟩, ?_⟩
   funext x; simp only [Pi.sub_apply, Pi.add_apply]; rw [key]; simp
 . refine ⟨_, ⟨ℓ, fun _ => 0, GZ, h0, hGZ, fun x => rfl⟩, ?_⟩
   funext x; simp only [Pi.sub_apply, Pi.add_apply]; rw [key]; simp
end TemplateF
namespace BaerF
open TemplateF Assembly
lemma Qda {a b : Z5} (ha : IsRat a) (hb : IsRat b) : IsRat (a * b) := by
 obtain ⟨q, hq⟩ := ha; obtain ⟨r, hr⟩ := hb
 exact ⟨q * r, by rw [PadicInt.coe_mul, hq, hr]; push_cast; ring⟩
lemma Qo0 {a b : Z5} (ha : IsRat a) (hb : IsRat b) : IsRat (a - b) := by
 obtain ⟨q, hq⟩ := ha; obtain ⟨r, hr⟩ := hb
 exact ⟨q - r, by rw [PadicInt.coe_sub, hq, hr]; push_cast; ring⟩
variable (M : AddSubgroup Fn) (hhalf : ∀ g ∈ M, half • g ∈ M) (hconst : Const ≤ M)
 (hrat : ∀ g ∈ M, ∀ i, IsRat (slope i g))
def Qkx (g h : M) : Z5 :=
 slope 0 (g : Fn) * slope 1 (h : Fn) - slope 1 (g : Fn) * slope 0 (h : Fn)
end BaerF
namespace TemplateM
open Template TemplateF BaerF
lemma Qky : ((half : Z5) : Q5) = (2 : Q5)⁻¹ := by
 have h := congrArg (fun z : Z5 => (z : Q5)) Q0
 simp only [PadicInt.coe_mul, PadicInt.coe_one] at h
 have h2 : ((2 : Z5) : Q5) = 2 := by norm_cast
 rw [h2] at h
 exact eq_inv_of_mul_eq_one_right h
lemma Qfp : IsRat half := ⟨(2 : ℚ)⁻¹, by rw [Qky]; push_cast; rfl⟩
lemma Qia : IsRat inv3 := ⟨(3 : ℚ)⁻¹, by rw [Qhp]; push_cast; rfl⟩
lemma Qel {a : Z5} (ha : IsRat a) (n : ℕ) : IsRat (a ^ n) := by
 obtain ⟨q, hq⟩ := ha; exact ⟨q ^ n, by rw [PadicInt.coe_pow, hq]; push_cast; rfl⟩
lemma Qfq : IsRat 0 := ⟨0, by simp⟩
lemma Qkz {S : Set Fn} (hS : ∀ g ∈ S, half • g ∈ AddSubgroup.closure S) :
   ∀ g ∈ AddSubgroup.closure S, half • g ∈ AddSubgroup.closure S := by
 intro g hg
 induction hg using AddSubgroup.closure_induction with
 | mem g hg => exact hS g hg
 | zero => simp [AddSubgroup.zero_mem]
 | add g h _ _ hg hh => rw [smul_add]; exact AddSubgroup.add_mem _ hg hh
 | neg g _ hg => rw [smul_neg]; exact AddSubgroup.neg_mem _ hg
lemma Qmj {S : Set Fn} (hS : ∀ g ∈ S, ∀ i, IsRat (slope i g)) :
   ∀ g ∈ AddSubgroup.closure S, ∀ i, IsRat (slope i g) := by
 intro g hg i
 induction hg using AddSubgroup.closure_induction with
 | mem g hg => exact hS g hg i
 | zero => rw [map_zero]; exact Qfq
 | add g h _ _ hg hh =>
   rw [map_add]; obtain ⟨q, hq⟩ := hg; obtain ⟨r, hr⟩ := hh
   exact ⟨q + r, by rw [PadicInt.coe_add, hq, hr]; push_cast; ring⟩
 | neg g _ hg =>
   rw [map_neg]; obtain ⟨q, hq⟩ := hg; exact ⟨-q, by rw [PadicInt.coe_neg, hq]; push_cast; ring⟩
variable (Λ : Subring Z5)
def ZT : AddSubgroup Fn := L Λ ⊔ Const
def genM : Set Fn := (ZT Λ : Set Fn) ∪ {g | ∃ (i : Fin 2) (m e : ℕ), g = half ^ e • xm i m}
def MT : AddSubgroup Fn := AddSubgroup.closure (genM Λ)
lemma Qs0 (hΛ : half ∈ Λ) {g : Fn} (hg : g ∈ L Λ) : half • g ∈ L Λ := by
 obtain ⟨ℓ, G₁, G₂, h1, h2, hgx⟩ := hg
 refine ⟨ℓ, fun j => half * G₁ j, fun j => half * G₂ j,
   ⟨fun j => by simp only; rw [h1.1], fun j => Λ.mul_mem hΛ (h1.2 j)⟩,
   ⟨fun j => by simp only; rw [h2.1], fun j => Λ.mul_mem hΛ (h2.2 j)⟩, fun x => ?_⟩
 simp only [Pi.smul_apply, smul_eq_mul, hgx]; ring
lemma Qn6 {g : Fn} (hg : g ∈ Const) : half • g ∈ Const := by
 obtain ⟨c, hc, rfl⟩ := hg
 exact ⟨half * c, Qda Qfp hc, by funext; simp⟩
lemma Qnh (hΛ : half ∈ Λ) : ∀ g ∈ MT Λ, half • g ∈ MT Λ := by
 apply Qkz
 rintro g (hg | ⟨i, m, e, rfl⟩)
 . obtain ⟨l, hl, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hg
   rw [smul_add]
   exact AddSubgroup.subset_closure (Or.inl (AddSubgroup.mem_sup.mpr
     ⟨_, Qs0 Λ hΛ hl, _, Qn6 hc, rfl⟩))
 . exact AddSubgroup.subset_closure (Or.inr ⟨i, m, e + 1, by rw [smul_smul, pow_succ, mul_comm]⟩)
lemma Qo1 : ∀ g ∈ MT Λ, ∀ i, IsRat (slope i g) := by
 apply Qmj
 rintro _ (hg | ⟨j, m, e, rfl⟩) i
 . obtain ⟨l, hl, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hg
   rw [map_add, Qje Λ hl, Qex hc, add_zero]; exact Qfq
 . have hs : slope i (half ^ e • xm j m) = half ^ e * slope i (xm j m) := by
     simp only [TemplateF.slope, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]; ring
   rw [hs, Qba]
   split_ifs
   . exact Qda (Qel Qfp e) (Qel Qia m)
   . rw [mul_zero]; exact Qfq
lemma Qcz (i j : Fin 2) (y : Pt2) :
   coord j (y + Qb i) = coord j y + if i = j then 1 else 0 := by
 fin_cases i <;> fin_cases j <;> simp [coord, Qb]
lemma Qk0 (w : ℕ -> ℤ) {c : ℚ} (hc : c ∈ Psi) : PhiI w (c + 1) = PhiI w c + 1 := by
 obtain ⟨n, hn⟩ := hc
 have h1 : Lev n (c + 1) := by
   obtain ⟨z, hz⟩ := hn; exact ⟨z + 5 ^ n, by push_cast; rw [mul_add, hz, mul_one]⟩
 have hc1 : c + 1 ∈ Psi := ⟨n, h1⟩
 rw [Qch w hc1 h1, Qch w ⟨n, hn⟩ hn]
 simp only [Phi]
 have hd : ∀ k, dig k (c + 1) = dig k c := fun k => by
   have := Qng (ℓ := 0) (a := -1) ⟨-1, by simp⟩ (Nat.zero_le k) c
   rwa [sub_neg_eq_add] at this
 simp only [hd, Int.floor_add_one]
 ring
lemma Qco : ∀ g ∈ MT Λ, ∀ (i : Fin 2) (y : Pt2), g (y + Qb i) - g y = slope i g := by
 intro g hg i y
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   rcases hg with hg | ⟨j, m, e, rfl⟩
   . obtain ⟨l, hl, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hg
     rw [map_add, Qje Λ hl, Qex hc, add_zero]
     obtain ⟨d, -, rfl⟩ := hc
     obtain ⟨ℓ, G₁, G₂, h1, h2, hgx⟩ := hl
     simp only [Pi.add_apply, hgx, Qcz]
     have per : ∀ (G : ℤ -> Z5), (∀ j, G (j + 5 ^ ℓ) = G j) -> ∀ (q : ℚ) (b : Prop) [Decidable b],
         G ⌊(5 : ℚ) ^ ℓ * (q + if b then 1 else 0)⌋ = G ⌊(5 : ℚ) ^ ℓ * q⌋ := by
       intro G hG q b _
       split_ifs
       . rw [mul_add, mul_one, show ((5 : ℚ) ^ ℓ) = ((5 ^ ℓ : ℤ) : ℚ) by push_cast; rfl,
           Int.floor_add_intCast, hG]
       . rw [add_zero]
     rw [per G₁ h1.1, per G₂ h2.1]
     ring
   . have hs : slope i (half ^ e • xm j m) = half ^ e * slope i (xm j m) := by
       simp only [TemplateF.slope, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]; ring
     rw [hs, Qba]
     simp only [Pi.smul_apply, smul_eq_mul, xm, Qcz]
     split_ifs with hij
     . rw [Qk0 _ (Qg j y)]; push_cast; ring
     . simp
 | zero => simp
 | add g h _ _ hg hh => rw [map_add, <- hg, <- hh]; simp only [Pi.add_apply]; ring
 | neg g _ hg => rw [map_neg, <- hg]; simp only [Pi.neg_apply]; ring
def Qe (a : Pt2) : Fn →+ Fn where
 toFun g := fun x => g (x - a)
 map_zero' := rfl
 map_add' _ _ := rfl
lemma Qe7 {ℓ : ℕ} {G : ℤ -> Z5} (hG : Q2 Λ ℓ G) (A : ℤ) :
   Q2 Λ ℓ (fun j => G (j - A)) :=
 ⟨fun j => by simp only; rw [show j + 5 ^ ℓ - A = (j - A) + 5 ^ ℓ by ring, hG.1], fun j => hG.2 _⟩
lemma Qk1 (a : Pt2) {g : Fn} (hg : g ∈ L Λ) : Qe a g ∈ L Λ := by
 obtain ⟨ℓ, G₁, G₂, h1, h2, hgx⟩ := hg
 obtain ⟨n1, hn1⟩ := Qg 0 a
 obtain ⟨n2, hn2⟩ := Qg 1 a
 set ℓ' := ℓ + n1 + n2
 obtain ⟨A1, hA1⟩ := Qi hn1 (show n1 ≤ ℓ' by omega)
 obtain ⟨A2, hA2⟩ := Qi hn2 (show n2 ≤ ℓ' by omega)
 obtain ⟨p1, q1⟩ := Qbe Λ (show ℓ ≤ ℓ' by omega) h1
 obtain ⟨p2, q2⟩ := Qbe Λ (show ℓ ≤ ℓ' by omega) h2
 refine ⟨ℓ', _, _, Qe7 Λ p1 A1, Qe7 Λ p2 A2, fun x => ?_⟩
 simp only [Qe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hgx, Qgk, q1, q2]
 rw [mul_sub, mul_sub, hA1, hA2, Int.floor_sub_intCast, Int.floor_sub_intCast]
lemma Qgl (a : Pt2) {g : Fn} (hg : g ∈ Const) : Qe a g = g := by
 obtain ⟨c, -, rfl⟩ := hg; rfl
lemma Qey (a : Pt2) (c : Z5) (g : Fn) : Qe a (c • g) = c • Qe a g := rfl
lemma Qo2 (hΛ : half ∈ Λ) (a : Pt2) : ∀ g ∈ MT Λ, Qe a g ∈ MT Λ := by
 intro g hg
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   rcases hg with hg | ⟨j, m, e, rfl⟩
   . obtain ⟨l, hl, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hg
     rw [map_add, Qgl a hc]
     exact AddSubgroup.subset_closure (Or.inl (AddSubgroup.mem_sup.mpr ⟨_, Qk1 Λ a hl, _, hc, rfl⟩))
   . rw [Qey]
     obtain ⟨c, hc, l, hl, hcl⟩ := Qj6 Λ j m a
     have h1 : Qe a (xm j m) = xm j m + (c + l) := by
       rw [<- hcl]; simp only [Qe, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; abel
     rw [h1]
     have hx : xm j m ∈ MT Λ := AddSubgroup.subset_closure (Or.inr ⟨j, m, 0, by simp⟩)
     have hcl' : c + l ∈ MT Λ := AddSubgroup.subset_closure
       (Or.inl (AddSubgroup.mem_sup.mpr ⟨l, hl, c, hc, add_comm l c⟩))
     have hsum := (MT Λ).add_mem hx hcl'
     clear h1 hcl
     induction e with
     | zero => simpa using hsum
     | succ e ih => rw [pow_succ', mul_smul]; exact Qnh Λ hΛ _ ih
 | zero => simp [AddSubgroup.zero_mem]
 | add g h _ _ hg hh => rw [map_add]; exact (MT Λ).add_mem hg hh
 | neg g _ hg => rw [map_neg]; exact (MT Λ).neg_mem hg
lemma Qk2 (i : Fin 2) (m d : ℕ) : xm i m - (3 : Z5) ^ d • xm i (m + d) ∈ L Λ := by
 induction d with
 | zero => simp [AddSubgroup.zero_mem]
 | succ d ih =>
   have t := Qoz Λ i (m + d)
   have e : xm i m - (3 : Z5) ^ (d + 1) • xm i (m + (d + 1))
       = (xm i m - (3 : Z5) ^ d • xm i (m + d))
         - (3 : Z5) ^ d • ((3 : Z5) • xm i (m + d + 1) - xm i (m + d)) := by
     rw [smul_sub, smul_smul, <- pow_succ, show m + (d + 1) = m + d + 1 by ring]; abel
   rw [e]
   refine (L Λ).sub_mem ih ?_
   have h3 : ∀ (k : ℕ) {l : Fn}, l ∈ L Λ -> (3 : Z5) ^ k • l ∈ L Λ := by
     intro k l hl
     have : (3 : Z5) ^ k • l = (3 ^ k : ℕ) • l := by
       rw [<- Nat.cast_smul_eq_nsmul Z5]; push_cast; rfl
     rw [this]; exact (L Λ).nsmul_mem hl _
   exact h3 d t
lemma Qs1 {r : Z5} (hr : r ∈ Λ) {l : Fn} (hl : l ∈ L Λ) : r • l ∈ L Λ := by
 obtain ⟨ℓ, G₁, G₂, h1, h2, hgx⟩ := hl
 refine ⟨ℓ, fun j => r * G₁ j, fun j => r * G₂ j,
   ⟨fun j => by simp only; rw [h1.1], fun j => Λ.mul_mem hr (h1.2 j)⟩,
   ⟨fun j => by simp only; rw [h2.1], fun j => Λ.mul_mem hr (h2.2 j)⟩, fun x => ?_⟩
 simp only [Pi.smul_apply, smul_eq_mul, hgx]; ring
lemma Qdo (i : Fin 2) {r : Z5} (hr : r ∈ Λ) {N N' : ℕ} (h : N ≤ N') :
   r • xm i N - (r * 3 ^ (N' - N)) • xm i N' ∈ L Λ := by
 have := Qs1 Λ hr (Qk2 Λ i N (N' - N))
 rw [Nat.add_sub_cancel' h, smul_sub, smul_smul] at this
 exact this
lemma Qmk (hΛ : half ∈ Λ) : ∀ g ∈ MT Λ, ∃ (N : ℕ) (r₀ r₁ : Z5), r₀ ∈ Λ ∧ r₁ ∈ Λ ∧
   g - r₀ • xm 0 N - r₁ • xm 1 N ∈ ZT Λ := by
 have hLZ : L Λ ≤ ZT Λ := le_sup_left
 intro g hg
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   rcases hg with hg | ⟨j, m, e, rfl⟩
   . exact ⟨0, 0, 0, Λ.zero_mem, Λ.zero_mem, by simpa using hg⟩
   . have he : half ^ e ∈ Λ := Λ.pow_mem hΛ e
     fin_cases j
     . exact ⟨m, half ^ e, 0, he, Λ.zero_mem, by simp [AddSubgroup.zero_mem]⟩
     . exact ⟨m, 0, half ^ e, Λ.zero_mem, he, by simp [AddSubgroup.zero_mem]⟩
 | zero => exact ⟨0, 0, 0, Λ.zero_mem, Λ.zero_mem, by simp [AddSubgroup.zero_mem]⟩
 | add g h _ _ hg hh =>
   obtain ⟨N, r₀, r₁, h0, h1, hz⟩ := hg
   obtain ⟨N', s₀, s₁, k0, k1, hz'⟩ := hh
   set P := max N N'
   have a0 := Qdo Λ 0 h0 (le_max_left N N')
   have a1 := Qdo Λ 1 h1 (le_max_left N N')
   have b0 := Qdo Λ 0 k0 (le_max_right N N')
   have b1 := Qdo Λ 1 k1 (le_max_right N N')
   have p3 : ∀ k : ℕ, (3 : Z5) ^ k ∈ Λ := fun k => Λ.pow_mem (natCast_mem Λ 3) k
   refine ⟨P, r₀ * 3 ^ (P - N) + s₀ * 3 ^ (P - N'), r₁ * 3 ^ (P - N) + s₁ * 3 ^ (P - N'),
     Λ.add_mem (Λ.mul_mem h0 (p3 _)) (Λ.mul_mem k0 (p3 _)),
     Λ.add_mem (Λ.mul_mem h1 (p3 _)) (Λ.mul_mem k1 (p3 _)), ?_⟩
   have e : g + h - (r₀ * 3 ^ (P - N) + s₀ * 3 ^ (P - N')) • xm 0 P
       - (r₁ * 3 ^ (P - N) + s₁ * 3 ^ (P - N')) • xm 1 P
       = (g - r₀ • xm 0 N - r₁ • xm 1 N) + (h - s₀ • xm 0 N' - s₁ • xm 1 N')
         + ((r₀ • xm 0 N - (r₀ * 3 ^ (P - N)) • xm 0 P) + (r₁ • xm 1 N - (r₁ * 3 ^ (P - N)) • xm 1 P)
         + (s₀ • xm 0 N' - (s₀ * 3 ^ (P - N')) • xm 0 P) + (s₁ • xm 1 N' - (s₁ * 3 ^ (P - N')) • xm 1 P)) := by
     simp only [add_smul]; abel
   rw [e]
   exact (ZT Λ).add_mem ((ZT Λ).add_mem hz hz') (hLZ ((L Λ).add_mem ((L Λ).add_mem
     ((L Λ).add_mem a0 a1) b0) b1))
 | neg g _ hg =>
   obtain ⟨N, r₀, r₁, h0, h1, hz⟩ := hg
   refine ⟨N, -r₀, -r₁, Λ.neg_mem h0, Λ.neg_mem h1, ?_⟩
   have e : -g - (-r₀) • xm 0 N - (-r₁) • xm 1 N = -(g - r₀ • xm 0 N - r₁ • xm 1 N) := by
     simp only [neg_smul]; abel
   rw [e]; exact (ZT Λ).neg_mem hz
lemma Qd0 {z : Fn} (hz : z ∈ ZT Λ) (i : Fin 2) : slope i z = 0 := by
 obtain ⟨l, hl, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hz
 rw [map_add, Qje Λ hl, Qex hc, add_zero]
lemma Qdp (i : Fin 2) (r : Z5) (g : Fn) : slope i (r • g) = r * slope i g := by
 simp only [TemplateF.slope, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]; ring
lemma Qem (hΛ : half ∈ Λ) {g : Fn} (hg : g ∈ MT Λ)
   (h0 : slope 0 g = 0) (h1 : slope 1 g = 0) : g ∈ ZT Λ := by
 obtain ⟨N, r₀, r₁, -, -, hz⟩ := Qmk Λ hΛ g hg
 have s0 := Qd0 Λ hz 0
 have s1 := Qd0 Λ hz 1
 have e0 : slope 0 (xm 0 N) = inv3 ^ N := by rw [Qba]; simp
 have e1 : slope 1 (xm 1 N) = inv3 ^ N := by rw [Qba]; simp
 have e01 : slope 0 (xm 1 N) = 0 := by rw [Qba]; simp
 have e10 : slope 1 (xm 0 N) = 0 := by rw [Qba]; simp
 rw [map_sub, map_sub, Qdp, Qdp, h0, e0, e01] at s0
 rw [map_sub, map_sub, Qdp, Qdp, h1, e1, e10] at s1
 have u : ∀ r : Z5, r * inv3 ^ N = 0 -> r = 0 := by
   intro r hr
   have := congrArg (· * (3 : Z5) ^ N) hr
   simp only [zero_mul] at this
   rwa [mul_assoc, Qf, mul_one] at this
 have hr0 : r₀ = 0 := u r₀ (by linear_combination -s0)
 have hr1 : r₁ = 0 := u r₁ (by linear_combination -s1)
 rw [hr0, hr1] at hz
 simpa using hz
lemma rad_iff (hΛ : half ∈ Λ) (z : MT Λ) :
   (∀ y : MT Λ, Qkx (MT Λ) z y = 0) ↔ (z : Fn) ∈ ZT Λ := by
 constructor
 . intro h
   have x0 : xm 0 0 ∈ MT Λ := AddSubgroup.subset_closure (Or.inr ⟨0, 0, 0, by simp⟩)
   have x1 : xm 1 0 ∈ MT Λ := AddSubgroup.subset_closure (Or.inr ⟨1, 0, 0, by simp⟩)
   have a := h ⟨_, x1⟩
   have b := h ⟨_, x0⟩
   simp only [Qkx, Qba] at a b
   simp at a b
   exact Qem Λ hΛ z.2 a b
 . intro hz y
   simp [Qkx, Qd0 Λ hz]
end TemplateM
namespace S1Red
open TemplateF BaerF Assembly
variable {B : Type} [AddCommGroup B] [Module Z5 B]
 (M : AddSubgroup B) (π0 π1 : B →ₗ[Z5] Z5) (one : B)
 (hhalf : ∀ g ∈ M, half • g ∈ M)
 (hconst : ∀ c : Z5, IsRat c -> c • one ∈ M)
 (hπone0 : π0 one = 0) (hπone1 : π1 one = 0)
 (hrat : ∀ g ∈ M, IsRat (π0 g) ∧ IsRat (π1 g))
def det (g h : B) : Z5 := π0 g * π1 h - π1 g * π0 h
include hconst hrat in
lemma Qrq (g h : M) : det π0 π1 (g : B) h • one ∈ M := by
 apply hconst
 obtain ⟨a0, a1⟩ := hrat _ g.2
 obtain ⟨b0, b1⟩ := hrat _ h.2
 exact Qo0 (Qda a0 b1) (Qda a1 b0)
def fHom (g : M) : M →+ M where
 toFun h := ⟨det π0 π1 (g : B) h • one, Qrq M π0 π1 one hconst hrat g h⟩
 map_zero' := by apply Subtype.ext; simp [det]
 map_add' h h' := by
   apply Subtype.ext
   simp only [det, AddSubgroup.coe_add, map_add, <- add_smul]; congr 1; ring
lemma Qcp (g h : M) :
   ((fHom M π0 π1 one hconst hrat g h : M) : B) = det π0 π1 (g : B) h • one := rfl
include hπone0 hπone1 in
lemma Qgm (c : Z5) (h : B) : det π0 π1 (c • one) h = 0 := by
 simp [det, hπone0, hπone1]
def baerB : Q9 M where
 f := { toFun := fun g => fHom M π0 π1 one hconst hrat g
        map_zero' := by ext h; simp [Qcp, det]
        map_add' := fun g g' => by
          ext h
          simp only [AddMonoidHom.add_apply, AddSubgroup.coe_add, Qcp, det, map_add, <- add_smul]
          congr 1; ring }
 h := { toFun := fun g => ⟨half • (g : B), hhalf _ g.2⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun g g' => by apply Subtype.ext; simp [smul_add] }
 alt := fun g => by ext; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Qcp, det]; simp [mul_comm]
 rad_h := fun x y z => by
   ext
   simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Qcp]
   rw [smul_smul, Qgm π0 π1 one hπone0 hπone1]; simp
 rad_f := fun x y z => by
   ext
   simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Qcp]
   rw [Qgm π0 π1 one hπone0 hπone1]; simp
 no2 := fun w hw => by
   apply Subtype.ext
   have := congrArg (fun v : M => (v : B)) hw
   simp only [AddSubgroup.coe_add, AddSubgroup.coe_zero] at this
   have h2 : (2 : Z5) • (w : B) = 0 := by rw [two_smul]; exact this
   have := congrArg (fun v : B => half • v) h2
   simp only [smul_smul, smul_zero] at this
   rwa [mul_comm, Q0, one_smul] at this
 half := fun x y => by
   ext
   simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_add]
   rw [<- add_smul, <- two_mul, Q0, one_smul]
def IsR (c : Z5) : Prop := ∃ (e : ℕ) (n : ℤ), c = half ^ e * n
def Zof : AddSubgroup B where
 carrier := {g | g ∈ M ∧ π0 g = 0 ∧ π1 g = 0}
 zero_mem' := ⟨M.zero_mem, by simp, by simp⟩
 add_mem' := by
   rintro a b ⟨ha, a0, a1⟩ ⟨hb, b0, b1⟩
   exact ⟨M.add_mem ha hb, by simp [a0, b0], by simp [a1, b1]⟩
 neg_mem' := by
   rintro a ⟨ha, a0, a1⟩
   exact ⟨M.neg_mem ha, by simp [a0], by simp [a1]⟩
def ell (x : Fin 2 -> ℕ -> B) (i : Fin 2) (m : ℕ) : B := (3 : Z5) • x i (m + 1) - x i m
structure Iface (x : Fin 2 -> ℕ -> B) (O : Subring (Module.End Z5 B))
   (ε : Module.End Z5 B -> Z5) : Prop where
 half_mem : ∀ g ∈ M, half • g ∈ M
 const_mem : ∀ c : Z5, IsRat c -> c • one ∈ M
 π0_one : π0 one = 0
 π1_one : π1 one = 0
 rat : ∀ g ∈ M, IsRat (π0 g) ∧ IsRat (π1 g)
 Qdb : ∀ c : Z5, c • one = 0 -> c = 0
 x_mem : ∀ i m, x i m ∈ M
 πx0 : ∀ i m, π0 (x i m) = if i = 0 then inv3 ^ m else 0
 πx1 : ∀ i m, π1 (x i m) = if i = 1 then inv3 ^ m else 0
 R : ∀ g ∈ M, ∃ s : ℕ, IsR (3 ^ s * π0 g) ∧ IsR (3 ^ s * π1 g)
 O_Z : ∀ o ∈ O, ∀ z ∈ Zof M π0 π1, o z ∈ Zof M π0 π1
 ε_one : ∀ o ∈ O, o one = ε o • one
 Qgp : ∀ φ : Zof M π0 π1 →+ Zof M π0 π1, ∃ o ∈ O, ∀ z, ((φ z : Zof M π0 π1) : B) = o z
 rigid : ∀ o ∈ O, ∀ (s : ℕ) (b : Fin 2 -> Fin 2 -> Z5), (∀ i j, IsR (b i j)) →
   ∀ y : Fin 2 -> ℕ -> B, (∀ i m, y i m ∈ Zof M π0 π1) →
   (∀ i m, (3 : Z5) • y i (m + 1) - y i m = o (ell x i m) - ∑ j, b i j • ell x j (m + s)) →
   ∀ i j, b i j = if i = j then 3 ^ s * ε o else 0
lemma Qml {c : Z5} (hc : IsR c) (k : ℤ) : IsR (c * k) := by
 obtain ⟨e, n, rfl⟩ := hc; exact ⟨e, n * k, by push_cast; ring⟩
lemma Qcq {c : Z5} (hc : IsR c) (k : ℕ) : IsR (3 ^ k * c) := by
 have := Qml hc (3 ^ k); rw [mul_comm]; push_cast at this; exact this
def Psi2 (a : ℚ × ℚ) : Prop := a.1 ∈ TemplateF.Psi ∧ a.2 ∈ TemplateF.Psi
lemma Qhq {a : ℚ × ℚ} (ha : Psi2 a) : Psi2 (-a) :=
 ⟨TemplateF.Psi.neg_mem ha.1, TemplateF.Psi.neg_mem ha.2⟩
lemma Qhr (n₀ n₁ : ℤ) : Psi2 ((n₀ : ℚ), (n₁ : ℚ)) :=
 ⟨⟨0, n₀, by simp⟩, ⟨0, n₁, by simp⟩⟩
lemma Qqg {a b : ℚ × ℚ} (ha : Psi2 a) (hb : Psi2 b) : Psi2 (a + b) :=
 ⟨TemplateF.Psi.add_mem ha.1 hb.1, TemplateF.Psi.add_mem ha.2 hb.2⟩
lemma Qdq {a : ℚ × ℚ} (ha : Psi2 a) (n : ℕ) : Psi2 (n • a) :=
 ⟨by simpa using TemplateF.Psi.nsmul_mem ha.1 n, by simpa using TemplateF.Psi.nsmul_mem ha.2 n⟩
lemma Qk3 {q : ℚ} (hq : q ∈ TemplateF.Psi) {n : ℕ} (hn : 1 ≤ n) :
   ∃ r ∈ TemplateF.Psi, ∃ N : ℤ, (n : ℚ) * r = q + N := by
 obtain ⟨k, A, hA⟩ := hq
 obtain ⟨e, m, hm5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 5 (by norm_num)
 have hcop : IsCoprime (m : ℤ) ((5 : ℤ) ^ k) := by
   apply IsCoprime.pow_right
   rw [Int.isCoprime_iff_gcd_eq_one]
   have : Nat.Coprime m 5 := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm5))
   simpa [Int.gcd] using this
 obtain ⟨u, v, huv⟩ := hcop
 refine ⟨(A * u : ℤ) / 5 ^ (k + e), ⟨k + e, A * u, by field_simp⟩, -(A * v), ?_⟩
 have hq' : q = A / 5 ^ k := by rw [<- hA]; field_simp
 rw [hq']
 have huvQ : (u : ℚ) * m + v * 5 ^ k = 1 := by exact_mod_cast huv
 push_cast
 field_simp
 rw [pow_add]
 linear_combination (A : ℚ) * (5 : ℚ) ^ k * (5 : ℚ) ^ e * huvQ
section Proof
variable {M π0 π1 one} {x : Fin 2 -> ℕ -> B} {O : Subring (Module.End Z5 B)}
 {ε : Module.End Z5 B -> Z5} (I : Iface M π0 π1 one x O ε)
include I
abbrev DI : Q9 M := baerB M π0 π1 one I.half_mem I.const_mem I.π0_one I.π1_one I.rat
lemma f_coe (g h : M) : (((DI I).f g h : M) : B) = det π0 π1 (g : B) h • one := rfl
lemma rad_iff (g : M) : (∀ h : M, (DI I).f g h = 0) ↔ (g : B) ∈ Zof M π0 π1 := by
 constructor
 . intro H
   have a := congrArg (fun v : M => (v : B)) (H ⟨x 1 0, I.x_mem 1 0⟩)
   have b := congrArg (fun v : M => (v : B)) (H ⟨x 0 0, I.x_mem 0 0⟩)
   simp only [f_coe, det, AddSubgroup.coe_zero, I.πx0, I.πx1] at a b
   simp at a b
   refine ⟨g.2, I.Qdb _ (by simpa using a), ?_⟩
   have := I.Qdb _ b
   simpa using this
 . rintro ⟨-, h0, h1⟩ h
   apply Subtype.ext
   simp [f_coe, det, h0, h1]
lemma mapsZ {α : AddAut M} (hα : α ∈ autMf (DI I)) (g : M) (hg : (g : B) ∈ Zof M π0 π1) :
   ((α g : M) : B) ∈ Zof M π0 π1 := by
 rw [<- rad_iff I]
 intro h
 have := hα g (α.symm h)
 rw [AddEquiv.apply_symm_apply] at this
 rw [this, (rad_iff I g).mpr hg, map_zero]
lemma Qqh (α : AddAut M) (v : M) :
   ((α ⟨half • (v : B), I.half_mem _ v.2⟩ : M) : B) = half • ((α v : M) : B) := by
 set w : M := ⟨half • (v : B), I.half_mem _ v.2⟩
 have h2 : (2 : ℕ) • w = v := by
   apply Subtype.ext
   simp only [w, AddSubgroup.coe_nsmul]
   rw [<- Nat.cast_smul_eq_nsmul Z5, smul_smul]; norm_num [Q0]
 have := congrArg (fun u : M => ((α u : M) : B)) h2
 simp only [map_nsmul, AddSubgroup.coe_nsmul] at this
 rw [<- this, <- Nat.cast_smul_eq_nsmul Z5, smul_smul]
 norm_num [mul_comm half 2, Q0]
lemma Qr (e : ℕ) {g : B} (hg : g ∈ M) : half ^ e • g ∈ M := by
 induction e with
 | zero => simpa using hg
 | succ e ih => rw [pow_succ', mul_smul]; exact I.half_mem _ ih
lemma R_mem {c : Z5} (hc : IsR c) {g : B} (hg : g ∈ M) : c • g ∈ M := by
 obtain ⟨e, n, rfl⟩ := hc
 rw [mul_smul, Int.cast_smul_eq_zsmul]
 exact Qr I e (M.zsmul_mem hg n)
lemma map_R (α : AddAut M) {c : Z5} (hc : IsR c) (v : M) :
   ((α ⟨c • (v : B), R_mem I hc v.2⟩ : M) : B) = c • ((α v : M) : B) := by
 obtain ⟨e, n, rfl⟩ := hc
 have hn : ((α ⟨(n : Z5) • (v : B), by rw [Int.cast_smul_eq_zsmul]; exact M.zsmul_mem v.2 n⟩ : M) : B)
     = (n : Z5) • ((α v : M) : B) := by
   have e1 : (⟨(n : Z5) • (v : B), by rw [Int.cast_smul_eq_zsmul]; exact M.zsmul_mem v.2 n⟩ : M) = n • v := by
     apply Subtype.ext; simp [Int.cast_smul_eq_zsmul]
   rw [e1, map_zsmul, AddSubgroup.coe_zsmul, Int.cast_smul_eq_zsmul]
 set w : M := ⟨(n : Z5) • (v : B), by rw [Int.cast_smul_eq_zsmul]; exact M.zsmul_mem v.2 n⟩
 have hh : ∀ k : ℕ, ((α ⟨half ^ k • (w : B), Qr I k w.2⟩ : M) : B) = half ^ k • ((α w : M) : B) := by
   intro k
   induction k with
   | zero => simp
   | succ k ih =>
     have e2 : (⟨half ^ (k + 1) • (w : B), Qr I (k + 1) w.2⟩ : M)
         = ⟨half • ((⟨half ^ k • (w : B), Qr I k w.2⟩ : M) : B),
             I.half_mem _ (Qr I k w.2)⟩ := by
       apply Subtype.ext; simp only; rw [pow_succ', mul_smul]
     rw [e2, Qqh I, ih, <- mul_smul, <- pow_succ']
 have e3 : (⟨(half ^ e * n) • (v : B), R_mem I ⟨e, n, rfl⟩ v.2⟩ : M)
     = ⟨half ^ e • (w : B), Qr I e w.2⟩ := by
   apply Subtype.ext; simp only [w]; rw [mul_smul]
 rw [e3, hh, hn, <- mul_smul]
lemma Qmm {α : AddAut M} (hα : α ∈ autMf (DI I)) (i : Fin 2) (m : ℕ) :
   π0 ((α ⟨x i m, I.x_mem i m⟩ : M) : B) = inv3 ^ m * π0 ((α ⟨x i 0, I.x_mem i 0⟩ : M) : B) ∧
   π1 ((α ⟨x i m, I.x_mem i m⟩ : M) : B) = inv3 ^ m * π1 ((α ⟨x i 0, I.x_mem i 0⟩ : M) : B) := by
 set u : M := (3 ^ m : ℕ) • (⟨x i m, I.x_mem i m⟩ : M) - ⟨x i 0, I.x_mem i 0⟩
 have hu : (u : B) ∈ Zof M π0 π1 := by
   refine ⟨u.2, ?_, ?_⟩ <;>
   . simp only [u, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, map_sub, map_nsmul, I.πx0, I.πx1]
     split_ifs <;> simp [nsmul_eq_mul, mul_comm, Qf]
 have hαu := mapsZ I hα u hu
 simp only [u, map_sub, map_nsmul, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul] at hαu
 obtain ⟨-, h0, h1⟩ := hαu
 simp only [map_sub, map_nsmul, nsmul_eq_mul, sub_eq_zero] at h0 h1
 push_cast at h0 h1
 constructor
 . rw [<- h0, <- mul_assoc, Qf, one_mul]
 . rw [<- h1, <- mul_assoc, Qf, one_mul]
lemma Qj7 : one ∈ Zof M π0 π1 :=
 ⟨by simpa using I.const_mem 1 ⟨1, by simp⟩, I.π0_one, I.π1_one⟩
lemma Qen (i : Fin 2) (m : ℕ) : ell x i m ∈ Zof M π0 π1 := by
 refine ⟨?_, ?_, ?_⟩
 . simp only [ell]
   have : (3 : Z5) • x i (m + 1) = (3 : ℕ) • x i (m + 1) := by
     rw [<- Nat.cast_smul_eq_nsmul Z5]; norm_num
   rw [this]; exact M.sub_mem (M.nsmul_mem (I.x_mem _ _) 3) (I.x_mem _ _)
 all_goals
   simp only [ell, map_sub, map_smul, smul_eq_mul, I.πx0, I.πx1]
   split_ifs
   . rw [pow_succ]; linear_combination inv3 ^ m * Qy
   . simp
lemma Qo3 (α : AddAut M) (i : Fin 2) (m : ℕ) :
   ((α ⟨ell x i m, (Qen I i m).1⟩ : M) : B)
     = (3 : Z5) • ((α ⟨x i (m + 1), I.x_mem i (m + 1)⟩ : M) : B) - ((α ⟨x i m, I.x_mem i m⟩ : M) : B) := by
 have e : (⟨ell x i m, (Qen I i m).1⟩ : M)
     = (3 : ℕ) • (⟨x i (m + 1), I.x_mem i (m + 1)⟩ : M) - ⟨x i m, I.x_mem i m⟩ := by
   apply Subtype.ext
   simp only [ell, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul]
   rw [<- Nat.cast_smul_eq_nsmul Z5]; norm_num
 rw [e, map_sub, map_nsmul, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, <- Nat.cast_smul_eq_nsmul Z5]
 norm_num
lemma Qjf (o : Module.End Z5 B) (ho : o ∈ O) (hε1 : ε o = 1)
   (hunit : ∃ o' ∈ O, ∀ z ∈ Zof M π0 π1, o' (o z) = z ∧ o (o' z) = z)
   (s : ℕ) (y : Fin 2 -> ℕ -> B) (hyZ : ∀ i m, y i m ∈ Zof M π0 π1)
   (hrel : ∀ i m, (3 : Z5) • y i (m + 1) - y i m = o (ell x i m) - (3 : Z5) ^ s • ell x i (m + s)) :
   ∃ θ ∈ autMf (DI I),
     (∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((θ z : M) : B) = o z) ∧
     (∀ g : M, π0 (θ g : B) = π0 g ∧ π1 (θ g : B) = π1 g) ∧
     (∀ i m, ((θ ⟨x i m, I.x_mem i m⟩ : M) : B) = (3 : Z5) ^ s • x i (m + s) + y i m) := by
 obtain ⟨o', ho', hoo'⟩ := hunit
 set E : Fin 2 -> B := fun i => o (x i 0) - (3 : Z5) ^ s • x i s - y i 0 with hE
 have h3 : inv3 * 3 = 1 := by rw [mul_comm]; exact Qy
 have hEm : ∀ i m, o (x i m) - (3 : Z5) ^ s • x i (m + s) - y i m = inv3 ^ m • E i := by
   intro i m
   induction m with
   | zero => simp [hE]
   | succ m ih =>
     have h := hrel i m
     simp only [ell, map_sub, map_smul] at h
     have key : (3 : Z5) • (o (x i (m + 1)) - (3 : Z5) ^ s • x i (m + 1 + s) - y i (m + 1))
         = o (x i m) - (3 : Z5) ^ s • x i (m + s) - y i m := by
       rw [show m + 1 + s = m + s + 1 by omega]
       linear_combination (norm := module) (-1 : Z5) • h
     have := congrArg (fun v : B => inv3 • v) key
     simp only [smul_smul, h3, one_smul] at this
     rw [this, ih, smul_smul, <- pow_succ']
 set θL : Module.End Z5 B := o - π0.smulRight (E 0) - π1.smulRight (E 1) with hθL
 have θL_apply : ∀ g, θL g = o g - π0 g • E 0 - π1 g • E 1 := fun g => by
   simp [hθL]
 have hdec : ∀ g ∈ M, ∃ (r : ℕ) (c0 c1 : Z5), IsR c0 ∧ IsR c1 ∧
     g - c0 • x 0 r - c1 • x 1 r ∈ Zof M π0 π1 ∧ π0 g = c0 * inv3 ^ r ∧ π1 g = c1 * inv3 ^ r := by
   intro g hg
   obtain ⟨r, h0, h1⟩ := I.R g hg
   have e0 : π0 g = 3 ^ r * π0 g * inv3 ^ r := by
     rw [mul_comm _ (inv3 ^ r), <- mul_assoc, Qf, one_mul]
   have e1 : π1 g = 3 ^ r * π1 g * inv3 ^ r := by
     rw [mul_comm _ (inv3 ^ r), <- mul_assoc, Qf, one_mul]
   refine ⟨r, _, _, h0, h1, ⟨M.sub_mem (M.sub_mem hg (R_mem I h0 (I.x_mem 0 r))) (R_mem I h1 (I.x_mem 1 r)),
     ?_, ?_⟩, e0, e1⟩
   . simp only [map_sub, map_smul, smul_eq_mul, I.πx0]
     simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, sub_zero]
     rw [<- e0, sub_self]
   . simp only [map_sub, map_smul, smul_eq_mul, I.πx1]
     simp only [Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, sub_zero]
     rw [<- e1]; ring
 have hform : ∀ z ∈ Zof M π0 π1, ∀ (r : ℕ) (c0 c1 : Z5),
     θL (z + c0 • x 0 r + c1 • x 1 r)
       = o z + c0 • ((3 : Z5) ^ s • x 0 (r + s) + y 0 r) + c1 • ((3 : Z5) ^ s • x 1 (r + s) + y 1 r) := by
   intro z hz r c0 c1
   have hx0 : o (x 0 r) = inv3 ^ r • E 0 + (3 : Z5) ^ s • x 0 (r + s) + y 0 r := by
     rw [<- hEm 0 r]; abel
   have hx1 : o (x 1 r) = inv3 ^ r • E 1 + (3 : Z5) ^ s • x 1 (r + s) + y 1 r := by
     rw [<- hEm 1 r]; abel
   rw [θL_apply]
   simp only [map_add, map_smul, smul_eq_mul, hz.2.1, hz.2.2, I.πx0, I.πx1, hx0, hx1]
   simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add, mul_one]
   module
 have hπform : ∀ z ∈ Zof M π0 π1, ∀ (r : ℕ) (c0 c1 : Z5),
     π0 (o z + c0 • ((3 : Z5) ^ s • x 0 (r + s) + y 0 r) + c1 • ((3 : Z5) ^ s • x 1 (r + s) + y 1 r))
       = c0 * inv3 ^ r ∧
     π1 (o z + c0 • ((3 : Z5) ^ s • x 0 (r + s) + y 0 r) + c1 • ((3 : Z5) ^ s • x 1 (r + s) + y 1 r))
       = c1 * inv3 ^ r := by
   intro z hz r c0 c1
   have hoz := I.O_Z o ho z hz
   have hs : (3 : Z5) ^ s * inv3 ^ (r + s) = inv3 ^ r := by
     rw [pow_add, mul_comm (inv3 ^ r), <- mul_assoc, mul_comm ((3 : Z5) ^ s), Qf, one_mul]
   constructor
   . simp only [map_add, map_smul, smul_eq_mul, hoz.2.1, (hyZ 0 r).2.1, (hyZ 1 r).2.1, I.πx0]
     simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero, zero_add, hs]
   . simp only [map_add, map_smul, smul_eq_mul, hoz.2.2, (hyZ 0 r).2.2, (hyZ 1 r).2.2, I.πx1]
     simp only [Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, add_zero, zero_add, hs]
 have hmemπ : ∀ g ∈ M, θL g ∈ M ∧ π0 (θL g) = π0 g ∧ π1 (θL g) = π1 g := by
   intro g hg
   obtain ⟨r, c0, c1, hc0, hc1, hz, e0, e1⟩ := hdec g hg
   have eg : g = (g - c0 • x 0 r - c1 • x 1 r) + c0 • x 0 r + c1 • x 1 r := by abel
   have hf := hform _ hz r c0 c1
   rw [<- eg] at hf
   rw [hf]
   obtain ⟨p0, p1⟩ := hπform _ hz r c0 c1
   refine ⟨?_, by rw [p0, <- e0], by rw [p1, <- e1]⟩
   have h3s : IsR ((3 : Z5) ^ s) := ⟨0, 3 ^ s, by simp⟩
   refine M.add_mem (M.add_mem (I.O_Z o ho _ hz).1 (R_mem I hc0 (M.add_mem (R_mem I h3s (I.x_mem 0 _))
     (hyZ 0 r).1))) (R_mem I hc1 (M.add_mem (R_mem I h3s (I.x_mem 1 _)) (hyZ 1 r).1))
 have hZ : ∀ z ∈ Zof M π0 π1, θL z = o z := by
   intro z hz; rw [θL_apply, hz.2.1, hz.2.2]; simp
 let θM : M →+ M :=
   { toFun := fun g => ⟨θL g, (hmemπ g g.2).1⟩
     map_zero' := by apply Subtype.ext; simp
     map_add' := fun g h => by apply Subtype.ext; simp }
 have hinj : Function.Injective θM := by
   rw [injective_iff_map_eq_zero]
   intro g hg
   have hg' : θL g = 0 := congrArg Subtype.val hg
   obtain ⟨-, p0, p1⟩ := hmemπ g g.2
   rw [hg', map_zero] at p0 p1
   have hgZ : (g : B) ∈ Zof M π0 π1 := ⟨g.2, p0.symm, p1.symm⟩
   rw [hZ _ hgZ] at hg'
   apply Subtype.ext
   rw [<- (hoo' _ hgZ).1, hg', map_zero]; rfl
 have hsurj : Function.Surjective θM := by
   intro h
   obtain ⟨r, c0, c1, hc0, hc1, -, e0, e1⟩ := hdec h h.2
   set g0 : B := c0 • x 0 r + c1 • x 1 r with hg0
   have hg0M : g0 ∈ M := M.add_mem (R_mem I hc0 (I.x_mem 0 r)) (R_mem I hc1 (I.x_mem 1 r))
   obtain ⟨hθg0, q0, q1⟩ := hmemπ g0 hg0M
   have hπg0 : π0 g0 = π0 h ∧ π1 g0 = π1 h := by
     simp only [hg0, map_add, map_smul, smul_eq_mul, I.πx0, I.πx1]
     simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add, mul_one]
     exact ⟨e0.symm, e1.symm⟩
   set z' : B := (h : B) - θL g0 with hz'
   have hz'Z : z' ∈ Zof M π0 π1 :=
     ⟨M.sub_mem h.2 hθg0, by rw [hz', map_sub, q0, hπg0.1, sub_self], by rw [hz', map_sub, q1, hπg0.2, sub_self]⟩
   have hz''Z := I.O_Z o' ho' z' hz'Z
   refine ⟨⟨g0 + o' z', M.add_mem hg0M hz''Z.1⟩, Subtype.ext ?_⟩
   show θL (g0 + o' z') = h
   rw [map_add, hZ _ hz''Z, (hoo' _ hz'Z).2, hz']; abel
 let θ : AddAut M := AddEquiv.ofBijective θM ⟨hinj, hsurj⟩
 have θ_apply : ∀ g : M, ((θ g : M) : B) = θL g := fun g => rfl
 refine ⟨θ, ?_, fun z hz => by rw [θ_apply, hZ _ hz], fun g => ?_, fun i m => ?_⟩
 . intro a b
   apply Subtype.ext
   rw [f_coe, θ_apply, θ_apply, θ_apply, f_coe]
   obtain ⟨-, a0, a1⟩ := hmemπ a a.2
   obtain ⟨-, b0, b1⟩ := hmemπ b b.2
   simp only [det, a0, a1, b0, b1]
   rw [map_smul, θL_apply, I.ε_one o ho, hε1, I.π0_one, I.π1_one]
   simp
 . obtain ⟨-, a0, a1⟩ := hmemπ g g.2
   exact ⟨by rw [θ_apply, a0], by rw [θ_apply, a1]⟩
 . rw [θ_apply, θL_apply]
   show o (x i m) - π0 (x i m) • E 0 - π1 (x i m) • E 1 = _
   rw [I.πx0, I.πx1]
   rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
   . simp only [if_true, show (0 : Fin 2) ≠ 1 by decide, if_false, zero_smul, sub_zero]
     rw [<- hEm 0 m]; abel
   . simp only [show (1 : Fin 2) ≠ 0 by decide, if_false, if_true, zero_smul, sub_zero]
     rw [<- hEm 1 m]; abel
lemma s1red (α : AddAut M) (hα : α ∈ autMf (DI I)) :
   ∃ o ∈ O, ε o = 1 ∧ ∃ θ ∈ autMf (DI I),
     (∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((θ z : M) : B) = o z) ∧
     (∀ g : M, π0 (θ g : B) = π0 g ∧ π1 (θ g : B) = π1 g) ∧
     ∃ t : Qc (DI I), (∀ z : M, (z : B) ∈ Zof M π0 π1 -> t.k z = 0) ∧ t.aut + θ = α := by
 classical
 let φ : Zof M π0 π1 →+ Zof M π0 π1 :=
   { toFun := fun z => ⟨α ⟨z, z.2.1⟩, mapsZ I hα ⟨z, z.2.1⟩ z.2⟩
     map_zero' := by apply Subtype.ext; simp
     map_add' := fun z w => by
       apply Subtype.ext
       have e : (⟨((z + w : Zof M π0 π1) : B), (z + w).2.1⟩ : M) = ⟨z, z.2.1⟩ + ⟨w, w.2.1⟩ :=
         Subtype.ext rfl
       simp only [e, map_add]; rfl }
 obtain ⟨o, ho, hoφ⟩ := I.Qgp φ
 have hαo : ∀ g : M, (g : B) ∈ Zof M π0 π1 -> ((α g : M) : B) = o g := by
   intro g hg; have := hoφ ⟨g, hg⟩; simpa [φ] using this
 set A0 : Fin 2 -> Z5 := fun i => π0 ((α ⟨x i 0, I.x_mem i 0⟩ : M) : B)
 set A1 : Fin 2 -> Z5 := fun i => π1 ((α ⟨x i 0, I.x_mem i 0⟩ : M) : B)
 have hsl := Qmm I hα
 obtain ⟨s0, hs0a, hs0b⟩ := I.R _ (α ⟨x 0 0, I.x_mem 0 0⟩).2
 obtain ⟨s1, hs1a, hs1b⟩ := I.R _ (α ⟨x 1 0, I.x_mem 1 0⟩).2
 set s := s0 + s1
 set b : Fin 2 -> Fin 2 -> Z5 := fun i j => 3 ^ s * (if j = 0 then A0 i else A1 i)
 have hbR : ∀ i j, IsR (b i j) := by
   intro i j
   have e0 : (3 : Z5) ^ s = 3 ^ s1 * 3 ^ s0 := by rw [<- pow_add, add_comm]
   have e1 : (3 : Z5) ^ s = 3 ^ s0 * 3 ^ s1 := by rw [<- pow_add]
   fin_cases i <;> fin_cases j <;> simp only [b, A0, A1, Fin.isValue, if_true, Fin.one_eq_zero_iff,
     one_ne_zero, if_false, OfNat.ofNat_ne_zero, zero_ne_one]
   . rw [e0, mul_assoc]; exact Qcq hs0a s1
   . rw [e0, mul_assoc]; exact Qcq hs0b s1
   . rw [e1, mul_assoc]; exact Qcq hs1a s0
   . rw [e1, mul_assoc]; exact Qcq hs1b s0
 set y : Fin 2 -> ℕ -> B := fun i m =>
   ((α ⟨x i m, I.x_mem i m⟩ : M) : B) - ∑ j, b i j • x j (m + s) with hy
 have hπsum0 : ∀ i m, π0 (∑ j, b i j • x j (m + s)) = b i 0 * inv3 ^ (m + s) := by
   intro i m; simp [map_sum, I.πx0, Fin.sum_univ_two]
 have hπsum1 : ∀ i m, π1 (∑ j, b i j • x j (m + s)) = b i 1 * inv3 ^ (m + s) := by
   intro i m; simp [map_sum, I.πx1, Fin.sum_univ_two]
 have h3s : (3 : Z5) ^ s * inv3 ^ s = 1 := by rw [mul_comm]; exact Qf s
 have hyZ : ∀ i m, y i m ∈ Zof M π0 π1 := by
   intro i m
   refine ⟨M.sub_mem (α _).2 (M.sum_mem fun j _ => R_mem I (hbR i j) (I.x_mem j (m + s))), ?_, ?_⟩
   . simp only [hy, map_sub, hπsum0, (hsl i m).1, b, if_true, A0]
     rw [pow_add]; linear_combination -(inv3 ^ m * π0 ((α ⟨x i 0, I.x_mem i 0⟩ : M) : B)) * h3s
   . simp only [hy, map_sub, hπsum1, (hsl i m).2, b, A1]
     simp only [Fin.isValue, one_ne_zero, if_false]
     rw [pow_add]; linear_combination -(inv3 ^ m * π1 ((α ⟨x i 0, I.x_mem i 0⟩ : M) : B)) * h3s
 have hrel : ∀ i m, (3 : Z5) • y i (m + 1) - y i m = o (ell x i m) - ∑ j, b i j • ell x j (m + s) := by
   intro i m
   have hl := hαo ⟨ell x i m, (Qen I i m).1⟩ (Qen I i m)
   rw [Qo3 I] at hl
   rw [<- hl]
   simp only [hy, ell, Fin.sum_univ_two, show m + 1 + s = m + s + 1 by ring]
   module
 have hb := I.rigid o ho s b hbR y hyZ hrel
 have h3ne : (3 : Z5) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
 have eA00 : A0 0 = ε o := mul_left_cancel₀ h3ne (by simpa [b] using hb 0 0)
 have eA11 : A1 1 = ε o := mul_left_cancel₀ h3ne (by simpa [b] using hb 1 1)
 have eA10 : A0 1 = 0 := by
   have := hb 1 0; simp [b] at this; tauto
 have eA01 : A1 0 = 0 := by
   have := hb 0 1; simp [b] at this; tauto
 have hone : one ∈ M := (Qj7 I).1
 have ef : (DI I).f ⟨x 0 0, I.x_mem 0 0⟩ ⟨x 1 0, I.x_mem 1 0⟩ = ⟨one, hone⟩ := by
   apply Subtype.ext; simp [f_coe, det, I.πx0, I.πx1]
 have hf := hα ⟨x 0 0, I.x_mem 0 0⟩ ⟨x 1 0, I.x_mem 1 0⟩
 rw [ef] at hf
 have hf' := congrArg (fun v : M => (v : B)) hf
 simp only [f_coe, det] at hf'
 rw [hαo ⟨one, hone⟩ (Qj7 I), I.ε_one o ho] at hf'
 change (A0 0 * A1 1 - A1 0 * A0 1) • one = ε o • one at hf'
 rw [eA00, eA11, eA10, eA01, mul_zero, sub_zero, <- sub_eq_zero, <- sub_smul] at hf'
 have hq := I.Qdb _ hf'
 have hε1 : ε o = 1 := by
   have : ε o * (ε o - 1) = 0 := by linear_combination hq
   rcases mul_eq_zero.mp this with h0 | h1
   . exfalso
     have hZ : ((α ⟨x 0 0, I.x_mem 0 0⟩ : M) : B) ∈ Zof M π0 π1 :=
       ⟨(α _).2, by rw [<- h0, <- eA00], by rw [<- eA01]⟩
     have hneg : -α ∈ autMf (DI I) := (autMf (DI I)).neg_mem hα
     have := (mapsZ I hneg _ hZ).2.1
     have e2 : ((-α) (α ⟨x 0 0, I.x_mem 0 0⟩) : M) = ⟨x 0 0, I.x_mem 0 0⟩ := α.symm_apply_apply _
     rw [e2] at this
     simp [I.πx0] at this
   . linear_combination h1
 have hrel' : ∀ i m, (3 : Z5) • y i (m + 1) - y i m = o (ell x i m) - (3 : Z5) ^ s • ell x i (m + s) := by
   intro i m
   rw [hrel i m]
   congr 1
   rw [Fin.sum_univ_two, hb, hb, hε1]
   fin_cases i <;> simp
 have hnegα : -α ∈ autMf (DI I) := (autMf (DI I)).neg_mem hα
 let φ' : Zof M π0 π1 →+ Zof M π0 π1 :=
   { toFun := fun z => ⟨(-α) ⟨z, z.2.1⟩, mapsZ I hnegα ⟨z, z.2.1⟩ z.2⟩
     map_zero' := by apply Subtype.ext; simp
     map_add' := fun z w => by
       apply Subtype.ext
       have e : (⟨((z + w : Zof M π0 π1) : B), (z + w).2.1⟩ : M) = ⟨z, z.2.1⟩ + ⟨w, w.2.1⟩ :=
         Subtype.ext rfl
       simp only [e, map_add]; rfl }
 obtain ⟨o', ho', ho'φ⟩ := I.Qgp φ'
 have hunit : ∃ o' ∈ O, ∀ z ∈ Zof M π0 π1, o' (o z) = z ∧ o (o' z) = z := by
   refine ⟨o', ho', fun z hz => ?_⟩
   have h1 : o z = ((α ⟨z, hz.1⟩ : M) : B) := (hαo ⟨z, hz.1⟩ hz).symm
   have hz1 : ((α ⟨z, hz.1⟩ : M) : B) ∈ Zof M π0 π1 := mapsZ I hα ⟨z, hz.1⟩ hz
   have h2 : o' z = (((-α) ⟨z, hz.1⟩ : M) : B) := by
     have := ho'φ ⟨z, hz⟩; simpa [φ'] using this.symm
   have hz2 : (((-α) ⟨z, hz.1⟩ : M) : B) ∈ Zof M π0 π1 := mapsZ I hnegα ⟨z, hz.1⟩ hz
   constructor
   . rw [h1]
     have := ho'φ ⟨_, hz1⟩
     simp only [φ'] at this
     rw [<- this]
     have e : ((-α) (α ⟨z, hz.1⟩) : M) = ⟨z, hz.1⟩ := α.symm_apply_apply _
     simp [e]
   . rw [h2]
     have := hαo _ hz2
     rw [<- this]
     have e : (α ((-α) ⟨z, hz.1⟩) : M) = ⟨z, hz.1⟩ := α.apply_symm_apply _
     simp [e]
 obtain ⟨θ, hθ, hθZ, hθπ, -⟩ := Qjf I o ho hε1 hunit s y hyZ hrel'
 have hαπ : ∀ g : M, π0 ((α g : M) : B) = π0 g ∧ π1 ((α g : M) : B) = π1 g := by
   intro g
   obtain ⟨s', hc0, hc1⟩ := I.R g g.2
   set c0 := 3 ^ s' * π0 (g : B)
   set c1 := 3 ^ s' * π1 (g : B)
   set w0 : M := ⟨c0 • ((⟨x 0 s', I.x_mem 0 s'⟩ : M) : B), R_mem I hc0 (I.x_mem 0 s')⟩
   set w1 : M := ⟨c1 • ((⟨x 1 s', I.x_mem 1 s'⟩ : M) : B), R_mem I hc1 (I.x_mem 1 s')⟩
   have hw0 := map_R I α hc0 ⟨x 0 s', I.x_mem 0 s'⟩
   have hw1 := map_R I α hc1 ⟨x 1 s', I.x_mem 1 s'⟩
   have hgw : ((g - (w0 + w1) : M) : B) ∈ Zof M π0 π1 := by
     refine ⟨(g - (w0 + w1)).2, ?_, ?_⟩ <;>
     . simp only [w0, w1, c0, c1, AddSubgroup.coe_sub, AddSubgroup.coe_add, map_sub, map_add,
         map_smul, smul_eq_mul, I.πx0, I.πx1]
       simp only [Fin.isValue, if_true, one_ne_zero, zero_ne_one, if_false, mul_zero, add_zero, zero_add]
       first
       | linear_combination (-(π0 (g : B))) * Qf s'
       | linear_combination (-(π1 (g : B))) * Qf s'
   have hz := mapsZ I hα _ hgw
   obtain ⟨-, z0, z1⟩ := hz
   rw [map_sub, map_add, AddSubgroup.coe_sub, AddSubgroup.coe_add, map_sub, map_add, hw0, hw1,
     map_smul, map_smul, smul_eq_mul, smul_eq_mul, (hsl 0 s').1, (hsl 1 s').1] at z0
   rw [map_sub, map_add, AddSubgroup.coe_sub, AddSubgroup.coe_add, map_sub, map_add, hw0, hw1,
     map_smul, map_smul, smul_eq_mul, smul_eq_mul, (hsl 0 s').2, (hsl 1 s').2] at z1
   change _ - (c0 * (inv3 ^ s' * A0 0) + c1 * (inv3 ^ s' * A0 1)) = 0 at z0
   change _ - (c0 * (inv3 ^ s' * A1 0) + c1 * (inv3 ^ s' * A1 1)) = 0 at z1
   rw [eA00, eA10, hε1] at z0
   rw [eA01, eA11, hε1] at z1
   constructor
   . linear_combination z0 + π0 (g : B) * Qf s'
   . linear_combination z1 + π1 (g : B) * Qf s'
 set β : AddAut M := θ.symm.trans α
 have hθsymmπ : ∀ g : M, π0 ((θ.symm g : M) : B) = π0 g ∧ π1 ((θ.symm g : M) : B) = π1 g := by
   intro g
   have := hθπ (θ.symm g)
   rw [AddEquiv.apply_symm_apply] at this
   exact ⟨this.1.symm, this.2.symm⟩
 have hβπ : ∀ g : M, π0 ((β g : M) : B) = π0 g ∧ π1 ((β g : M) : B) = π1 g := by
   intro g
   show π0 ((α (θ.symm g) : M) : B) = π0 g ∧ π1 ((α (θ.symm g) : M) : B) = π1 g
   rw [(hαπ _).1, (hαπ _).2, (hθsymmπ g).1, (hθsymmπ g).2]
   exact ⟨rfl, rfl⟩
 have hβZ : ∀ z : M, (z : B) ∈ Zof M π0 π1 -> β z = z := by
   intro z hz
   have hneg : -θ ∈ autMf (DI I) := (autMf (DI I)).neg_mem hθ
   have hz' : ((θ.symm z : M) : B) ∈ Zof M π0 π1 := mapsZ I hneg z hz
   apply Subtype.ext
   show ((α (θ.symm z) : M) : B) = z
   rw [hαo _ hz', <- hθZ _ hz', AddEquiv.apply_symm_apply]
 have hdisp : ∀ g : M, ((β g - g : M) : B) ∈ Zof M π0 π1 := by
   intro g
   refine ⟨(β g - g).2, ?_, ?_⟩
   . simp only [AddSubgroup.coe_sub, map_sub, (hβπ g).1, sub_self]
   . simp only [AddSubgroup.coe_sub, map_sub, (hβπ g).2, sub_self]
 obtain ⟨t, ht⟩ := Assembly.Qbu β
   (fun g h => (rad_iff I _).mpr (hdisp g) h)
   (fun g => hβZ _ (hdisp g))
   (fun g h => hβZ _ ((rad_iff I _).mp ((DI I).rad_f g h)))
 refine ⟨o, ho, hε1, θ, hθ, hθZ, hθπ, t, fun z hz => ?_, ?_⟩
 . have := Qc.Qh t z
   rw [ht, hβZ z hz] at this
   simpa using this.symm
 rw [ht]
 ext g
 show ((α (θ.symm (θ g)) : M) : B) = ((α g : M) : B)
 rw [AddEquiv.symm_apply_apply]
lemma Qb2 {α : AddAut M} (hα : α ∈ autMf (DI I)) :
   (∀ g : M, π0 ((α g : M) : B) = π0 g ∧ π1 ((α g : M) : B) = π1 g) ∧
   ∃ o ∈ O, ε o = 1 ∧ ∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((α z : M) : B) = o z := by
 obtain ⟨o, ho, hε, θ, -, hθZ, hθπ, t, htZ, hα'⟩ := s1red I α hα
 have hk : ∀ h : M, ((t.k h : M) : B) ∈ Zof M π0 π1 := fun h =>
   (rad_iff I _).mp (fun y => t.rad h y)
 constructor
 . intro g
   rw [<- hα']
   show π0 ((t.aut (θ g) : M) : B) = π0 g ∧ π1 ((t.aut (θ g) : M) : B) = π1 g
   rw [Qc.Qh, AddSubgroup.coe_add, map_add, map_add, (hk _).2.1, (hk _).2.2,
     add_zero, add_zero]
   exact hθπ g
 . refine ⟨o, ho, hε, fun z hz => ?_⟩
   rw [<- hα']
   show ((t.aut (θ z) : M) : B) = o z
   have hθz : ((θ z : M) : B) ∈ Zof M π0 π1 := by rw [hθZ z hz]; exact I.O_Z o ho z hz
   rw [Qc.Qh, htZ _ hθz, add_zero, hθZ z hz]
lemma Qbl {α α' : AddAut M} (hα : α ∈ autMf (DI I)) (hα' : α' ∈ autMf (DI I))
   (h : ∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((α z : M) : B) = α' z) :
   ∃ t : Qc (DI I), (∀ z : M, (z : B) ∈ Zof M π0 π1 -> t.k z = 0) ∧ t.aut + α' = α := by
 set β : AddAut M := α'.symm.trans α
 have hπ := (Qb2 I hα).1
 have hπ' := (Qb2 I hα').1
 have hβπ : ∀ g : M, π0 ((β g : M) : B) = π0 g ∧ π1 ((β g : M) : B) = π1 g := by
   intro g
   show π0 ((α (α'.symm g) : M) : B) = π0 g ∧ π1 ((α (α'.symm g) : M) : B) = π1 g
   have e := hπ' (α'.symm g)
   rw [AddEquiv.apply_symm_apply] at e
   rw [(hπ _).1, (hπ _).2, <- e.1, <- e.2]; exact ⟨rfl, rfl⟩
 have hβZ : ∀ z : M, (z : B) ∈ Zof M π0 π1 -> β z = z := by
   intro z hz
   have hz' : ((α'.symm z : M) : B) ∈ Zof M π0 π1 :=
     mapsZ I ((autMf (DI I)).neg_mem hα') z hz
   apply Subtype.ext
   show ((α (α'.symm z) : M) : B) = z
   rw [h _ hz', AddEquiv.apply_symm_apply]
 have hdisp : ∀ g : M, ((β g - g : M) : B) ∈ Zof M π0 π1 := by
   intro g
   refine ⟨(β g - g).2, ?_, ?_⟩
   . simp only [AddSubgroup.coe_sub, map_sub, (hβπ g).1, sub_self]
   . simp only [AddSubgroup.coe_sub, map_sub, (hβπ g).2, sub_self]
 obtain ⟨t, ht⟩ := Assembly.Qbu β
   (fun g y => (rad_iff I _).mpr (hdisp g) y)
   (fun g => hβZ _ (hdisp g))
   (fun g y => hβZ _ ((rad_iff I _).mp ((DI I).rad_f g y)))
 refine ⟨t, fun z hz => ?_, ?_⟩
 . have := Qc.Qh t z
   rw [ht, hβZ z hz] at this
   simpa using this.symm
 . rw [ht]; ext g
   show ((α (α'.symm (α' g)) : M) : B) = ((α g : M) : B)
   rw [AddEquiv.symm_apply_apply]
structure Qo4 (Dp : AddSubgroup Z5) (σ : ℚ × ℚ -> Module.End Z5 B)
   (ψ : ℚ × ℚ -> AddAut M) : Prop where
 Qd2 : ∀ d ∈ Dp, ∀ q : Z5, IsRat q -> q * d ∈ Dp
 Qd3 : ∀ n : ℤ, (n : Z5) ∈ Dp
 Qij : ∀ d ∈ Dp, d • one ∈ M
 Dp_int5 : ∀ d ∈ Dp, ∀ (a : ℚ) (k : ℕ), (d : Q5) = a -> (∃ n : ℤ, a * 5 ^ k = n) -> ∃ n : ℤ, a = n
 Qfc : ∀ d ∈ Dp, ∃ n : ℤ, ∃ d' ∈ Dp, d = n + 5 * d'
 Qfd : Cardinal.mk Dp = Cardinal.continuum
 O_count : Countable O
 twist_form : ∀ t : Qc (DI I), (∀ z : M, (z : B) ∈ Zof M π0 π1 -> t.k z = 0) →
   ∃ c₀ ∈ Dp, ∃ c₁ ∈ Dp, ∀ g : M, ((t.k g : M) : B) = (c₀ * π0 g + c₁ * π1 g) • one
 ψ_mem : ∀ a, Psi2 a -> ψ a ∈ autMf (DI I)
 ψ_Z : ∀ a, Psi2 a -> ∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((ψ a z : M) : B) = σ a z
 ψ_add : ∀ a b, Psi2 a -> Psi2 b -> ψ (a + b) = ψ a + ψ b
 ψ_int : ∀ (n₀ n₁ : ℤ) (g : M),
   ((ψ ((n₀ : ℚ), (n₁ : ℚ)) g : M) : B) = g - ((n₀ : Z5) * π0 g + (n₁ : Z5) * π1 g) • one
 σ_triv : ∀ a, Psi2 a -> (∀ z : M, (z : B) ∈ Zof M π0 π1 -> σ a z = z) -> ∃ n₀ n₁ : ℤ, a = ((n₀ : ℚ), (n₁ : ℚ))
 H : ∀ θ ∈ autMf (DI I), ∀ n : ℕ, 1 ≤ n →
   (∀ z : M, (z : B) ∈ Zof M π0 π1 -> (((n • θ) z : M) : B) = z) →
   ∃ a, Psi2 a ∧ ∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((θ z : M) : B) = σ a z
 div : ∀ θ ∈ autMf (DI I), ∀ n : ℕ, 1 ≤ n -> ∃ θ' ∈ autMf (DI I), ∃ a, Psi2 a ∧
   ∀ z : M, (z : B) ∈ Zof M π0 π1 -> (((n • θ') z : M) : B) = ((θ + ψ a) z : M)
 comm : ∀ θ ∈ autMf (DI I), ∀ θ' ∈ autMf (DI I), θ + θ' = θ' + θ
section UStruct
variable {Dp : AddSubgroup Z5} {σ : ℚ × ℚ -> Module.End Z5 B} {ψ : ℚ × ℚ -> AddAut M}
 (J : Qo4 I Dp σ ψ)
include J
lemma Qo5 {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) (g : M) :
   (c₀ * π0 g + c₁ * π1 g) • one ∈ M :=
 J.Qij _ (Dp.add_mem (by rw [mul_comm]; exact J.Qd2 _ h₀ _ (I.rat g g.2).1)
   (by rw [mul_comm]; exact J.Qd2 _ h₁ _ (I.rat g g.2).2))
def tw {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) : Qc (DI I) where
 k := { toFun := fun g => ⟨(c₀ * π0 g + c₁ * π1 g) • one, Qo5 I J h₀ h₁ g⟩
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun g h => by
          apply Subtype.ext
          simp only [AddSubgroup.coe_add, map_add, <- add_smul]; congr 1; ring }
 rad := fun g y => by
   apply Subtype.ext
   simp [f_coe, det, map_smul, I.π0_one, I.π1_one]
 sq := fun g => by
   apply Subtype.ext
   simp [map_smul, I.π0_one, I.π1_one]
 kf := fun g y => by
   apply Subtype.ext
   simp [f_coe, det, map_smul, I.π0_one, I.π1_one]
lemma tw_k {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) (g : M) :
   (((tw I J h₀ h₁).k g : M) : B) = (c₀ * π0 g + c₁ * π1 g) • one := rfl
lemma Qs2 {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) (z : M) (hz : (z : B) ∈ Zof M π0 π1) :
   (tw I J h₀ h₁).k z = 0 := by
 apply Subtype.ext; simp [tw_k, hz.2.1, hz.2.2]
lemma Qib {c₀ c₁ d₀ d₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) (k₀ : d₀ ∈ Dp) (k₁ : d₁ ∈ Dp) :
   (tw I J h₀ h₁).aut + (tw I J k₀ k₁).aut = (tw I J (Dp.add_mem h₀ k₀) (Dp.add_mem h₁ k₁)).aut := by
 apply Qc.Qrm
 . intro g; apply Subtype.ext; simp [tw_k, map_smul, I.π0_one, I.π1_one]
 . intro g; apply Subtype.ext
   simp only [tw_k, AddSubgroup.coe_add, <- add_smul]; congr 1; ring
lemma Qni : (tw I J (Dp.zero_mem) (Dp.zero_mem)).aut = 0 := by
 rw [Qc.Qcm]; intro g; apply Subtype.ext; simp [tw_k]
lemma Qc0 {c₀ c₁ d₀ d₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) (k₀ : d₀ ∈ Dp) (k₁ : d₁ ∈ Dp)
   (e₀ : c₀ = d₀) (e₁ : c₁ = d₁) : (tw I J h₀ h₁).aut = (tw I J k₀ k₁).aut := by
 subst e₀; subst e₁; rfl
lemma Qhs {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) (n : ℕ) :
   n • (tw I J h₀ h₁).aut = (tw I J (Dp.nsmul_mem h₀ n) (Dp.nsmul_mem h₁ n)).aut := by
 induction n with
 | zero => rw [zero_smul]; exact (Qc0 I J _ _ _ _ (by simp) (by simp)).trans (Qni I J) |>.symm
 | succ n ih =>
   rw [succ_nsmul, ih, Qib]
   exact Qc0 I J _ _ _ _ (by rw [succ_nsmul]) (by rw [succ_nsmul])
lemma Qn7 {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) (h : (tw I J h₀ h₁).aut = 0) :
   c₀ = 0 ∧ c₁ = 0 := by
 rw [Qc.Qcm] at h
 have a := congrArg (fun v : M => (v : B)) (h ⟨x 0 0, I.x_mem 0 0⟩)
 have b := congrArg (fun v : M => (v : B)) (h ⟨x 1 0, I.x_mem 1 0⟩)
 simp only [tw_k, I.πx0, I.πx1, AddSubgroup.coe_zero] at a b
 simp at a b
 exact ⟨I.Qdb _ a, I.Qdb _ b⟩
lemma Qeo {a : ℚ × ℚ} (ha : Psi2 a) (n : ℕ) : n • ψ a = ψ (n • a) := by
 induction n with
 | zero =>
   rw [zero_smul, zero_smul]
   ext g
   have := J.ψ_int 0 0 g
   simp only [Int.cast_zero, zero_mul, add_zero, zero_smul, sub_zero] at this
   rw [<- Prod.mk_zero_zero]
   exact this.symm
 | succ n ih =>
   rw [succ_nsmul, ih, <- J.ψ_add _ _ (Qdq ha n) ha, succ_nsmul]
lemma Qjg (n₀ n₁ : ℤ) :
   ψ ((n₀ : ℚ), (n₁ : ℚ)) = (tw I J (J.Qd3 (-n₀)) (J.Qd3 (-n₁))).aut := by
 ext g
 rw [J.ψ_int, Qc.Qh, AddSubgroup.coe_add, tw_k]
 push_cast
 rw [sub_eq_add_neg, <- neg_smul]; congr 2; ring
lemma Qk4 {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) : (tw I J h₀ h₁).aut ∈ autMf (DI I) :=
 (tw I J h₀ h₁).Qnf
lemma Qbv {a : ℚ × ℚ} (ha : Psi2 a) : ψ a ∈ autMf (DI I) := J.ψ_mem a ha
lemma Qb3 {α β : AddAut M} (hα : α ∈ autMf (DI I)) (hβ : β ∈ autMf (DI I)) (n : ℕ) :
   n • (α + β) = n • α + n • β :=
 AddCommute.add_nsmul (J.comm α hα β hβ) n
lemma Qs3 (e : ℕ) : ∀ {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp),
   ∃ β ∈ autMf (DI I), (5 ^ e) • β = (tw I J h₀ h₁).aut := by
 induction e with
 | zero => intro c₀ c₁ h₀ h₁; exact ⟨_, Qk4 I J h₀ h₁, by simp⟩
 | succ e ih =>
   intro c₀ c₁ h₀ h₁
   obtain ⟨N₀, d₀, hd₀, e₀⟩ := J.Qfc c₀ h₀
   obtain ⟨N₁, d₁, hd₁, e₁⟩ := J.Qfc c₁ h₁
   obtain ⟨β', hβ', hβ'e⟩ := ih hd₀ hd₁
   set b : ℚ × ℚ := (-(N₀ : ℚ) / 5 ^ (e + 1), -(N₁ : ℚ) / 5 ^ (e + 1))
   have hb : Psi2 b := ⟨⟨e + 1, -N₀, by simp only [b]; field_simp; push_cast; ring⟩,
     ⟨e + 1, -N₁, by simp only [b]; field_simp; push_cast; ring⟩⟩
   have hψb : (5 ^ (e + 1)) • ψ b = (tw I J (J.Qd3 N₀) (J.Qd3 N₁)).aut := by
     rw [Qeo I J hb]
     have : (5 ^ (e + 1)) • b = (((-N₀ : ℤ) : ℚ), ((-N₁ : ℤ) : ℚ)) := by
       simp only [b, Prod.smul_mk, nsmul_eq_mul]; push_cast; field_simp
     rw [this, Qjg I J]
     exact Qc0 I J _ _ _ _ (by simp) (by simp)
   refine ⟨ψ b + β', (autMf (DI I)).add_mem (Qbv I J hb) hβ', ?_⟩
   rw [Qb3 I J (Qbv I J hb) hβ', hψb, pow_succ', mul_nsmul', hβ'e,
     Qhs I J hd₀ hd₁, Qib]
   exact Qc0 I J _ _ _ _ (by rw [e₀, nsmul_eq_mul]; push_cast; ring)
     (by rw [e₁, nsmul_eq_mul]; push_cast; ring)
lemma K_div {n : ℕ} (hn : 1 ≤ n) {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) :
   ∃ β ∈ autMf (DI I), n • β = (tw I J h₀ h₁).aut := by
 obtain ⟨e, m, hm5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 5 (by norm_num)
 have hmnorm : ‖((m : ℕ) : Z5)‖ = 1 :=
   PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm5)
 set mi : Z5 := PadicInt.inv (m : Z5)
 have hmi : (m : Z5) * mi = 1 := PadicInt.mul_inv hmnorm
 have hmiR : IsRat mi := ⟨(m : ℚ)⁻¹, by
   have h := congrArg (fun z : Z5 => (z : Q5)) hmi
   simp only [PadicInt.coe_mul, PadicInt.coe_one, PadicInt.coe_natCast] at h
   push_cast; exact eq_inv_of_mul_eq_one_right h⟩
 have k₀ := J.Qd2 c₀ h₀ mi hmiR
 have k₁ := J.Qd2 c₁ h₁ mi hmiR
 obtain ⟨β, hβ, hβe⟩ := Qs3 I J e k₀ k₁
 refine ⟨β, hβ, ?_⟩
 rw [mul_comm, mul_nsmul', hβe, Qhs]
 exact Qc0 I J _ _ _ _ (by rw [nsmul_eq_mul, <- mul_assoc, hmi, one_mul])
   (by rw [nsmul_eq_mul, <- mul_assoc, hmi, one_mul])
lemma Qgn (t : Qc (DI I)) (htZ : ∀ z : M, (z : B) ∈ Zof M π0 π1 -> t.k z = 0) :
   ∃ c₀, ∃ h₀ : c₀ ∈ Dp, ∃ c₁, ∃ h₁ : c₁ ∈ Dp, t.aut = (tw I J h₀ h₁).aut := by
 obtain ⟨c₀, h₀, c₁, h₁, hc⟩ := J.twist_form t htZ
 refine ⟨c₀, h₀, c₁, h₁, ?_⟩
 ext g
 rw [Qc.Qh, Qc.Qh, AddSubgroup.coe_add, AddSubgroup.coe_add, hc, tw_k]
lemma Qqi : ψ 0 = 0 := by
 have := Qeo I J (a := 0) ⟨TemplateF.Psi.zero_mem, TemplateF.Psi.zero_mem⟩ 0
 rw [zero_smul, zero_smul] at this; exact this.symm
lemma Qo6 (n₀ n₁ : ℤ) (z : M) (hz : (z : B) ∈ Zof M π0 π1) :
   ψ ((n₀ : ℚ), (n₁ : ℚ)) z = z := by
 apply Subtype.ext; rw [J.ψ_int, hz.2.1, hz.2.2]; simp
lemma A_div {α : AddAut M} (hα : α ∈ autMf (DI I)) {n : ℕ} (hn : 1 ≤ n) :
   ∃ β ∈ autMf (DI I), n • β = α := by
 obtain ⟨θ', hθ', a, ha, hdiv⟩ := J.div α hα n hn
 obtain ⟨r₀, hr₀, N₀, hN₀⟩ := Qk3 (TemplateF.Psi.neg_mem ha.1) hn
 obtain ⟨r₁, hr₁, N₁, hN₁⟩ := Qk3 (TemplateF.Psi.neg_mem ha.2) hn
 set b : ℚ × ℚ := (r₀, r₁)
 have hb : Psi2 b := ⟨hr₀, hr₁⟩
 have hnb : n • b = -a + ((N₀ : ℚ), (N₁ : ℚ)) := by
   simp only [b, Prod.smul_mk, nsmul_eq_mul, hN₀, hN₁]; rfl
 set γ := θ' + ψ b
 have hγ : γ ∈ autMf (DI I) := (autMf (DI I)).add_mem hθ' (Qbv I J hb)
 have hnγ : n • γ = n • θ' + ψ (-a + ((N₀ : ℚ), (N₁ : ℚ))) := by
   rw [Qb3 I J hθ' (Qbv I J hb), Qeo I J hb, hnb]
 have hagree : ∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((α z : M) : B) = ((n • γ) z : M) := by
   intro z hz
   rw [hnγ, J.ψ_add _ _ (Qhq ha) (Qhr N₀ N₁)]
   show ((α z : M) : B) = (((n • θ') (ψ (-a) (ψ ((N₀ : ℚ), (N₁ : ℚ)) z))) : M)
   rw [Qo6 I J N₀ N₁ z hz]
   have hz' : ((ψ (-a) z : M) : B) ∈ Zof M π0 π1 := mapsZ I (Qbv I J (Qhq ha)) z hz
   rw [hdiv _ hz']
   show ((α z : M) : B) = ((α (ψ a (ψ (-a) z)) : M) : B)
   have e : ψ a (ψ (-a) z) = z := by
     have := J.ψ_add a (-a) ha (Qhq ha)
     rw [add_neg_cancel, Qqi I J] at this
     have h2 := congrArg (fun e : AddAut M => e z) this
     exact h2.symm
   rw [e]
 obtain ⟨t, htZ, ht⟩ := Qbl I hα ((autMf (DI I)).nsmul_mem hγ n) hagree
 obtain ⟨c₀, h₀, c₁, h₁, htc⟩ := Qgn I J t htZ
 obtain ⟨β₀, hβ₀, hβ₀e⟩ := K_div I J hn h₀ h₁
 refine ⟨β₀ + γ, (autMf (DI I)).add_mem hβ₀ hγ, ?_⟩
 rw [Qb3 I J hβ₀ hγ, hβ₀e, <- htc, ht]
lemma Qqj {c₀ c₁ : Z5} (h₀ : c₀ ∈ Dp) (h₁ : c₁ ∈ Dp) (z : M) (hz : (z : B) ∈ Zof M π0 π1) :
   (tw I J h₀ h₁).aut z = z := by
 rw [Qc.Qh, Qs2 I J h₀ h₁ z hz, add_zero]
lemma Qo7 {c : Z5} (hc : c ∈ Dp) {a : ℚ} (ha : a ∈ TemplateF.Psi) {n : ℕ} (hn : 1 ≤ n) {m : ℤ}
   (h1 : (n : Z5) * c = m) (h2 : (n : ℚ) * a = m) : ∃ N : ℤ, a = N ∧ c = N := by
 have hc' : ((c : Z5) : Q5) = a := by
   have e := congrArg (fun z : Z5 => (z : Q5)) h1
   simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast] at e
   have hn0 : (n : Q5) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
   have : (a : Q5) = (m : Q5) / n := by
     rw [eq_div_iff hn0, mul_comm]; exact_mod_cast h2
   rw [this, eq_div_iff hn0, mul_comm, e]
 obtain ⟨k, hk⟩ := ha
 obtain ⟨N, hN⟩ := J.Dp_int5 c hc a k hc' (by obtain ⟨z, hz⟩ := hk; exact ⟨z, by rw [mul_comm]; exact hz⟩)
 refine ⟨N, hN, ?_⟩
 apply Subtype.ext
 rw [hc', hN]; simp
lemma A_tf {α : AddAut M} (hα : α ∈ autMf (DI I)) {n : ℕ} (hn : 1 ≤ n) (h : n • α = 0) : α = 0 := by
 obtain ⟨a, ha, hαa⟩ := J.H α hα n hn (fun z _ => by rw [h]; rfl)
 obtain ⟨t, htZ, ht⟩ := Qbl I hα (Qbv I J ha)
   (fun z hz => by rw [hαa z hz, J.ψ_Z a ha z hz])
 obtain ⟨c₀, h₀, c₁, h₁, htc⟩ := Qgn I J t htZ
 rw [htc] at ht
 have hsum : (tw I J (Dp.nsmul_mem h₀ n) (Dp.nsmul_mem h₁ n)).aut + ψ (n • a) = 0 := by
   rw [<- Qhs I J h₀ h₁ n, <- Qeo I J ha, <- Qb3 I J (Qk4 I J h₀ h₁) (Qbv I J ha), ht, h]
 have hσ : ∀ z : M, (z : B) ∈ Zof M π0 π1 -> σ (n • a) z = z := by
   intro z hz
   rw [<- J.ψ_Z _ (Qdq ha n) z hz]
   have := congrArg (fun e : AddAut M => ((e z : M) : B)) hsum
   have hz' : ((ψ (n • a) z : M) : B) ∈ Zof M π0 π1 :=
     mapsZ I (Qbv I J (Qdq ha n)) z hz
   rw [AddAut.add_apply, Qqj I J _ _ _ hz'] at this
   exact this
 obtain ⟨m₀, m₁, hm⟩ := J.σ_triv _ (Qdq ha n) hσ
 rw [hm, Qjg I J, Qib] at hsum
 obtain ⟨e₀, e₁⟩ := Qn7 I J _ _ hsum
 have ha0 : (n : ℚ) * a.1 = m₀ := by
   have := congrArg Prod.fst hm; simpa [nsmul_eq_mul] using this
 have ha1 : (n : ℚ) * a.2 = m₁ := by
   have := congrArg Prod.snd hm; simpa [nsmul_eq_mul] using this
 obtain ⟨N₀, hN₀a, hN₀c⟩ := Qo7 I J h₀ ha.1 hn (by rw [nsmul_eq_mul] at e₀; push_cast at e₀; linear_combination e₀) ha0
 obtain ⟨N₁, hN₁a, hN₁c⟩ := Qo7 I J h₁ ha.2 hn (by rw [nsmul_eq_mul] at e₁; push_cast at e₁; linear_combination e₁) ha1
 have haN : a = ((N₀ : ℚ), (N₁ : ℚ)) := Prod.ext hN₀a hN₁a
 rw [<- ht, haN, Qjg I J, Qib]
 rw [show (0 : AddAut M) = (tw I J (Dp.zero_mem) (Dp.zero_mem)).aut from (Qni I J).symm]
 exact Qc0 I J _ _ _ _ (by rw [hN₀c]; push_cast; ring) (by rw [hN₁c]; push_cast; ring)
lemma Qs4 : Cardinal.mk (autMf (DI I)) = Cardinal.continuum := by
 classical
 apply le_antisymm
 ·
   have hL : ∀ o : O, ∃ θ : AddAut M, (∃ α ∈ autMf (DI I), ∀ z : M, (z : B) ∈ Zof M π0 π1 →
       ((α z : M) : B) = (o : Module.End Z5 B) z) →
       θ ∈ autMf (DI I) ∧ ∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((θ z : M) : B) = (o : Module.End Z5 B) z := by
     intro o
     by_cases h : ∃ α ∈ autMf (DI I), ∀ z : M, (z : B) ∈ Zof M π0 π1 →
         ((α z : M) : B) = (o : Module.End Z5 B) z
     . obtain ⟨α, hα, hαo⟩ := h; exact ⟨α, fun _ => ⟨hα, hαo⟩⟩
     . exact ⟨0, fun h' => absurd h' h⟩
   choose L hLspec using hL
   have key : ∀ α : autMf (DI I), ∃ o : O, ∃ c₀ : Dp, ∃ c₁ : Dp,
       (α : AddAut M) = (tw I J c₀.2 c₁.2).aut + L o := by
     intro α
     obtain ⟨-, o, ho, -, hαo⟩ := Qb2 I α.2
     obtain ⟨hLm, hLa⟩ := hLspec ⟨o, ho⟩ ⟨α, α.2, hαo⟩
     obtain ⟨t, htZ, ht⟩ := Qbl I α.2 hLm (fun z hz => by rw [hαo z hz, hLa z hz])
     obtain ⟨c₀, h₀, c₁, h₁, htc⟩ := Qgn I J t htZ
     exact ⟨⟨o, ho⟩, ⟨c₀, h₀⟩, ⟨c₁, h₁⟩, by rw [<- ht, htc]⟩
   choose fo fc₀ fc₁ hF using key
   have hinj : Function.Injective (fun α : autMf (DI I) => (fo α, fc₀ α, fc₁ α)) := by
     intro α α' h
     simp only [Prod.mk.injEq] at h
     obtain ⟨h1, h2, h3⟩ := h
     apply Subtype.ext
     rw [hF α, hF α', h1, h2, h3]
   have hO : Cardinal.mk O ≤ Cardinal.aleph0 := by
     haveI := J.O_count; exact Cardinal.mk_le_aleph0
   calc Cardinal.mk (autMf (DI I)) ≤ Cardinal.mk (O × Dp × Dp) := Cardinal.mk_le_of_injective hinj
     _ = Cardinal.mk O * (Cardinal.mk Dp * Cardinal.mk Dp) := by
         simp [Cardinal.mk_prod]
     _ ≤ Cardinal.aleph0 * (Cardinal.continuum * Cardinal.continuum) := by
         rw [J.Qfd]; exact mul_le_mul' hO le_rfl
     _ = Cardinal.continuum := by
         rw [Cardinal.continuum_mul_self, Cardinal.aleph0_mul_continuum]
 ·
   have hinj : Function.Injective (fun d : Dp =>
       (⟨(tw I J d.2 Dp.zero_mem).aut, Qk4 I J _ _⟩ : autMf (DI I))) := by
     intro d d' h
     have e := congrArg (fun α : autMf (DI I) => (((α : AddAut M) ⟨x 0 0, I.x_mem 0 0⟩ : M) : B)) h
     simp only [Qc.Qh, AddSubgroup.coe_add, tw_k, I.πx0, I.πx1] at e
     simp at e
     apply Subtype.ext
     have := I.Qdb (d - d') (by rw [sub_smul, e, sub_self])
     exact sub_eq_zero.mp this
   rw [<- J.Qfd]
   exact Cardinal.mk_le_of_injective hinj
lemma Qdr :
   ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* Multiplicative ℝ) := by
 refine Assembly.Qdh (DI I) (fun a b => Subtype.ext (J.comm a a.2 b b.2))
   (fun n a hn h => Subtype.ext ?_) (fun n a hn => ?_) (Qs4 I J)
 . have := congrArg Subtype.val h
   simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at this
   exact A_tf I J a.2 (by omega) this
 . obtain ⟨β, hβ, e⟩ := A_div I J a.2 (n := n) (by omega)
   exact ⟨⟨β, hβ⟩, Subtype.ext (by simpa using e)⟩
end UStruct
end Proof
end S1Red
namespace FinalT
open Template TemplateF TemplateM BaerF S1Red
lemma Qjh {a b : Z5} (ha : IsR a) (hb : IsR b) : IsR (a + b) := by
 obtain ⟨e, n, rfl⟩ := ha
 obtain ⟨e', n', rfl⟩ := hb
 refine ⟨e + e', n * 2 ^ e' + n' * 2 ^ e, ?_⟩
 have h2 : ∀ k : ℕ, half ^ k * (2 : Z5) ^ k = 1 := fun k => by
   rw [<- mul_pow, mul_comm, Q0, one_pow]
 push_cast
 linear_combination (-(half ^ e * (n : Z5))) * h2 e'
   + (-(half ^ e' * (n' : Z5))) * h2 e
lemma Qji {a : Z5} (ha : IsR a) : IsR (-a) := by
 obtain ⟨e, n, rfl⟩ := ha; exact ⟨e, -n, by push_cast; ring⟩
lemma Qd1 : IsR 0 := ⟨0, 0, by simp⟩
lemma Qfr {c : Z5} (hc : IsR c) (k : ℕ) : IsR (3 ^ k * c) := by
 obtain ⟨e, n, rfl⟩ := hc; exact ⟨e, 3 ^ k * n, by push_cast; ring⟩
variable (Λ : Subring Z5)
lemma MT_R : ∀ g ∈ MT Λ, ∃ s : ℕ, IsR (3 ^ s * slope 0 g) ∧ IsR (3 ^ s * slope 1 g) := by
 intro g hg
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   rcases hg with hg | ⟨j, m, e, rfl⟩
   . refine ⟨0, ?_, ?_⟩ <;> rw [Qd0 Λ hg, mul_zero] <;> exact Qd1
   . have hs : ∀ i, slope i (half ^ e • xm j m) = half ^ e * slope i (xm j m) := fun i => by
       simp only [TemplateF.slope, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]; ring
     refine ⟨m, ?_, ?_⟩ <;> rw [hs, Qba] <;> split_ifs
     all_goals first
       | (rw [mul_zero, mul_zero]; exact Qd1)
       | exact ⟨e, 1, by push_cast; linear_combination half ^ e * Qf m⟩
 | zero => exact ⟨0, by simpa using Qd1, by simpa using Qd1⟩
 | add g h _ _ hg hh =>
   obtain ⟨s, a0, a1⟩ := hg
   obtain ⟨t, b0, b1⟩ := hh
   refine ⟨s + t, ?_, ?_⟩
   . rw [map_add, mul_add]
     have := Qjh (Qfr a0 t) (Qfr b0 s)
     convert this using 1; ring
   . rw [map_add, mul_add]
     have := Qjh (Qfr a1 t) (Qfr b1 s)
     convert this using 1; ring
 | neg g _ hg =>
   obtain ⟨s, a0, a1⟩ := hg
   exact ⟨s, by rw [map_neg, mul_neg]; exact Qji a0, by rw [map_neg, mul_neg]; exact Qji a1⟩
structure ZHyp (Z : AddSubgroup Fn) : Prop where
 per : ∀ z ∈ Z, ∀ (i : Fin 2) (y : Pt2), z (y + Qb i) = z y
 half : ∀ z ∈ Z, half • z ∈ Z
 trans : ∀ (a : Pt2) (z : Fn), z ∈ Z -> Qe a z ∈ Z
 ZT_le : ZT Λ ≤ Z
variable {Λ} {Z : AddSubgroup Fn} (hZ : ZHyp Λ Z) (hΛ : half ∈ Λ)
include hZ
def one : Fn := fun _ => 1
omit hZ in
lemma Qdb (c : Z5) (h : c • one = 0) : c = 0 := by
 have := congrFun h 0; simpa [one] using this
omit hZ in
lemma Qmn (a : Pt2) (h : ∀ z ∈ ZT Λ, Qe a z = z) (i : Fin 2) : ∃ n : ℤ, coord i a = n := by
 classical
 obtain ⟨ℓ, A, hA⟩ := Qg i a
 let G : ℤ -> Z5 := fun j => if j % (5 ^ ℓ : ℤ) = 0 then 1 else 0
 have hG : Q2 Λ ℓ G := ⟨fun j => by simp only [G, Int.add_emod_right], fun j => by
   simp only [G]; split_ifs; exact Λ.one_mem; exact Λ.zero_mem⟩
 have h0 : Q2 Λ ℓ (fun _ => 0) := ⟨fun _ => rfl, fun _ => Λ.zero_mem⟩
 set z : Fn := fun x => G ⌊(5 : ℚ) ^ ℓ * coord i x⌋
 have hzL : z ∈ L Λ := by
   fin_cases i
   . exact ⟨ℓ, G, fun _ => 0, hG, h0, fun x => by simp [z]⟩
   . exact ⟨ℓ, fun _ => 0, G, h0, hG, fun x => by simp [z]⟩
 have hz := congrFun (h z (AddSubgroup.mem_sup_left hzL)) 0
 simp only [Qe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, z, Qgk, zero_sub] at hz
 have c0 : coord i (0 : Pt2) = 0 := by fin_cases i <;> simp [coord]
 have cn : coord i (-a) = -coord i a := by fin_cases i <;> simp [coord]
 rw [cn, mul_neg, hA, <- Int.cast_neg, Int.floor_intCast, c0, mul_zero, Int.floor_zero] at hz
 simp only [G, Int.zero_emod, if_true] at hz
 have hdvd : (5 : ℤ) ^ ℓ ∣ A := by
   by_contra hnd
   rw [if_neg (fun he => hnd (by
     have := Int.dvd_of_emod_eq_zero he; exact (dvd_neg.mp this)))] at hz
   exact zero_ne_one hz
 obtain ⟨q, rfl⟩ := hdvd
 refine ⟨q, ?_⟩
 have h5 : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
 have : (5 : ℚ) ^ ℓ * coord i a = (5 : ℚ) ^ ℓ * q := by rw [hA]; push_cast; ring
 exact mul_left_cancel₀ h5 this
end FinalT
namespace ConvO
open TemplateF TemplateM FinalT
def Qe8 (a : Pt2) : Module.End Z5 Fn where
 toFun g := Qe a g
 map_add' _ _ := map_add _ _ _
 map_smul' _ _ := rfl
def Qht : Multiplicative Pt2 →* Module.End Z5 Fn where
 toFun a := Qe8 (Multiplicative.toAdd a)
 map_one' := by ext g x; simp [Qe8, Qe]
 map_mul' a b := by ext g x; simp [Qe8, Qe, sub_sub, add_comm]
def conv : AddMonoidAlgebra Z5 Pt2 →ₐ[Z5] Module.End Z5 Fn :=
 AddMonoidAlgebra.lift Z5 (Module.End Z5 Fn) Pt2 Qht
def aug : AddMonoidAlgebra Z5 Pt2 →ₐ[Z5] Z5 :=
 AddMonoidAlgebra.lift Z5 Z5 Pt2 1
lemma Qmo (a : Pt2) (c : Z5) : conv (AddMonoidAlgebra.single a c) = c • Qe8 a := by
 simp [conv, AddMonoidAlgebra.lift_single, Qht]
lemma Qk5 (f : AddMonoidAlgebra Z5 Pt2) : conv f one = aug f • one := by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero => simp
 | add f g hf hg => simp [map_add, hf, hg, add_smul]
 | single a c =>
   simp [conv, aug, AddMonoidAlgebra.lift_single, Qht, Qe8, Qe, one]
   rfl
def Qs5 : Subring Z5 where
 carrier := {c | IsRat c}
 zero_mem' := ⟨0, by simp⟩
 one_mem' := ⟨1, by simp⟩
 add_mem' := by
   rintro a b ⟨q, hq⟩ ⟨r, hr⟩; exact ⟨q + r, by rw [PadicInt.coe_add, hq, hr]; push_cast; ring⟩
 mul_mem' := fun ha hb => BaerF.Qda ha hb
 neg_mem' := by
   rintro a ⟨q, hq⟩; exact ⟨-q, by rw [PadicInt.coe_neg, hq]; push_cast; ring⟩
variable (Λ : Subring Z5)
def incl : AddMonoidAlgebra Λ Pt2 →+* AddMonoidAlgebra Z5 Pt2 :=
 AddMonoidAlgebra.mapRingHom Pt2 Λ.subtype
def S : Subring (AddMonoidAlgebra Λ Pt2) :=
 Qs5.comap ((aug : AddMonoidAlgebra Z5 Pt2 →+* Z5).comp (incl Λ))
def O : Subring (Module.End Z5 Fn) :=
 (S Λ).map ((conv : AddMonoidAlgebra Z5 Pt2 →+* Module.End Z5 Fn).comp (incl Λ))
def ε (o : Module.End Z5 Fn) : Z5 := o one 0
lemma mem_O {o : Module.End Z5 Fn} : o ∈ O Λ ↔
   ∃ f : AddMonoidAlgebra Λ Pt2, IsRat (aug (incl Λ f)) ∧ conv (incl Λ f) = o := by
 simp only [O, S, Subring.mem_map, Subring.mem_comap, RingHom.coe_comp, Function.comp_apply]; rfl
lemma ε_one {o : Module.End Z5 Fn} (ho : o ∈ O Λ) : o one = ε o • one := by
 obtain ⟨f, -, rfl⟩ := (mem_O Λ).mp ho
 rw [Qk5]; simp [ε, Qk5, one]
end ConvO
namespace Corner
variable {p : ℕ} [hp : Fact p.Prime]
def PSep (p : ℕ) [Fact p.Prime] (B : Type) [AddCommGroup B] [Module ℤ_[p] B] : Prop :=
 ∀ b : B, (∀ k : ℕ, ∃ b' : B, b = ((p : ℤ_[p]) ^ k) • b') -> b = 0
def PPure (p : ℕ) [Fact p.Prime] {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
   (Z : AddSubgroup B) : Prop :=
 ∀ (k : ℕ) (b : B), ((p : ℤ_[p]) ^ k) • b ∈ Z -> b ∈ Z
variable {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
lemma Qhu (hsep : PSep p B) (Z : AddSubgroup B) (hZ : PPure p Z) (φ : Z →+ Z)
   (c : ℤ_[p]) (z : Z) (hcz : c • (z : B) ∈ Z) :
   ((φ ⟨c • (z : B), hcz⟩ : Z) : B) = c • ((φ z : Z) : B) := by
 rw [<- sub_eq_zero]
 apply hsep
 intro k
 obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (PadicInt.appr_spec k c)
 set n : ℕ := c.appr k with hn
 have hpw : ((p : ℤ_[p]) ^ k) • (d • (z : B)) = c • (z : B) - (n : ℤ_[p]) • (z : B) := by
   rw [smul_smul, mul_comm, hd, sub_smul]
 have hnz : (n : ℤ_[p]) • (z : B) ∈ Z := by
   rw [Nat.cast_smul_eq_nsmul]; exact Z.nsmul_mem z.2 n
 have hw : d • (z : B) ∈ Z := hZ k _ (by rw [hpw]; exact Z.sub_mem hcz hnz)
 set w : Z := ⟨d • (z : B), hw⟩
 have hdec : (⟨c • (z : B), hcz⟩ : Z) = n • z + (p ^ k : ℕ) • w := by
   apply Subtype.ext
   simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul]
   rw [<- Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ k), Nat.cast_pow, hpw, <- Nat.cast_smul_eq_nsmul ℤ_[p] n]
   abel
 refine ⟨((φ w : Z) : B) - d • ((φ z : Z) : B), ?_⟩
 rw [hdec, map_add, map_nsmul, map_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_nsmul,
   AddSubgroup.coe_nsmul, <- Nat.cast_smul_eq_nsmul ℤ_[p] n, <- Nat.cast_smul_eq_nsmul ℤ_[p] (p ^ k),
   Nat.cast_pow, smul_sub, smul_smul, mul_comm, hd, sub_smul]
 abel
section Degree
open MvPolynomial
lemma Qrr {F K ι : Type} [Field F] [CommRing K] [Algebra F K] [DecidableEq ι] {x : ι -> K}
   (hx : AlgebraicIndependent F x) (i : ι) (s : Finset ι) (a c : F) (b d : ι -> F)
   (h : x i * (algebraMap F K a + ∑ j ∈ s, algebraMap F K (b j) * x j)
     = algebraMap F K c + ∑ j ∈ s, algebraMap F K (d j) * x j) :
   (∀ j ∈ s, b j = 0) ∧ c = 0 ∧ ∀ j ∈ s, d j = if j = i then a else 0 := by
 set Q : MvPolynomial ι F := X i * (C a + ∑ j ∈ s, C (b j) * X j) - (C c + ∑ j ∈ s, C (d j) * X j)
   with hQdef
 have hQ : aeval x Q = 0 := by
   simp only [hQdef, map_sub, map_mul, map_add, map_sum, aeval_X, aeval_C]
   rw [h, sub_self]
 have hQ0 : Q = 0 :=
   (algebraicIndependent_iff_injective_aeval.1 hx) (by rw [hQ, map_zero])
 have hz' : ∀ j : ι, (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
   fun j => (Finsupp.single_ne_zero.mpr one_ne_zero).symm
 refine ⟨?_, ?_, ?_⟩
 rotate_left
 . have key := congrArg (coeff 0) hQ0
   simp only [hQdef, coeff_sub, coeff_add, coeff_X_mul', coeff_sum, coeff_C_mul, coeff_X', coeff_C,
     coeff_zero] at key
   simp [hz'] at key
   exact key
 . intro j hj
   have key := congrArg (coeff (Finsupp.single j 1)) hQ0
   simp only [hQdef, coeff_sub, coeff_add, coeff_X_mul', coeff_sum, coeff_C_mul, coeff_X', coeff_C,
     coeff_zero] at key
   by_cases hji : j = i
   . subst hji
     simp [hz', Finsupp.single_eq_single_iff, hj] at key
     simp [sub_eq_zero.mp key |>.symm]
   . simp [hz', Finsupp.single_eq_single_iff, hj, hji, Finsupp.single_apply, Ne.symm hji] at key
     simp [hji, key]
 intro j hj
 have key := congrArg (coeff (Finsupp.single i 1 + Finsupp.single j 1)) hQ0
 have hne : ∀ k : ι, Finsupp.single k 1 ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
   intro k hk
   have := congrArg (fun m : ι →₀ ℕ => m.sum fun _ e => e) hk
   simp [Finsupp.sum_add_index'] at this
 have hne0 : (0 : ι →₀ ℕ) ≠ Finsupp.single i 1 + Finsupp.single j 1 := by
   intro hk
   have := congrArg (fun m : ι →₀ ℕ => m.sum fun _ e => e) hk
   simp [Finsupp.sum_add_index'] at this
 simp only [hQdef, coeff_sub, coeff_add, coeff_X_mul', coeff_sum, coeff_C_mul, coeff_X', coeff_C,
   coeff_zero] at key
 have hz : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
 simp [hne, Finsupp.single_eq_single_iff, hj, hz, hne0] at key
 exact key
end Degree
section Abstract
open MvPolynomial
variable {X : Type}
lemma Qrs : PSep p (X -> ℤ_[p]) := by
 intro b hb
 funext t
 apply (PadicInt.ext_of_toZModPow).mp
 intro k
 obtain ⟨b', hb'⟩ := hb k
 have hmem : b t ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
   rw [PadicInt.ker_toZModPow, hb']
   exact Ideal.mem_span_singleton'.mpr ⟨b' t, by simp [mul_comm]⟩
 simpa using hmem
lemma Qcx {y : X -> ℤ_[p]} {k : ℕ} (h : ((p : ℤ_[p]) ^ k) • y = 0) : y = 0 :=
 (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
lemma Qbt {y y' : X -> ℤ_[p]} {k : ℕ}
   (h : ((p : ℤ_[p]) ^ k) • y = ((p : ℤ_[p]) ^ k) • y') : y = y' := by
 rw [<- sub_eq_zero]; apply Qcx (k := k); rw [smul_sub, h, sub_self]
def Lin1 {F K ι : Type} [Field F] [CommRing K] [Algebra F K] (x : ι -> K) (y : K) : Prop :=
 ∃ (a : F) (c : ι →₀ F), y = algebraMap F K a + c.sum (fun j b => algebraMap F K b * x j)
lemma Qg8 {F K ι : Type} [Field F] [CommRing K] [Algebra F K] [DecidableEq ι]
   {x : ι -> K} (hx : AlgebraicIndependent F x) (i : ι) {y : K}
   (hy : Lin1 (F := F) x y) (hxy : Lin1 (F := F) x (x i * y)) : ∃ a : F, y = algebraMap F K a := by
 obtain ⟨a, c, rfl⟩ := hy
 obtain ⟨c0, d, hd⟩ := hxy
 set s : Finset ι := c.support ∪ d.support with hs
 have hc : (c.sum fun j b => algebraMap F K b * x j) = ∑ j ∈ s, algebraMap F K (c j) * x j :=
   Finsupp.sum_of_support_subset c Finset.subset_union_left _ (fun j _ => by simp)
 have hd' : (d.sum fun j b => algebraMap F K b * x j) = ∑ j ∈ s, algebraMap F K (d j) * x j :=
   Finsupp.sum_of_support_subset d Finset.subset_union_right _ (fun j _ => by simp)
 rw [hc, hd'] at hd
 obtain ⟨hb, -, -⟩ := Qrr hx i s a c0 (fun j => c j) (fun j => d j) hd
 refine ⟨a, ?_⟩
 rw [hc, Finset.sum_eq_zero (fun j hj => by rw [hb j hj, map_zero, zero_mul]), add_zero]
def Indep (O : Subring (Module.End ℤ_[p] (X -> ℤ_[p]))) (e w : X -> ℤ_[p]) : Prop :=
 ∀ o ∈ O, ∀ o' ∈ O, o e = o' w -> o e = 0
def FVal (F : Type) [Field F] [Algebra F ℚ_[p]] (y : X -> ℤ_[p]) : Prop :=
 ∀ t, ∃ a : F, ((y t : ℤ_[p]) : ℚ_[p]) = algebraMap F ℚ_[p] a
lemma Qbb (O : Subring (Module.End ℤ_[p] (X -> ℤ_[p]))) {o : Module.End ℤ_[p] (X -> ℤ_[p])}
   (ho : o ∈ O) (k : ℕ) : ((p : ℤ_[p]) ^ k) • o ∈ O := by
 have : ((p : ℤ_[p]) ^ k) • o = (p ^ k : ℕ) • o := by
   rw [<- Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
 rw [this]
 exact O.nsmul_mem ho _
lemma glue (O : Subring (Module.End ℤ_[p] (X -> ℤ_[p]))) (f : (X -> ℤ_[p]) -> (X -> ℤ_[p]))
   {w e : X -> ℤ_[p]} (hadd : f (w + e) = f w + f e)
   (hann : ∀ o ∈ O, o e = 0 -> o w = 0) (hind : Indep O e w)
   {nw ne m : ℕ} {ow oe o' : Module.End ℤ_[p] (X -> ℤ_[p])} (how : ow ∈ O) (hoe : oe ∈ O) (ho' : o' ∈ O)
   (h3 : ((p : ℤ_[p]) ^ nw) • f w = ow w) (h1 : ((p : ℤ_[p]) ^ ne) • f e = oe e)
   (h2 : ((p : ℤ_[p]) ^ m) • f (w + e) = o' (w + e)) :
   ((p : ℤ_[p]) ^ ne) • f w = oe w := by
 rw [hadd, map_add] at h2
 set P : ℤ_[p] := (p : ℤ_[p])
 have hAmem : (P ^ nw) • ((P ^ m) • oe - (P ^ ne) • o') ∈ O :=
   Qbb O (O.sub_mem (Qbb O hoe m) (Qbb O ho' ne)) nw
 have hBmem : (P ^ (nw + ne)) • o' - (P ^ (ne + m)) • ow ∈ O :=
   O.sub_mem (Qbb O ho' _) (Qbb O how _)
 have hAB : ((P ^ nw) • ((P ^ m) • oe - (P ^ ne) • o')) e
     = ((P ^ (nw + ne)) • o' - (P ^ (ne + m)) • ow) w := by
   simp only [LinearMap.smul_apply, LinearMap.sub_apply]
   rw [<- h1, <- h3]
   linear_combination (norm := module) (P ^ (nw + ne)) • h2
 have hA0 := hind _ hAmem _ hBmem hAB
 have hA : ((P ^ nw) • ((P ^ m) • oe - (P ^ ne) • o')) w = 0 := hann _ hAmem hA0
 have hAw : (P ^ m) • oe w = (P ^ ne) • o' w := by
   have := hA
   simp only [LinearMap.smul_apply, LinearMap.sub_apply] at this
   exact sub_eq_zero.mp (Qcx this)
 have hBw : (P ^ (nw + ne)) • o' w = (P ^ (ne + m)) • ow w := by
   have := hAB.symm.trans hA0
   simp only [LinearMap.smul_apply, LinearMap.sub_apply] at this
   exact sub_eq_zero.mp this
 apply Qbt (k := m + nw)
 rw [<- h3] at hBw
 linear_combination (norm := module) -(P ^ nw) • hAw - hBw
variable (F ι : Type) [Field F] [Algebra F ℚ_[p]] [DecidableEq ι]
lemma Qgo (π : ι -> ℤ_[p]) (hπ : AlgebraicIndependent F (fun j => (π j : ℚ_[p])))
   (O : Subring (Module.End ℤ_[p] (X -> ℤ_[p])))
   (Z Z0 : AddSubgroup (X -> ℤ_[p])) (hsub : Z0 ≤ Z) (hpure : PPure p Z)
   (hval : ∀ y ∈ Z, ∀ t, Lin1 (F := F) (fun j => (π j : ℚ_[p])) ((y t : ℤ_[p]) : ℚ_[p]))
   (idx : (X -> ℤ_[p]) -> ι)
   (hcorner : ∀ w ∈ Z0, π (idx w) • w ∈ Z)
   (hH3 : ∀ w ∈ Z0, ∀ y : X -> ℤ_[p], FVal F y -> π (idx w) • y ∈ Z →
     ∃ n : ℕ, ∃ o ∈ O, ((p : ℤ_[p]) ^ n) • y = o w)
   (e0 : X -> ℤ_[p]) (he0 : e0 ∈ Z0) (hann0 : ∀ o ∈ O, o e0 = 0 -> ∀ w ∈ Z0, o w = 0)
   (hfree : ∀ w ∈ Z0, ∃ e ∈ Z0, (∀ o ∈ O, o e = 0 -> ∀ w ∈ Z0, o w = 0) ∧ Indep O e w ∧ Indep O e e0)
   (hgen : ∀ y ∈ Z, ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • y ∈ AddSubgroup.closure
     ((Z0 : Set (X -> ℤ_[p])) ∪ {v | v ∈ Z ∧ ∃ z ∈ Z0, ∃ j, v = π j • z}))
   (hsat : ∀ (n : ℕ), ∀ o ∈ O, (∀ y ∈ Z, ∃ y' ∈ Z, ((p : ℤ_[p]) ^ n) • y' = o y) →
     ∃ o' ∈ O, ∀ y ∈ Z, ((p : ℤ_[p]) ^ n) • o' y = o y)
   (φ : Z →+ Z) : ∃ o ∈ O, ∀ y : Z, ((φ y : Z) : X -> ℤ_[p]) = o y := by
 classical
 set P : ℤ_[p] := (p : ℤ_[p]) with hP
 let f : (X -> ℤ_[p]) -> (X -> ℤ_[p]) := fun v => if h : v ∈ Z then ((φ ⟨v, h⟩ : Z) : X -> ℤ_[p]) else 0
 have hf : ∀ v (hv : v ∈ Z), f v = ((φ ⟨v, hv⟩ : Z) : X -> ℤ_[p]) := by
   intro v hv; simp [f, hv]
 have hfZ : ∀ v ∈ Z, f v ∈ Z := by intro v hv; rw [hf v hv]; exact (φ _).2
 have hfadd : ∀ v ∈ Z, ∀ w ∈ Z, f (v + w) = f v + f w := by
   intro v hv w hw
   rw [hf _ (Z.add_mem hv hw), hf v hv, hf w hw, <- AddSubgroup.coe_add, <- map_add]
   rfl
 have hfneg : ∀ v ∈ Z, f (-v) = - f v := by
   intro v hv
   rw [hf _ (Z.neg_mem hv), hf v hv, <- AddSubgroup.coe_neg, <- map_neg]
   rfl
 have hfsmul : ∀ (c : ℤ_[p]) (v : X -> ℤ_[p]) (hv : v ∈ Z), c • v ∈ Z -> f (c • v) = c • f v := by
   intro c v hv hcv
   rw [hf _ hcv, hf v hv]
   exact Qhu Qrs Z hpure φ c ⟨v, hv⟩ hcv
 have hB : ∀ w ∈ Z0, ∃ n : ℕ, ∃ o ∈ O, (P ^ n) • f w = o w := by
   intro w hw
   have hwZ := hsub hw
   have hyZ := hfZ w hwZ
   have hπyZ : π (idx w) • f w ∈ Z := by
     rw [<- hfsmul _ w hwZ (hcorner w hw)]; exact hfZ _ (hcorner w hw)
   have hyF : FVal F (f w) := by
     intro t
     have h1 := hval _ hyZ t
     have h2 := hval _ hπyZ t
     simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul] at h2
     exact Qg8 hπ (idx w) h1 h2
   exact hH3 w hw (f w) hyF hπyZ
 choose! n o ho hno using hB
 have hall : ∀ w ∈ Z0, (P ^ n e0) • f w = o e0 w := by
   intro w hw
   obtain ⟨e, heZ0, hanne, hind, hind0⟩ := hfree w hw
   have g1 : (P ^ n e) • f w = o e w :=
     glue O f (hfadd w (hsub hw) e (hsub heZ0)) (fun o ho h => hanne o ho h w hw) hind (ho w hw) (ho e heZ0)
       (ho _ (Z0.add_mem hw heZ0)) (hno w hw) (hno e heZ0) (hno _ (Z0.add_mem hw heZ0))
   have g2 : (P ^ n e) • f e0 = o e e0 :=
     glue O f (hfadd e0 (hsub he0) e (hsub heZ0)) (fun o ho h => hanne o ho h e0 he0) hind0 (ho e0 he0) (ho e heZ0)
       (ho _ (Z0.add_mem he0 heZ0)) (hno e0 he0) (hno e heZ0) (hno _ (Z0.add_mem he0 heZ0))
   have g3 := hno e0 he0
   have hmem : (P ^ n e0) • o e - (P ^ n e) • o e0 ∈ O :=
     O.sub_mem (Qbb O (ho e heZ0) _) (Qbb O (ho e0 he0) _)
   have hz : ((P ^ n e0) • o e - (P ^ n e) • o e0) e0 = 0 := by
     simp only [LinearMap.smul_apply, LinearMap.sub_apply]
     rw [<- g2, <- g3]
     module
   have hEq := hann0 _ hmem hz w hw
   have hEqw : (P ^ n e0) • o e w = (P ^ n e) • o e0 w := by
     have := hEq
     simp only [LinearMap.smul_apply, LinearMap.sub_apply] at this
     exact sub_eq_zero.mp this
   apply Qbt (k := n e)
   rw [<- g1] at hEqw
   linear_combination (norm := module) hEqw
 have hcl : ∀ v ∈ AddSubgroup.closure
     ((Z0 : Set (X -> ℤ_[p])) ∪ {v | v ∈ Z ∧ ∃ z ∈ Z0, ∃ j, v = π j • z}),
     v ∈ Z ∧ (P ^ n e0) • f v = o e0 v := by
   intro v hv
   induction hv using AddSubgroup.closure_induction with
   | mem v hv =>
     rcases hv with hv | ⟨hvZ, z, hz, j, rfl⟩
     . exact ⟨hsub hv, hall v hv⟩
     . refine ⟨hvZ, ?_⟩
       rw [hfsmul _ z (hsub hz) hvZ, smul_comm, hall z hz, map_smul]
   | zero =>
     refine ⟨Z.zero_mem, ?_⟩
     have : f 0 = 0 := by
       rw [hf 0 Z.zero_mem]
       have : (⟨0, Z.zero_mem⟩ : Z) = 0 := rfl
       rw [this, map_zero]; rfl
     rw [this, smul_zero, map_zero]
   | add v w _ _ hv hw =>
     refine ⟨Z.add_mem hv.1 hw.1, ?_⟩
     rw [hfadd v hv.1 w hw.1, smul_add, hv.2, hw.2, map_add]
   | neg v _ hv =>
     refine ⟨Z.neg_mem hv.1, ?_⟩
     rw [hfneg v hv.1, smul_neg, hv.2, map_neg]
 have hD : ∀ y ∈ Z, (P ^ n e0) • f y = o e0 y := by
   intro y hy
   obtain ⟨k, hk⟩ := hgen y hy
   have h1 := (hcl _ hk).2
   rw [hfsmul _ y hy (hcl _ hk).1, map_smul, smul_comm] at h1
   exact Qbt h1
 obtain ⟨o', ho', ho'spec⟩ := hsat (n e0) (o e0) (ho e0 he0)
   (fun y hy => ⟨f y, hfZ y hy, hD y hy⟩)
 refine ⟨o', ho', fun y => ?_⟩
 have := (ho'spec y y.2).trans (hD y y.2).symm
 rw [<- hf y y.2]
 exact (Qbt this).symm
end Abstract
end Corner
namespace CornerConcrete
open MvPolynomial
variable {p : ℕ} [hp : Fact p.Prime] {X : Type}
lemma Qf9 (N : AddSubgroup (X -> ℤ_[p])) {n : X -> ℤ_[p]} (hn : n ∈ N) (l : ℕ) :
   ((p : ℤ_[p]) ^ l) • n ∈ N := by
 have : ((p : ℤ_[p]) ^ l) • n = (p ^ l : ℕ) • n := by
   rw [<- Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
 rw [this]; exact N.nsmul_mem hn _
def purif (N : AddSubgroup (X -> ℤ_[p])) : AddSubgroup (X -> ℤ_[p]) where
 carrier := {y | ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • y ∈ N}
 zero_mem' := ⟨0, by simp [N.zero_mem]⟩
 add_mem' := by
   rintro a b ⟨k, hk⟩ ⟨l, hl⟩
   refine ⟨k + l, ?_⟩
   have h1 : ((p : ℤ_[p]) ^ (k + l)) • a = ((p : ℤ_[p]) ^ l) • (((p : ℤ_[p]) ^ k) • a) := by
     rw [smul_smul, <- pow_add, add_comm]
   have h2 : ((p : ℤ_[p]) ^ (k + l)) • b = ((p : ℤ_[p]) ^ k) • (((p : ℤ_[p]) ^ l) • b) := by
     rw [smul_smul, <- pow_add]
   rw [smul_add, h1, h2]
   exact N.add_mem (Qf9 N hk l) (Qf9 N hl k)
 neg_mem' := by
   rintro a ⟨k, hk⟩
   exact ⟨k, by rw [smul_neg]; exact N.neg_mem hk⟩
lemma Qc1 (N : AddSubgroup (X -> ℤ_[p])) : N ≤ purif N :=
 fun y hy => ⟨0, by simpa using hy⟩
lemma Qic (N : AddSubgroup (X -> ℤ_[p])) (k : ℕ) (b : X -> ℤ_[p])
   (hb : ((p : ℤ_[p]) ^ k) • b ∈ purif N) : b ∈ purif N := by
 obtain ⟨l, hl⟩ := hb
 exact ⟨l + k, by rw [pow_add, mul_smul]; exact hl⟩
variable {ι : Type} (π : ι -> ℤ_[p]) (Z0 : AddSubgroup (X -> ℤ_[p])) (Gen : Set (ι × (X -> ℤ_[p])))
def genN : AddSubgroup (X -> ℤ_[p]) :=
 AddSubgroup.closure ((Z0 : Set (X -> ℤ_[p])) ∪ {v | ∃ g ∈ Gen, v = π g.1 • g.2})
def Qdc (j : ι) : AddSubgroup (X -> ℤ_[p]) := AddSubgroup.closure {z | (j, z) ∈ Gen}
def Exp (v : X -> ℤ_[p]) : Prop :=
 ∃ z0 ∈ Z0, ∃ c : ι →₀ (X -> ℤ_[p]), (∀ j, c j ∈ Qdc Gen j) ∧
   v = z0 + c.sum (fun j z => π j • z)
lemma Qfs [DecidableEq ι] {v : X -> ℤ_[p]} (hv : v ∈ genN π Z0 Gen) : Exp π Z0 Gen v := by
 induction hv using AddSubgroup.closure_induction with
 | mem v hv =>
   rcases hv with hv | ⟨g, hg, rfl⟩
   . exact ⟨v, hv, 0, fun j => by simpa using AddSubgroup.zero_mem _, by simp⟩
   . refine ⟨0, Z0.zero_mem, Finsupp.single g.1 g.2, fun j => ?_, ?_⟩
     . by_cases hj : g.1 = j
       . subst hj; simp only [Finsupp.single_eq_same]
         exact AddSubgroup.subset_closure hg
       . rw [Finsupp.single_apply, if_neg hj]; exact AddSubgroup.zero_mem _
     . simp [Finsupp.sum_single_index]
 | zero => exact ⟨0, Z0.zero_mem, 0, fun j => by simpa using AddSubgroup.zero_mem _, by simp⟩
 | add v w _ _ hv hw =>
   obtain ⟨z0, hz0, c, hc, rfl⟩ := hv
   obtain ⟨z0', hz0', c', hc', rfl⟩ := hw
   refine ⟨z0 + z0', Z0.add_mem hz0 hz0', c + c', fun j => ?_, ?_⟩
   . simpa using (Qdc Gen j).add_mem (hc j) (hc' j)
   . rw [Finsupp.sum_add_index' (by simp) (by intros; rw [smul_add])]
     abel
 | neg v _ hv =>
   obtain ⟨z0, hz0, c, hc, rfl⟩ := hv
   refine ⟨-z0, Z0.neg_mem hz0, -c, fun j => ?_, ?_⟩
   . simpa using (Qdc Gen j).neg_mem (hc j)
   . rw [Finsupp.sum_neg_index (by simp)]
     simp only [smul_neg, Finsupp.sum_neg]
     abel
lemma lin_one {F K ι : Type} [Field F] [CommRing K] [Algebra F K] [DecidableEq ι] {x : ι -> K}
   (hx : AlgebraicIndependent F x) (s : Finset ι) (a : F) (b : ι -> F)
   (h : algebraMap F K a + ∑ j ∈ s, algebraMap F K (b j) * x j = 0) :
   a = 0 ∧ ∀ j ∈ s, b j = 0 := by
 set Q : MvPolynomial ι F := C a + ∑ j ∈ s, C (b j) * X j with hQdef
 have hQ : aeval x Q = 0 := by
   simp only [hQdef, map_add, map_mul, map_sum, aeval_X, aeval_C]; exact h
 have hQ0 : Q = 0 := (algebraicIndependent_iff_injective_aeval.1 hx) (by rw [hQ, map_zero])
 have hz' : ∀ j : ι, (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
   fun j => (Finsupp.single_ne_zero.mpr one_ne_zero).symm
 refine ⟨?_, ?_⟩
 . have key := congrArg (coeff 0) hQ0
   simp only [hQdef, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C, coeff_zero] at key
   simpa [hz'] using key
 . intro j hj
   have key := congrArg (coeff (Finsupp.single j 1)) hQ0
   simp only [hQdef, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C, coeff_zero] at key
   simpa [hz', Finsupp.single_eq_single_iff, hj] using key
section Values
variable (F : Type) [Field F] [Algebra F ℚ_[p]]
def Lin1 {ι : Type} (x : ι -> ℚ_[p]) (y : ℚ_[p]) : Prop :=
 ∃ (a : F) (c : ι →₀ F), y = algebraMap F ℚ_[p] a + c.sum (fun j b => algebraMap F ℚ_[p] b * x j)
def FVal (y : X -> ℤ_[p]) : Prop := ∀ t, ∃ a : F, ((y t : ℤ_[p]) : ℚ_[p]) = algebraMap F ℚ_[p] a
lemma Qcc (z0 : X -> ℤ_[p]) (c : ι →₀ (X -> ℤ_[p])) (t : X) :
   (((z0 + c.sum (fun j z => π j • z)) t : ℤ_[p]) : ℚ_[p])
     = (z0 t : ℚ_[p]) + ∑ j ∈ c.support, (π j : ℚ_[p]) * (c j t : ℚ_[p]) := by
 simp only [Finsupp.sum, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
 rw [PadicInt.coe_add, PadicInt.coe_sum]
 simp only [PadicInt.coe_mul]
lemma coeffG_le (hGen : ∀ g ∈ Gen, g.2 ∈ Z0) (j : ι) : Qdc Gen j ≤ Z0 :=
 (AddSubgroup.closure_le _).mpr (fun _ hz => hGen _ hz)
lemma Qmp (hZ0F : ∀ z ∈ Z0, FVal F z) (hGen : ∀ g ∈ Gen, g.2 ∈ Z0)
   {v : X -> ℤ_[p]} (hv : Exp π Z0 Gen v) (t : X) :
   Lin1 F (fun j => (π j : ℚ_[p])) ((v t : ℤ_[p]) : ℚ_[p]) := by
 classical
 obtain ⟨z0, hz0, c, hc, rfl⟩ := hv
 obtain ⟨a, ha⟩ := hZ0F z0 hz0 t
 have hcF : ∀ j, ∃ b : F, ((c j t : ℤ_[p]) : ℚ_[p]) = algebraMap F ℚ_[p] b :=
   fun j => hZ0F _ (coeffG_le Z0 Gen hGen j (hc j)) t
 choose β hβ using hcF
 refine ⟨a, Finsupp.onFinset c.support (fun j => if j ∈ c.support then β j else 0) ?_, ?_⟩
 . intro j hj; by_contra h; exact hj (if_neg h)
 . rw [Qcc, ha, Finsupp.onFinset_sum _ (by simp)]
   congr 1
   refine Finset.sum_congr rfl (fun j hj => ?_)
   rw [if_pos hj, hβ, mul_comm]
lemma Qqk {ι : Type} (x : ι -> ℚ_[p]) (c : F) {y : ℚ_[p]} (hy : Lin1 F x y) :
   Lin1 F x (algebraMap F ℚ_[p] c * y) := by
 obtain ⟨a, d, rfl⟩ := hy
 refine ⟨c * a, c • d, ?_⟩
 rw [Finsupp.sum_smul_index' (by simp), mul_add, Finsupp.mul_sum, map_mul]
 congr 1
 refine Finsupp.sum_congr (fun j _ => ?_)
 rw [smul_eq_mul, map_mul, mul_assoc]
lemma Qkm (hZ0F : ∀ z ∈ Z0, FVal F z) (hGen : ∀ g ∈ Gen, g.2 ∈ Z0)
   {y : X -> ℤ_[p]} (hy : y ∈ purif (genN π Z0 Gen)) (t : X) :
   Lin1 F (fun j => (π j : ℚ_[p])) ((y t : ℤ_[p]) : ℚ_[p]) := by
 classical
 obtain ⟨k, hk⟩ := hy
 have h := Qmp π Z0 Gen F hZ0F hGen (Qfs π Z0 Gen hk) t
 have h2 := Qqk F _ (((p : F) ^ k)⁻¹) h
 have hpk : (algebraMap F ℚ_[p] (((p : F) ^ k)⁻¹)) * (((((p : ℤ_[p]) ^ k) • y) t : ℤ_[p]) : ℚ_[p])
     = ((y t : ℤ_[p]) : ℚ_[p]) := by
   rw [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
     <- mul_assoc, map_inv₀, map_pow, map_natCast,
     inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_mul]
 rwa [hpk] at h2
lemma Qkn [DecidableEq ι] (hπ : AlgebraicIndependent F (fun j => (π j : ℚ_[p])))
   (hZ0F : ∀ z ∈ Z0, FVal F z) (hGen : ∀ g ∈ Gen, g.2 ∈ Z0) (i : ι)
   {y : X -> ℤ_[p]} (hy : FVal F y) (hmem : π i • y ∈ purif (genN π Z0 Gen)) :
   ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • y ∈ Qdc Gen i := by
 obtain ⟨k, hk⟩ := hmem
 obtain ⟨z0, hz0, c, hc, hEq⟩ := Qfs π Z0 Gen hk
 refine ⟨k, ?_⟩
 have hci : c i = ((p : ℤ_[p]) ^ k) • y := by
   funext t
   apply Subtype.ext
   have E := congrArg (fun v : X -> ℤ_[p] => ((v t : ℤ_[p]) : ℚ_[p])) hEq
   rw [Qcc] at E
   obtain ⟨α, hα⟩ := hy t
   obtain ⟨γ, hγ⟩ := hZ0F z0 hz0 t
   have hcF : ∀ j, ∃ b : F, ((c j t : ℤ_[p]) : ℚ_[p]) = algebraMap F ℚ_[p] b :=
     fun j => hZ0F _ (coeffG_le Z0 Gen hGen j (hc j)) t
   choose β hβ using hcF
   set S := c.support
   set A : F := (p : F) ^ k * α
   have hA : algebraMap F ℚ_[p] A = (p : ℚ_[p]) ^ k * ((y t : ℤ_[p]) : ℚ_[p]) := by
     rw [map_mul, map_pow, map_natCast, hα]
   have hE : (((p : ℤ_[p]) ^ k • π i • y) t : ℚ_[p])
       = algebraMap F ℚ_[p] A * (π i : ℚ_[p]) := by
     rw [hA]
     simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
     ring
   rw [hE] at E
   let b : ι -> F := fun j => (if j ∈ S then β j else 0) - (if j = i then A else 0)
   have hlin : algebraMap F ℚ_[p] γ + ∑ j ∈ S ∪ {i}, algebraMap F ℚ_[p] (b j) * (π j : ℚ_[p]) = 0 := by
     have hs1 : ∑ j ∈ S ∪ {i}, algebraMap F ℚ_[p] (if j ∈ S then β j else 0) * (π j : ℚ_[p])
         = ∑ j ∈ S, (π j : ℚ_[p]) * ((c j t : ℤ_[p]) : ℚ_[p]) := by
       rw [<- Finset.sum_subset Finset.subset_union_left (fun j _ hj => by simp [hj])]
       refine Finset.sum_congr rfl (fun j hj => ?_)
       rw [if_pos hj, hβ, mul_comm]
     have hs2 : ∑ j ∈ S ∪ {i}, algebraMap F ℚ_[p] (if j = i then A else 0) * (π j : ℚ_[p])
         = algebraMap F ℚ_[p] A * (π i : ℚ_[p]) := by
       simp only [apply_ite (algebraMap F ℚ_[p]), map_zero, ite_mul, zero_mul]
       rw [Finset.sum_ite_eq']
       simp
     simp only [b, map_sub, sub_mul, Finset.sum_sub_distrib, hs1, hs2]
     rw [<- hγ, E]
     ring
   have hb := (lin_one hπ (S ∪ {i} : Finset ι) γ b hlin).2 i (Finset.mem_union_right _ (Finset.mem_singleton_self i))
   simp only [b, if_true, sub_eq_zero] at hb
   rw [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, <- hA]
   by_cases hiS : i ∈ S
   . rw [if_pos hiS] at hb
     rw [hβ, hb]
   . rw [if_neg hiS] at hb
     rw [Finsupp.notMem_support_iff.mp hiS, <- hb, map_zero]
     rfl
 rw [<- hci]
 exact hc i
end Values
section Final
variable (F : Type) [Field F] [Algebra F ℚ_[p]] {ι : Type} [DecidableEq ι]
def Qs6 (O : Subring (Module.End ℤ_[p] (X -> ℤ_[p]))) (w : X -> ℤ_[p]) : AddSubgroup (X -> ℤ_[p]) where
 carrier := {v | ∃ o ∈ O, v = o w}
 zero_mem' := ⟨0, O.zero_mem, by simp⟩
 add_mem' := by
   rintro a b ⟨o, ho, rfl⟩ ⟨o', ho', rfl⟩
   exact ⟨o + o', O.add_mem ho ho', by simp⟩
 neg_mem' := by
   rintro a ⟨o, ho, rfl⟩
   exact ⟨-o, O.neg_mem ho, by simp⟩
lemma Qid (π : ι -> ℤ_[p]) (hπ : AlgebraicIndependent F (fun j => (π j : ℚ_[p])))
   (O : Subring (Module.End ℤ_[p] (X -> ℤ_[p])))
   (Z0 : AddSubgroup (X -> ℤ_[p])) (Gen : Set (ι × (X -> ℤ_[p])))
   (hZ0F : ∀ z ∈ Z0, FVal F z) (hGen : ∀ g ∈ Gen, g.2 ∈ Z0)
   (idx : (X -> ℤ_[p]) -> ι)
   (hcornerGen : ∀ w ∈ Z0, (idx w, w) ∈ Gen)
   (hcoeff : ∀ w ∈ Z0, ∀ z, (idx w, z) ∈ Gen -> ∃ o ∈ O, z = o w)
   (e0 : X -> ℤ_[p]) (he0 : e0 ∈ Z0) (hann0 : ∀ o ∈ O, o e0 = 0 -> ∀ w ∈ Z0, o w = 0)
   (hfree : ∀ w ∈ Z0, ∃ e ∈ Z0, (∀ o ∈ O, o e = 0 -> ∀ w ∈ Z0, o w = 0) ∧ Corner.Indep O e w ∧ Corner.Indep O e e0)
   (hsat : ∀ (n : ℕ), ∀ o ∈ O, (∀ y ∈ purif (genN π Z0 Gen), ∃ y' ∈ purif (genN π Z0 Gen),
       ((p : ℤ_[p]) ^ n) • y' = o y) →
     ∃ o' ∈ O, ∀ y ∈ purif (genN π Z0 Gen), ((p : ℤ_[p]) ^ n) • o' y = o y)
   (φ : purif (genN π Z0 Gen) →+ purif (genN π Z0 Gen)) :
   ∃ o ∈ O, ∀ y : purif (genN π Z0 Gen), ((φ y : purif (genN π Z0 Gen)) : X -> ℤ_[p]) = o y := by
 have hNZ : genN π Z0 Gen ≤ purif (genN π Z0 Gen) := Qc1 _
 have hgenZ : ∀ g ∈ Gen, π g.1 • g.2 ∈ purif (genN π Z0 Gen) :=
   fun g hg => hNZ (AddSubgroup.subset_closure (Or.inr ⟨g, hg, rfl⟩))
 refine Corner.Qgo F ι π hπ O (purif (genN π Z0 Gen)) Z0
   (fun z hz => hNZ (AddSubgroup.subset_closure (Or.inl hz)))
   (Qic _) (fun y hy t => Qkm π Z0 Gen F hZ0F hGen hy t) idx
   (fun w hw => hgenZ _ (hcornerGen w hw)) ?_ e0 he0 hann0 hfree ?_ hsat φ
 . intro w hw y hy hmem
   obtain ⟨k, hk⟩ := Qkn π Z0 Gen F hπ hZ0F hGen (idx w) hy hmem
   have hle : Qdc Gen (idx w) ≤ Qs6 O w :=
     (AddSubgroup.closure_le _).mpr (fun z hz => hcoeff w hw z hz)
   obtain ⟨o, ho, hoe⟩ := hle hk
   exact ⟨k, o, ho, hoe⟩
 . intro y hy
   obtain ⟨k, hk⟩ := hy
   refine ⟨k, AddSubgroup.closure_mono ?_ hk⟩
   rintro v (hv | ⟨g, hg, rfl⟩)
   . exact Or.inl hv
   . exact Or.inr ⟨hgenZ g hg, g.2, hGen g hg, g.1, rfl⟩
end Final
end CornerConcrete
open Cardinal
namespace Generic
variable (p : ℕ) [Fact p.Prime]
lemma Qe9 : 𝔠 ≤ #ℚ_[p] := by
 have hperf : Perfect (Set.univ : Set ℚ_[p]) :=
   ⟨isClosed_univ, fun x _ => by
     simpa [AccPt] using NormedField.nhdsNE_neBot x⟩
 obtain ⟨f, -, -, hf⟩ := hperf.exists_nat_bool_injection Set.univ_nonempty
 have := Cardinal.mk_le_of_injective hf
 simpa using this
lemma Qbo {F : Type} [Field F] [Algebra F ℚ_[p]] [Countable F] :
   ∃ s : (ℕ -> Bool) -> ℚ_[p], Function.Injective s ∧ AlgebraicIndependent F s := by
 obtain ⟨B, hB⟩ := exists_isTranscendenceBasis F ℚ_[p]
 have hc := Qe9 p
 have hF : #F ≤ ℵ₀ := Cardinal.mk_le_aleph0
 have hBig : 𝔠 ≤ #B := by
   rcases isEmpty_or_nonempty B with hE | hN
   . exfalso
     have halg := hB.isAlgebraic
     set K := Algebra.adjoin F (Set.range ((↑) : B -> ℚ_[p])) with hK
     have hrange : Set.range ((↑) : B -> ℚ_[p]) = ∅ := Set.range_eq_empty _
     have hKbot : K = ⊥ := by rw [hK, hrange, Algebra.adjoin_empty]
     have hKc : #K ≤ ℵ₀ := by
       have hsurj : Function.Surjective (fun a : F => (⟨algebraMap F ℚ_[p] a, by
           rw [hKbot]; exact Algebra.mem_bot.mpr ⟨a, rfl⟩⟩ : K)) := by
         rintro ⟨y, hy⟩
         rw [hKbot] at hy
         obtain ⟨a, rfl⟩ := Algebra.mem_bot.mp hy
         exact ⟨a, rfl⟩
       exact (Cardinal.mk_le_of_surjective hsurj).trans hF
     have h1 := Algebra.IsAlgebraic.cardinalMk_le_max K ℚ_[p]
     have h2 : max #K ℵ₀ = ℵ₀ := max_eq_right hKc
     rw [h2] at h1
     exact absurd (hc.trans h1) (not_le.mpr Cardinal.aleph0_lt_continuum)
   . have h := hB.lift_cardinalMk_eq_max_lift
     simp only [Cardinal.lift_id] at h
     rw [h] at hc
     by_contra hlt
     push Not at hlt
     have : #F ⊔ #B ⊔ ℵ₀ < 𝔠 :=
       max_lt (max_lt (hF.trans_lt Cardinal.aleph0_lt_continuum) hlt) Cardinal.aleph0_lt_continuum
     exact absurd hc (not_le.mpr this)
 have hle : #(ℕ -> Bool) ≤ #B := by simpa using hBig
 obtain ⟨g⟩ := hle
 exact ⟨fun b => (g b : ℚ_[p]), Subtype.val_injective.comp g.injective, hB.1.comp g g.injective⟩
end Generic
namespace Found
lemma Qfa (p : ℕ) [Fact p.Prime] : Cardinal.mk ℤ_[p] ≤ Cardinal.continuum := by
 have hinj : Function.Injective (fun x : ℤ_[p] => fun n : ℕ => x.appr n) := by
   intro x y h
   apply (PadicInt.ext_of_toZModPow).mp
   intro n
   have hx := PadicInt.appr_spec n x
   have hy := PadicInt.appr_spec n y
   have e : x.appr n = y.appr n := congrFun h n
   rw [<- PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hx hy
   rw [hx, hy, e]
 calc Cardinal.mk ℤ_[p] ≤ Cardinal.mk (ℕ -> ℕ) := Cardinal.mk_le_of_injective hinj
   _ = Cardinal.continuum := by simp
end Found
namespace Sigma3
open MvPolynomial TemplateF
variable {ι : Type} {x : ι -> Q5} (hx : AlgebraicIndependent ℚ x) {y : ι -> ℚ_[3]}
 (hy : AlgebraicIndependent ℚ y)
def sig : IntermediateField.adjoin ℚ (Set.range x) →+* ℚ_[3] :=
 (IsFractionRing.lift (A := MvPolynomial ι ℚ) (K := FractionRing (MvPolynomial ι ℚ))
   (g := (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] ℚ_[3]).toRingHom)
   (algebraicIndependent_iff_injective_aeval.2 hy)).comp (RingHomClass.toRingHom hx.reprField)
lemma Qie (i : ι) : x i ∈ IntermediateField.adjoin ℚ (Set.range x) :=
 IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
lemma sig_gen (i : ι) : sig hx hy ⟨x i, Qie i⟩ = y i := by
 have e : hx.reprField ⟨x i, Qie i⟩ = algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (X i) := by
   apply (IsFractionRing.lift (A := MvPolynomial ι ℚ) (K := FractionRing (MvPolynomial ι ℚ))
     (algebraicIndependent_iff_injective_aeval.2 hx)).injective
   rw [hx.lift_reprField]; erw [IsFractionRing.lift_algebraMap]; simp
 unfold sig
 rw [RingHom.comp_apply,
   show (RingHomClass.toRingHom hx.reprField) ⟨x i, Qie i⟩ = hx.reprField ⟨x i, Qie i⟩ from rfl, e]
 erw [IsFractionRing.lift_algebraMap]
 simp
def IntD (z : Fn) : Prop :=
 ∀ pt : Pt2, ∃ h : ((z pt : Q5) - (z 0 : Q5)) ∈ IntermediateField.adjoin ℚ (Set.range x),
   ‖sig hx hy ⟨_, h⟩‖ ≤ 1
lemma const_of_div3 {z : Fn} (hdiv : ∀ N : ℕ, ∃ w, IntD hx hy w ∧ z = (3 : Z5) ^ N • w) :
   ∀ pt : Pt2, z pt = z 0 := by
 intro pt
 obtain ⟨w0, hw0, hz0⟩ := hdiv 0
 rw [pow_zero, one_smul] at hz0
 subst hz0
 obtain ⟨h0, -⟩ := hw0 pt
 set d : IntermediateField.adjoin ℚ (Set.range x) := ⟨_, h0⟩
 have hbound : ∀ N : ℕ, ‖sig hx hy d‖ ≤ (3 : ℝ)⁻¹ ^ N := by
   intro N
   obtain ⟨w, hw, hzw⟩ := hdiv N
   obtain ⟨h1, h1n⟩ := hw pt
   have hd : d = ((3 : ℚ) ^ N : ℚ) • (⟨_, h1⟩ : IntermediateField.adjoin ℚ (Set.range x)) := by
     apply Subtype.ext
     simp only [d, hzw, Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow]
     rw [IntermediateField.coe_smul, Rat.smul_def]
     have h3c : ((3 : Z5) : Q5) = 3 := by norm_cast
     rw [h3c]; push_cast; ring
   rw [hd, Rat.smul_def, map_mul, norm_mul, map_ratCast]
   have h3 : ‖((((3 : ℚ) ^ N : ℚ)) : ℚ_[3])‖ = (3 : ℝ)⁻¹ ^ N := by
     have hn : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
       have := Padic.norm_p (p := 3); simpa using this
     push_cast; rw [norm_pow, hn]
   rw [h3]
   calc (3 : ℝ)⁻¹ ^ N * ‖sig hx hy ⟨_, h1⟩‖ ≤ (3 : ℝ)⁻¹ ^ N * 1 :=
         mul_le_mul_of_nonneg_left h1n (by positivity)
     _ = (3 : ℝ)⁻¹ ^ N := mul_one _
 have hzero : sig hx hy d = 0 := by
   by_contra hne
   have hpos : 0 < ‖sig hx hy d‖ := norm_pos_iff.mpr hne
   obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (3 : ℝ)⁻¹ < 1)
   exact absurd (hbound N) (not_le.mpr hN)
 have hd0 : d = 0 := (sig hx hy).injective (by rw [hzero, map_zero])
 have := congrArg Subtype.val hd0
 simp only [d, ZeroMemClass.coe_zero, sub_eq_zero] at this
 exact Subtype.ext this
lemma IntD_zero : IntD hx hy 0 := by
 intro pt
 have h0 : (((0 : Fn) pt : Z5) : Q5) - (((0 : Fn) 0 : Z5) : Q5) = 0 := by simp
 refine ⟨h0 ▸ IntermediateField.zero_mem _, ?_⟩
 have e : (⟨_, h0 ▸ IntermediateField.zero_mem _⟩ : IntermediateField.adjoin ℚ (Set.range x)) = 0 :=
   Subtype.ext h0
 rw [e, map_zero, norm_zero]; exact zero_le_one
lemma IntD_add {z w : Fn} (hz : IntD hx hy z) (hw : IntD hx hy w) : IntD hx hy (z + w) := by
 intro pt
 obtain ⟨h1, n1⟩ := hz pt
 obtain ⟨h2, n2⟩ := hw pt
 have hm : (((z + w) pt : Z5) : Q5) - (((z + w) 0 : Z5) : Q5)
     = ((z pt : Q5) - z 0) + ((w pt : Q5) - w 0) := by
   simp only [Pi.add_apply, PadicInt.coe_add]; ring
 refine ⟨hm ▸ IntermediateField.add_mem _ h1 h2, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.add_mem _ h1 h2⟩ : IntermediateField.adjoin ℚ (Set.range x))
     = ⟨_, h1⟩ + ⟨_, h2⟩ := Subtype.ext hm
 rw [e, map_add]
 exact (Padic.nonarchimedean _ _).trans (max_le n1 n2)
lemma IntD_neg {z : Fn} (hz : IntD hx hy z) : IntD hx hy (-z) := by
 intro pt
 obtain ⟨h1, n1⟩ := hz pt
 have hm : (((-z) pt : Z5) : Q5) - (((-z) 0 : Z5) : Q5) = -((z pt : Q5) - z 0) := by
   simp only [Pi.neg_apply, PadicInt.coe_neg]; ring
 refine ⟨hm ▸ IntermediateField.neg_mem _ h1, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.neg_mem _ h1⟩ : IntermediateField.adjoin ℚ (Set.range x))
     = -⟨_, h1⟩ := Subtype.ext hm
 rw [e, map_neg, norm_neg]; exact n1
lemma IntD_smul {z : Fn} (hz : IntD hx hy z) (c : Z5)
   (hc : (c : Q5) ∈ IntermediateField.adjoin ℚ (Set.range x)) (hcn : ‖sig hx hy ⟨_, hc⟩‖ ≤ 1) :
   IntD hx hy (c • z) := by
 intro pt
 obtain ⟨h1, n1⟩ := hz pt
 have hm : (((c • z) pt : Z5) : Q5) - (((c • z) 0 : Z5) : Q5)
     = (c : Q5) * ((z pt : Q5) - z 0) := by
   simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul]; ring
 refine ⟨hm ▸ IntermediateField.mul_mem _ hc h1, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.mul_mem _ hc h1⟩ : IntermediateField.adjoin ℚ (Set.range x))
     = ⟨_, hc⟩ * ⟨_, h1⟩ := Subtype.ext hm
 rw [e, map_mul, norm_mul]
 calc ‖sig hx hy ⟨_, hc⟩‖ * ‖sig hx hy ⟨_, h1⟩‖ ≤ 1 * 1 :=
       mul_le_mul hcn n1 (norm_nonneg _) zero_le_one
   _ = 1 := one_mul 1
lemma IntD_purif {z : Fn} (k : ℕ) (hz : IntD hx hy (((5 : Z5) ^ k) • z)) : IntD hx hy z := by
 intro pt
 obtain ⟨h1, n1⟩ := hz pt
 have h5 : ((5 : Q5) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
 have hm : ((z pt : Z5) : Q5) - ((z 0 : Z5) : Q5)
     = ((((5 : ℚ) ^ k)⁻¹ : ℚ) : Q5) * ((((((5 : Z5) ^ k) • z) pt : Z5) : Q5)
         - (((((5 : Z5) ^ k) • z) 0 : Z5) : Q5)) := by
   simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow]
   have h5c : ((5 : Z5) : Q5) = 5 := by norm_cast
   rw [h5c]; push_cast; field_simp
 have hq : ((((5 : ℚ) ^ k)⁻¹ : ℚ) : Q5) ∈ IntermediateField.adjoin ℚ (Set.range x) :=
   IntermediateField.algebraMap_mem _ _
 refine ⟨hm ▸ IntermediateField.mul_mem _ hq h1, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.mul_mem _ hq h1⟩ : IntermediateField.adjoin ℚ (Set.range x))
     = (((5 : ℚ) ^ k)⁻¹ : ℚ) • ⟨_, h1⟩ := by
   apply Subtype.ext
   show (_ : Q5) = _
   rw [IntermediateField.coe_smul, Rat.smul_def]; exact hm
 rw [e, Rat.smul_def, map_mul, norm_mul, map_ratCast]
 have hn5 : ‖((((5 : ℚ) ^ k)⁻¹ : ℚ) : ℚ_[3])‖ = 1 := by
   push_cast; rw [norm_inv, norm_pow]
   have : ‖(5 : ℚ_[3])‖ = 1 := by
     have := Padic.norm_natCast_eq_one_iff (p := 3) (n := 5); norm_num at this ⊢; exact this
   rw [this, one_pow, inv_one]
 rw [hn5, one_mul]; exact n1
end Sigma3
namespace Sigma3
end Sigma3
namespace Gen
open TemplateF ConvO
def Lat : AddSubgroup Pt2 := AddSubgroup.closure {Qb 0, Qb 1}
abbrev Torus := Pt2 ⧸ Lat
instance : Countable Pt2 := by
 haveI : Countable TemplateF.Psi := Subtype.countable
 infer_instance
lemma Qn8 (f : AddMonoidAlgebra Z5 Pt2) (g : Fn) (x : Pt2) :
   conv f g x = f.coeff.sum (fun a c => c * g (x - a)) := by
 induction f using AddMonoidAlgebra.induction_linear with
 | zero => simp
 | add f h hf hh =>
   rw [map_add, LinearMap.add_apply, Pi.add_apply, hf, hh, AddMonoidAlgebra.coeff_add,
     Finsupp.sum_add_index' (by simp) (by intros; ring)]
 | single a c =>
   rw [Qmo]
   simp [Qe8, TemplateM.Qe, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
def R5 : Subring Z5 where
 carrier := {c | S1Red.IsR c}
 zero_mem' := FinalT.Qd1
 one_mem' := ⟨0, 1, by simp⟩
 add_mem' := FinalT.Qjh
 neg_mem' := FinalT.Qji
 mul_mem' := by
   rintro a b ⟨e, n, rfl⟩ ⟨e', n', rfl⟩
   exact ⟨e + e', n * n', by push_cast; ring⟩
lemma Qs7 {c : Z5} (hc : c ∈ R5) : IsRat c := by
 obtain ⟨e, n, rfl⟩ := hc
 obtain ⟨q, hq⟩ := TemplateM.Qel TemplateM.Qfp e
 exact ⟨q * n, by rw [PadicInt.coe_mul, hq]; push_cast; rfl⟩
def Per (w : Fn) : Prop := ∀ (x l : Pt2), l ∈ Lat -> w (x + l) = w x
lemma Qga (f : AddMonoidAlgebra Z5 Pt2) (w : Fn) (x : Pt2) (W : Torus -> Z5)
   (hW : ∀ a : Pt2, W (QuotientAddGroup.mk a) = w (x - a)) :
   conv f w x = (Finsupp.mapDomain (QuotientAddGroup.mk : Pt2 -> Torus) f.coeff).sum
     (fun c a => a * W c) := by
 rw [Qn8, Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
 exact Finsupp.sum_congr (fun a _ => by rw [hW])
lemma Qgg (f : AddMonoidAlgebra Z5 Pt2)
   (hf : Finsupp.mapDomain (QuotientAddGroup.mk : Pt2 -> Torus) f.coeff = 0) {w : Fn} (hw : Per w) :
   conv f w = 0 := by
 classical
 funext x
 let W : Torus -> Z5 := fun c => w (x - c.out)
 have hW : ∀ a : Pt2, W (QuotientAddGroup.mk a) = w (x - a) := by
   intro a
   simp only [W]
   have hmem : -((QuotientAddGroup.mk a : Torus).out) + a ∈ Lat :=
     (QuotientAddGroup.eq).mp (QuotientAddGroup.out_eq' _)
   have := hw (x - a) _ hmem
   rw [show x - a + (-(QuotientAddGroup.mk a : Torus).out + a) = x - (QuotientAddGroup.mk a : Torus).out by
     abel] at this
   exact this
 rw [Qga f w x W hW, hf]; simp
def ratOf (c : Z5) : ℚ := by
 classical exact if h : IsRat c then Classical.choose h else 0
lemma Qif {c : Z5} (h : IsRat c) : ((ratOf c : ℚ) : Q5) = c := by
 classical
 simp only [ratOf, dif_pos h]; exact (Classical.choose_spec h).symm
lemma Qig : ratOf 0 = 0 := by
 have h := Qif (c := 0) ⟨0, by simp⟩
 exact_mod_cast (by simpa using h : ((ratOf 0 : ℚ) : Q5) = 0)
lemma Qko {α β : Type} (S : Subring Z5) (g : α -> β) (F : α →₀ Z5)
   (hF : ∀ a, F a ∈ S) (b : β) : Finsupp.mapDomain g F b ∈ S := by
 classical
 rw [Finsupp.mapDomain, Finsupp.sum_apply]
 refine S.sum_mem fun a _ => ?_
 show (Finsupp.single (g a) (F a)) b ∈ S
 rw [Finsupp.single_apply]; split_ifs
 . exact hF a
 . exact S.zero_mem
lemma Qjj (f : AddMonoidAlgebra R5 Pt2) (a : Pt2) : (incl R5 f).coeff a ∈ R5 := by
 simp only [incl, AddMonoidAlgebra.coeff_mapRingHom, Subring.coe_subtype]; exact (f.coeff a).2
lemma kills (T : Torus -> Z5)
   (hT : LinearIndependent ℚ (fun c : Torus => (T c : Q5)))
   (f : AddMonoidAlgebra R5 Pt2) (h : conv (incl R5 f) (fun x => T (QuotientAddGroup.mk x)) = 0)
   {w : Fn} (hw : Per w) : conv (incl R5 f) w = 0 := by
 classical
 set F := Finsupp.mapDomain (QuotientAddGroup.mk : Pt2 -> Torus) (incl R5 f).coeff
 have hFR : ∀ c, F c ∈ R5 := Qko R5 _ _ (Qjj f)
 apply Qgg _ _ hw
 have h0 := congrFun h 0
 rw [Qga (incl R5 f) _ 0 (fun c => T (-c)) (fun a => by simp)] at h0
 set G : Torus →₀ ℚ := F.mapRange ratOf Qig
 have hGF : ∀ c, ((G c : ℚ) : Q5) = F c := fun c => by
   simp only [G, Finsupp.mapRange_apply]; exact Qif (Qs7 (hFR c))
 have hsupp : G.support ⊆ F.support := by
   intro c hc
   rw [Finsupp.mem_support_iff] at hc ⊢
   intro hF0; apply hc; simp [G, hF0, Qig]
 have hlin := (linearIndependent_iff.mp (hT.comp (fun c : Torus => -c) neg_injective)) G (by
   rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset G hsupp _ (by simp)]
   have := congrArg (fun z : Z5 => (z : Q5)) h0
   simp only [Pi.zero_apply, PadicInt.coe_zero, Finsupp.sum, PadicInt.coe_sum, PadicInt.coe_mul] at this
   rw [<- this]
   refine Finset.sum_congr rfl (fun c _ => ?_)
   rw [Function.comp_apply, Rat.smul_def, hGF c])
 ext c
 show F c = 0
 have := hGF c
 rw [hlin] at this
 simp only [Finsupp.coe_zero, Pi.zero_apply, Rat.cast_zero] at this
 apply Subtype.ext
 rw [<- this]; rfl
section Free
variable (T : ℕ × Torus -> Z5)
def e (n : ℕ) : Fn := fun x => T (n, QuotientAddGroup.mk x)
variable {T} (hT : AlgebraicIndependent ℚ (fun k => (T k : Q5)))
include hT
end Free
end Gen
open MvPolynomial
namespace Coef
instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
lemma coe5 : ((5 : Z5) : Q5) = 5 := by
 have : ((5 : ℕ) : Z5) = 5 := by norm_num
 rw [<- this, PadicInt.coe_natCast]; norm_num
lemma Qhv {m n : ℕ} (hm : ¬ 3 ∣ m) (hn : ¬ 3 ∣ n) : ¬ 3 ∣ m * n :=
 fun h => ((Nat.Prime.dvd_mul (by norm_num)).mp h).elim hm hn
lemma Qnj {n : ℤ} {y : Q5} (hy : IsIntegral ℤ y) : IsIntegral ℤ ((n : Q5) * y) := by
 have := (isIntegral_algebraMap (R := ℤ) (A := Q5) (x := n)).mul hy
 simpa using this
def Lam : Subring Z5 where
 carrier := {x | ∃ m : ℕ, ¬ 3 ∣ m ∧ IsIntegral ℤ ((m : Q5) * (x : Q5))}
 one_mem' := ⟨1, by norm_num, by simpa using (isIntegral_one : IsIntegral ℤ (1 : Q5))⟩
 zero_mem' := ⟨1, by norm_num, by simpa using (isIntegral_zero : IsIntegral ℤ (0 : Q5))⟩
 add_mem' := by
   rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
   refine ⟨m * n, Qhv hm hn, ?_⟩
   have e : ((m * n : ℕ) : Q5) * ((a + b : Z5) : Q5)
       = ((n : ℤ) : Q5) * ((m : Q5) * a) + ((m : ℤ) : Q5) * ((n : Q5) * b) := by
     push_cast; ring
   rw [e]; exact (Qnj ha).add (Qnj hb)
 mul_mem' := by
   rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
   refine ⟨m * n, Qhv hm hn, ?_⟩
   have e : ((m * n : ℕ) : Q5) * ((a * b : Z5) : Q5)
       = ((m : Q5) * a) * ((n : Q5) * b) := by push_cast; ring
   rw [e]; exact ha.mul hb
 neg_mem' := by
   rintro a ⟨m, hm, ha⟩
   exact ⟨m, hm, by simpa using ha.neg⟩
lemma Qrt (n : ℤ) : (n : Z5) ∈ Lam := by
 refine ⟨1, by norm_num, ?_⟩
 simpa using (isIntegral_algebraMap (R := ℤ) (A := Q5) (x := n))
lemma Qdt (n : ℕ) : (n : Z5) ∈ Lam := by exact_mod_cast Qrt n
lemma div5 {x y : Z5} (hx : x ∈ Lam) (hxy : x = 5 * y) : y ∈ Lam := by
 obtain ⟨m, hm, hi⟩ := hx
 refine ⟨5 * m, Qhv (by norm_num) hm, ?_⟩
 have e : ((5 * m : ℕ) : Q5) * (y : Q5) = (m : Q5) * (x : Q5) := by
   rw [hxy, PadicInt.coe_mul, coe5]; push_cast; ring
 rw [e]; exact hi
lemma Qhw {x y : Z5} (c : ℕ) (hx : x ∈ Lam) (hxy : x = 5 ^ c * y) : y ∈ Lam := by
 induction c generalizing x with
 | zero => simpa [hxy] using hx
 | succ c ih =>
   have h1 : (5 ^ c * y : Z5) ∈ Lam := div5 hx (by rw [hxy, pow_succ]; ring)
   exact ih h1 rfl
lemma exists_int_mod (c : ℕ) {x : Z5} (hx : x ∈ Lam) :
   ∃ n : ℕ, ∃ y ∈ Lam, x = n + 5 ^ c * y := by
 have h := PadicInt.appr_spec c x
 rw [Ideal.mem_span_singleton] at h
 obtain ⟨y, hy⟩ := h
 push_cast at hy
 refine ⟨x.appr c, y, Qhw c (Lam.sub_mem hx (Qdt _)) hy, ?_⟩
 rw [<- hy]; ring
lemma Qhc {x : Z5} (hx : x ∈ Lam) : IsIntegral ℚ (x : Q5) := by
 obtain ⟨m, hm, hi⟩ := hx
 have hm0 : (m : ℚ) ≠ 0 := by
   rintro h; apply hm; have : m = 0 := by exact_mod_cast h
   simp [this]
 have h1 : IsIntegral ℚ ((m : Q5) * (x : Q5)) := hi.tower_top
 have h2 := (isIntegral_algebraMap (R := ℚ) (A := Q5) (x := (m : ℚ)⁻¹)).mul h1
 have e : (algebraMap ℚ Q5 (m : ℚ)⁻¹) * ((m : Q5) * (x : Q5)) = (x : Q5) := by
   rw [<- mul_assoc, map_inv₀, map_natCast, inv_mul_cancel₀ (by exact_mod_cast hm0), one_mul]
 rw [e] at h2; exact h2
lemma countable : Countable Lam := by
 let L := integralClosure ℚ Q5
 have hL : Cardinal.mk L ≤ Cardinal.aleph0 := by
   have := Algebra.IsAlgebraic.cardinalMk_le_max ℚ L
   simpa using this
 have hLc : Countable L := Cardinal.mk_le_aleph0_iff.mp hL
 let f : Lam -> L := fun x => ⟨(x.1 : Q5), Qhc x.2⟩
 have hf : Function.Injective f := by
   intro a b h
   have := congrArg (fun z : L => (z : Q5)) h
   simp only [f] at this
   exact Subtype.ext (Subtype.ext this)
 exact hf.countable
end Coef
namespace Sig2
instance f3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
abbrev K0 : IntermediateField ℚ Q5 := algebraicClosure ℚ Q5
instance Qud : Algebra.IsAlgebraic ℚ K0 := by
 constructor; intro z
 have h : IsAlgebraic ℚ (z : Q5) := (mem_algebraicClosure_iff.mp z.2)
 exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ K0 Q5) Subtype.val_injective).mp h
abbrev Ω := AlgebraicClosure ℚ_[3]
def tau : K0 →ₐ[ℚ] Ω := IsAlgClosed.lift
variable {ι : Type} {x : ι -> Q5} (hx : AlgebraicIndependent ℚ x) {y : ι -> ℚ_[3]}
 (hy : AlgebraicIndependent ℚ y)
include hx in
lemma hxK : AlgebraicIndependent K0 x := hx.extendScalars K0
include hy in
lemma hyK : AlgebraicIndependent (tau.fieldRange) (fun i => algebraMap ℚ_[3] Ω (y i)) := by
 have h1 : AlgebraicIndependent ℚ (fun i => algebraMap ℚ_[3] Ω (y i)) :=
   hy.map' (f := (IsScalarTower.toAlgHom ℚ ℚ_[3] Ω)) (algebraMap ℚ_[3] Ω).injective
 have : Algebra.IsAlgebraic ℚ (tau.fieldRange) := by
   constructor; rintro ⟨z, w, rfl⟩
   have hw : IsAlgebraic ℚ (tau w) := (Algebra.IsAlgebraic.isAlgebraic w).algHom tau
   exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ (tau.fieldRange) Ω)
     Subtype.val_injective).mp hw
 exact h1.extendScalars _
def tau' : K0 →+* tau.fieldRange := (tau : K0 →ₐ[ℚ] Ω).toRingHom.rangeRestrict |>.comp (RingHom.id _) |> fun _ =>
 { toFun := fun k => ⟨tau k, k, rfl⟩
   map_one' := Subtype.ext (map_one tau)
   map_mul' := fun a b => Subtype.ext (map_mul tau a b)
   map_zero' := Subtype.ext (map_zero tau)
   map_add' := fun a b => Subtype.ext (map_add tau a b) }
lemma Qql : Function.Injective tau' := by
 intro a b h
 exact tau.toRingHom.injective (congrArg Subtype.val h)
def gev (y : ι -> ℚ_[3]) : MvPolynomial ι K0 →+* Ω :=
 eval₂Hom (tau : K0 →ₐ[ℚ] Ω).toRingHom (fun i => algebraMap ℚ_[3] Ω (y i))
include hy in
lemma Qru : Function.Injective (gev y) := by
 intro p q h
 have key : ∀ r : MvPolynomial ι K0, gev y r = aeval (R := tau.fieldRange)
     (fun i => algebraMap ℚ_[3] Ω (y i)) (MvPolynomial.map tau' r) := by
   intro r
   rw [aeval_def, eval₂_map]; rfl
 rw [key, key] at h
 exact MvPolynomial.map_injective _ Qql
   ((algebraicIndependent_iff_injective_aeval.1 (hyK hy)) h)
def sig : IntermediateField.adjoin K0 (Set.range x) →+* Ω :=
 (IsFractionRing.lift (A := MvPolynomial ι K0) (K := FractionRing (MvPolynomial ι K0))
   (g := gev y) (Qru hy)).comp (RingHomClass.toRingHom (hxK hx).reprField)
lemma Qfb (i : ι) : x i ∈ IntermediateField.adjoin K0 (Set.range x) :=
 IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
lemma Qk6 (k : K0) : (k : Q5) ∈ IntermediateField.adjoin K0 (Set.range x) :=
 IntermediateField.algebraMap_mem _ k
lemma sig_gen (i : ι) : sig hx hy ⟨x i, Qfb i⟩ = algebraMap ℚ_[3] Ω (y i) := by
 have e : (hxK hx).reprField ⟨x i, Qfb i⟩
     = algebraMap (MvPolynomial ι K0) (FractionRing (MvPolynomial ι K0)) (X i) := by
   apply (IsFractionRing.lift (A := MvPolynomial ι K0) (K := FractionRing (MvPolynomial ι K0))
     (algebraicIndependent_iff_injective_aeval.2 (hxK hx))).injective
   rw [(hxK hx).lift_reprField]; erw [IsFractionRing.lift_algebraMap]; simp
 unfold sig
 rw [RingHom.comp_apply,
   show (RingHomClass.toRingHom (hxK hx).reprField) ⟨x i, Qfb i⟩
     = (hxK hx).reprField ⟨x i, Qfb i⟩ from rfl, e]
 erw [IsFractionRing.lift_algebraMap]
 simp [gev]
lemma Qs8 (k : K0) : sig hx hy ⟨(k : Q5), Qk6 k⟩ = tau k := by
 have hk : (⟨(k : Q5), Qk6 k⟩ : IntermediateField.adjoin K0 (Set.range x))
     = algebraMap K0 _ k := rfl
 unfold sig
 rw [RingHom.comp_apply, hk,
   show (RingHomClass.toRingHom (hxK hx).reprField) (algebraMap K0 _ k)
     = (hxK hx).reprField (algebraMap K0 _ k) from rfl, AlgHom.commutes,
   IsScalarTower.algebraMap_apply K0 (MvPolynomial ι K0) (FractionRing (MvPolynomial ι K0))]
 erw [IsFractionRing.lift_algebraMap]
 simp [gev]
lemma Qep {z : Ω} (h : ∀ N : ℕ, ∃ w : Ω, IsIntegral ℤ_[3] w ∧ z = (3 : Ω) ^ N * w) :
   z = 0 := by
 set L := IntermediateField.adjoin ℚ_[3] {z}
 have hzI : IsIntegral ℚ_[3] z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
 have : FiniteDimensional ℚ_[3] L := IntermediateField.adjoin.finiteDimensional hzI
 have hzL : z ∈ L := IntermediateField.mem_adjoin_simple_self ℚ_[3] z
 set zL : L := ⟨z, hzL⟩
 set d := Module.finrank ℚ_[3] L
 have hd : 0 < d := Module.finrank_pos
 have hb : ∀ N : ℕ, ‖Algebra.norm ℚ_[3] zL‖ ≤ (3 : ℝ)⁻¹ ^ N := by
   intro N
   obtain ⟨w, hw, hzw⟩ := h N
   have h3 : (3 : Ω) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
   have hwL : w ∈ L := by
     have : w = ((3 : Ω) ^ N)⁻¹ * z := by rw [hzw, <- mul_assoc, inv_mul_cancel₀ h3, one_mul]
     rw [this]
     have h3L : (3 : Ω) ∈ L := by
       have := L.algebraMap_mem (3 : ℚ_[3]); rwa [map_ofNat] at this
     exact L.mul_mem (L.inv_mem (pow_mem h3L N)) hzL
   set wL : L := ⟨w, hwL⟩
   have hwLI : IsIntegral ℤ_[3] wL := by
     exact (isIntegral_algHom_iff ((IsScalarTower.toAlgHom ℚ_[3] L Ω).restrictScalars ℤ_[3])
       Subtype.val_injective).mp hw
   have hnI := Algebra.isIntegral_norm (R := ℤ_[3]) ℚ_[3] hwLI
   obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
   have hzwL : zL = algebraMap ℚ_[3] L ((3 : ℚ_[3]) ^ N) * wL := by
     apply Subtype.ext; simp [zL, wL, hzw]; left; rw [map_ofNat]
   rw [hzwL, map_mul, Algebra.norm_algebraMap, <- hc, norm_mul, <- pow_mul]
   have hn3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
     have := Padic.norm_p (p := 3); simpa using this
   rw [norm_pow, hn3]
   have hc1 : ‖(c : ℚ_[3])‖ ≤ 1 := c.2
   calc ((3 : ℝ)⁻¹) ^ (N * d) * ‖(algebraMap ℤ_[3] ℚ_[3] c)‖ ≤ ((3 : ℝ)⁻¹) ^ (N * d) * 1 :=
         mul_le_mul_of_nonneg_left hc1 (by positivity)
     _ = ((3 : ℝ)⁻¹) ^ (N * d) := mul_one _
     _ ≤ (3 : ℝ)⁻¹ ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num)
         (Nat.le_mul_of_pos_right N hd)
 have hn0 : Algebra.norm ℚ_[3] zL = 0 := by
   by_contra hne
   have hpos : 0 < ‖Algebra.norm ℚ_[3] zL‖ := norm_pos_iff.mpr hne
   obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (3 : ℝ)⁻¹ < 1)
   exact absurd (hb N) (not_le.mpr hN)
 have : zL = 0 := Algebra.norm_eq_zero_iff.mp hn0
 exact congrArg Subtype.val this
lemma Qrv {k : K0} (m : ℕ) (hm : ¬ 3 ∣ m) (hk : IsIntegral ℤ ((m : Q5) * (k : Q5))) :
   IsIntegral ℤ_[3] (tau k) := by
 have hk' : IsIntegral ℤ ((m : K0) * k) := by
   refine (isIntegral_algHom_iff ((IsScalarTower.toAlgHom ℚ K0 Q5).restrictScalars ℤ)
     Subtype.val_injective).mp ?_
   simpa using hk
 have h2 : IsIntegral ℤ_[3] (tau ((m : K0) * k)) := (hk'.map tau).tower_top
 rw [map_mul, map_natCast] at h2
 have hu : IsUnit (m : ℤ_[3]) := PadicInt.isUnit_iff.mpr
   (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm))
 obtain ⟨u, hu⟩ := hu.exists_left_inv
 have e : tau k = algebraMap ℤ_[3] Ω u * ((m : Ω) * tau k) := by
   rw [<- mul_assoc]
   have : algebraMap ℤ_[3] Ω u * (m : Ω) = 1 := by
     rw [<- map_natCast (algebraMap ℤ_[3] Ω), <- map_mul, hu, map_one]
   rw [this, one_mul]
 rw [e]; exact isIntegral_algebraMap.mul h2
lemma y_int {c : ℚ_[3]} (hc : ‖c‖ ≤ 1) : IsIntegral ℤ_[3] (algebraMap ℚ_[3] Ω c) := by
 set c' : ℤ_[3] := ⟨c, hc⟩
 have : algebraMap ℚ_[3] Ω c = algebraMap ℤ_[3] Ω c' := by
   rw [IsScalarTower.algebraMap_apply ℤ_[3] ℚ_[3] Ω]; rfl
 rw [this]; exact isIntegral_algebraMap
lemma Q3 {c : Z5} (hc : c ∈ Coef.Lam) : (c : Q5) ∈ K0 :=
 mem_algebraicClosure_iff.mpr (Coef.Qhc hc).isAlgebraic
lemma Qci {c : Z5} (hc : c ∈ Coef.Lam) :
   (c : Q5) ∈ IntermediateField.adjoin K0 (Set.range x) := Qk6 ⟨_, Q3 hc⟩
lemma Qez {c : Z5} (hc : c ∈ Coef.Lam) :
   IsIntegral ℤ_[3] (sig hx hy ⟨(c : Q5), Qci hc⟩) := by
 have e := Qs8 hx hy ⟨_, Q3 hc⟩
 rw [e]
 obtain ⟨m, hm, hi⟩ := hc
 exact Qrv m hm hi
section IntD
variable {P : Type} (p0 : P)
def IntD (z : P -> Z5) : Prop :=
 ∀ pt : P, ∃ h : ((z pt : Q5) - (z p0 : Q5)) ∈ IntermediateField.adjoin K0 (Set.range x),
   IsIntegral ℤ_[3] (sig hx hy ⟨_, h⟩)
lemma IntD_zero : IntD hx hy p0 (0 : P -> Z5) := by
 intro pt
 have h0 : (((0 : P -> Z5) pt : Z5) : Q5) - (((0 : P -> Z5) p0 : Z5) : Q5) = 0 := by simp
 refine ⟨h0 ▸ IntermediateField.zero_mem _, ?_⟩
 have e : (⟨_, h0 ▸ IntermediateField.zero_mem _⟩ : IntermediateField.adjoin K0 (Set.range x)) = 0 :=
   Subtype.ext h0
 rw [e, map_zero]; exact isIntegral_zero
lemma IntD_add {z w : P -> Z5} (hz : IntD hx hy p0 z) (hw : IntD hx hy p0 w) :
   IntD hx hy p0 (z + w) := by
 intro pt
 obtain ⟨h1, n1⟩ := hz pt
 obtain ⟨h2, n2⟩ := hw pt
 have hm : (((z + w) pt : Z5) : Q5) - (((z + w) p0 : Z5) : Q5)
     = ((z pt : Q5) - z p0) + ((w pt : Q5) - w p0) := by
   simp only [Pi.add_apply, PadicInt.coe_add]; ring
 refine ⟨hm ▸ IntermediateField.add_mem _ h1 h2, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.add_mem _ h1 h2⟩ : IntermediateField.adjoin K0 (Set.range x))
     = ⟨_, h1⟩ + ⟨_, h2⟩ := Subtype.ext hm
 rw [e, map_add]; exact n1.add n2
lemma IntD_neg {z : P -> Z5} (hz : IntD hx hy p0 z) : IntD hx hy p0 (-z) := by
 intro pt
 obtain ⟨h1, n1⟩ := hz pt
 have hm : (((-z) pt : Z5) : Q5) - (((-z) p0 : Z5) : Q5) = -((z pt : Q5) - z p0) := by
   simp only [Pi.neg_apply, PadicInt.coe_neg]; ring
 refine ⟨hm ▸ IntermediateField.neg_mem _ h1, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.neg_mem _ h1⟩ : IntermediateField.adjoin K0 (Set.range x))
     = -⟨_, h1⟩ := Subtype.ext hm
 rw [e, map_neg]; exact n1.neg
lemma IntD_smul {z : P -> Z5} (hz : IntD hx hy p0 z) {c : Z5} (hc : c ∈ Coef.Lam) :
   IntD hx hy p0 (c • z) := by
 intro pt
 obtain ⟨h1, n1⟩ := hz pt
 have hm : (((c • z) pt : Z5) : Q5) - (((c • z) p0 : Z5) : Q5)
     = (c : Q5) * ((z pt : Q5) - z p0) := by
   simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul]; ring
 refine ⟨hm ▸ IntermediateField.mul_mem _ (Qci hc) h1, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.mul_mem _ (Qci hc) h1⟩ :
     IntermediateField.adjoin K0 (Set.range x)) = ⟨_, Qci hc⟩ * ⟨_, h1⟩ := Subtype.ext hm
 rw [e, map_mul]; exact (Qez hx hy hc).mul n1
lemma const_of_div3 {z : P -> Z5}
   (hdiv : ∀ N : ℕ, ∃ w, IntD hx hy p0 w ∧ z = (3 : Z5) ^ N • w) : ∀ pt : P, z pt = z p0 := by
 intro pt
 obtain ⟨w0, hw0, hz0⟩ := hdiv 0
 rw [pow_zero, one_smul] at hz0
 subst hz0
 obtain ⟨h0, -⟩ := hw0 pt
 set d : IntermediateField.adjoin K0 (Set.range x) := ⟨_, h0⟩
 have hzero : sig hx hy d = 0 := by
   apply Qep
   intro N
   obtain ⟨w, hw, hzw⟩ := hdiv N
   obtain ⟨h1, h1n⟩ := hw pt
   refine ⟨_, h1n, ?_⟩
   have hd : d = (3 : IntermediateField.adjoin K0 (Set.range x)) ^ N * ⟨_, h1⟩ := by
     apply Subtype.ext
     simp only [d, hzw, Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow]
     have h3c : ((3 : Z5) : Q5) = 3 := by
       have : ((3 : ℕ) : Z5) = 3 := by norm_num
       rw [<- this, PadicInt.coe_natCast]; norm_num
     rw [h3c]; push_cast; ring_nf
     congr 1 <;> norm_cast
   rw [hd, map_mul, map_pow, map_ofNat]
 have hd0 : d = 0 := (sig hx hy).injective (by rw [hzero, map_zero])
 have := congrArg Subtype.val hd0
 simp only [d, ZeroMemClass.coe_zero, sub_eq_zero] at this
 exact Subtype.ext this
lemma IntD_purif {z : P -> Z5} (k : ℕ) (hz : IntD hx hy p0 (((5 : Z5) ^ k) • z)) :
   IntD hx hy p0 z := by
 intro pt
 obtain ⟨h1, n1⟩ := hz pt
 have h5c : ((5 : Z5) : Q5) = 5 := Coef.coe5
 have hm : ((z pt : Z5) : Q5) - ((z p0 : Z5) : Q5)
     = ((((5 : ℚ) ^ k)⁻¹ : ℚ) : Q5) * ((((((5 : Z5) ^ k) • z) pt : Z5) : Q5)
         - (((((5 : Z5) ^ k) • z) p0 : Z5) : Q5)) := by
   simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow, h5c]
   push_cast; field_simp
 have hq : ((((5 : ℚ) ^ k)⁻¹ : ℚ) : Q5) ∈ IntermediateField.adjoin K0 (Set.range x) :=
   SubfieldClass.ratCast_mem _ _
 refine ⟨hm ▸ IntermediateField.mul_mem _ hq h1, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.mul_mem _ hq h1⟩ : IntermediateField.adjoin K0 (Set.range x))
     = (⟨_, hq⟩ : IntermediateField.adjoin K0 (Set.range x)) * ⟨_, h1⟩ := Subtype.ext hm
 rw [e, map_mul]
 refine IsIntegral.mul ?_ n1
 have e2 : (⟨_, hq⟩ : IntermediateField.adjoin K0 (Set.range x)) = ((((5 : ℚ) ^ k)⁻¹ : ℚ) :
     IntermediateField.adjoin K0 (Set.range x)) := Subtype.ext (SubfieldClass.coe_ratCast _ _).symm
 rw [e2, map_ratCast]
 have hu : IsUnit ((5 : ℤ_[3]) ^ k) := (PadicInt.isUnit_iff.mpr
   (by have := (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 5)).mpr (by norm_num)
       simpa using this)).pow k
 obtain ⟨u, hu⟩ := hu.exists_left_inv
 have : (((((5 : ℚ) ^ k)⁻¹ : ℚ)) : Ω) = algebraMap ℤ_[3] Ω u := by
   have h5 : (algebraMap ℤ_[3] Ω (5 ^ k)) ≠ 0 := by
     rw [map_pow, map_ofNat]; exact pow_ne_zero _ (by norm_num)
   have : algebraMap ℤ_[3] Ω u * algebraMap ℤ_[3] Ω (5 ^ k) = 1 := by rw [<- map_mul, hu, map_one]
   rw [eq_inv_of_mul_eq_one_left this, map_pow, map_ofNat]; push_cast; ring
 rw [this]; exact isIntegral_algebraMap
end IntD
end Sig2
namespace GenL
instance f5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
variable {X : Type} (K : IntermediateField ℚ Q5)
def Qo8 (o : (X -> Z5) -> (X -> Z5)) : Prop :=
 ∀ x, ∃ c : X →₀ K, ∀ f : X -> Z5,
   ((o f x : Z5) : Q5) = c.sum (fun y a => (a : Q5) * (f y : Q5))
variable {K}
lemma kills (s : Setoid X) (T : Quotient s -> Z5)
   (hT : LinearIndependent K (fun c : Quotient s => (T c : Q5)))
   {o : (X -> Z5) -> (X -> Z5)} (ho : Qo8 K o)
   (h : o (fun x => T (Quotient.mk s x)) = 0)
   {f : X -> Z5} (hf : ∀ x y, s x y -> f x = f y) : o f = 0 := by
 classical
 funext x
 obtain ⟨c, hc⟩ := ho x
 set C : Quotient s →₀ K := Finsupp.mapDomain (Quotient.mk s) c
 have h0 := hc (fun x => T (Quotient.mk s x))
 rw [h, Pi.zero_apply, PadicInt.coe_zero] at h0
 have hC : C = 0 := by
   apply (linearIndependent_iff.mp hT) C
   rw [Finsupp.linearCombination_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])]
   rw [h0]
   refine Finsupp.sum_congr (fun y _ => ?_)
   rw [IntermediateField.smul_def, smul_eq_mul]
 have hfx := hc f
 set F : Quotient s -> Z5 := fun q => f q.out
 have hFf : ∀ y, f y = F (Quotient.mk s y) := fun y =>
   hf _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk s y)).symm)
 have : c.sum (fun y a => (a : Q5) * (f y : Q5))
     = C.sum (fun q a => (a : Q5) * (F q : Q5)) := by
   rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
   exact Finsupp.sum_congr (fun y _ => by rw [hFf])
 rw [hC, Finsupp.sum_zero_index] at this
 rw [this] at hfx
 exact Subtype.ext hfx
open MvPolynomial in
lemma lin_one {F A ι : Type} [Field F] [CommRing A] [Algebra F A] [DecidableEq ι] {x : ι -> A}
   (hx : AlgebraicIndependent F x) (s : Finset ι) (a : F) (b : ι -> F)
   (h : algebraMap F A a + ∑ j ∈ s, algebraMap F A (b j) * x j = 0) :
   a = 0 ∧ ∀ j ∈ s, b j = 0 := by
 set Q : MvPolynomial ι F := C a + ∑ j ∈ s, C (b j) * X j with hQdef
 have hQ : aeval x Q = 0 := by
   simp only [hQdef, map_add, map_mul, map_sum, aeval_X, aeval_C]; exact h
 have hQ0 : Q = 0 := (algebraicIndependent_iff_injective_aeval.1 hx) (by rw [hQ, map_zero])
 have hz' : ∀ j : ι, (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
   fun j => (Finsupp.single_ne_zero.mpr one_ne_zero).symm
 refine ⟨?_, ?_⟩
 . have key := congrArg (coeff 0) hQ0
   simp only [hQdef, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C, coeff_zero] at key
   simpa [hz'] using key
 . intro j hj
   have key := congrArg (coeff (Finsupp.single j 1)) hQ0
   simp only [hQdef, coeff_add, coeff_sum, coeff_C_mul, coeff_X', coeff_C, coeff_zero] at key
   simpa [hz', Finsupp.single_eq_single_iff, hj] using key
end GenL
namespace CC
open Sig2
variable {X : Type} (s : Setoid X)
def Inv (f : X -> Z5) : Prop := ∀ x y, s x y -> f x = f y
def Qa (o : (X -> Z5) -> (X -> Z5)) : Prop :=
 ∀ x, ∃ c : X →₀ Z5, (∀ y, c y ∈ Coef.Lam) ∧ ∀ f, o f x = c.sum (fun y a => a * f y)
lemma Qe0 {o : (X -> Z5) -> (X -> Z5)} (ho : Qa o) : GenL.Qo8 K0 o := by
 classical
 intro x
 obtain ⟨c, hcΛ, hc⟩ := ho x
 let g : Z5 -> K0 := fun a => if h : (a : Q5) ∈ K0 then ⟨_, h⟩ else 0
 have g0 : g 0 = 0 := by simp [g]; rfl
 refine ⟨c.mapRange g g0, fun f => ?_⟩
 rw [hc f, Finsupp.sum_mapRange_index (by simp)]
 rw [Finsupp.sum, Finsupp.sum, PadicInt.coe_sum]
 refine Finset.sum_congr rfl (fun y _ => ?_)
 have hy : ((c y : Z5) : Q5) ∈ K0 := Q3 (hcΛ y)
 simp [g, hy]
structure CData where
 O : Subring (Module.End Z5 (X -> Z5))
 ZB : AddSubgroup (X -> Z5)
 fin : ∀ o ∈ O, Qa o
 inv : ∀ o ∈ O, ∀ f, Inv s f -> Inv s (o f)
 ZB_O : ∀ o ∈ O, ∀ z ∈ ZB, o z ∈ ZB
 Qde : ∀ z ∈ ZB, Inv s z
 Qin : ∀ z ∈ ZB, ∀ x, ((z x : Z5) : Q5) ∈ K0
 one_mem : (fun _ => (1 : Z5)) ∈ ZB
 cO : Countable O
 sat : ∀ n : ℕ, ∀ o ∈ O, (∀ z ∈ ZB, ∀ x, ∃ v : Z5, o z x = 5 ^ n * v) →
   ∃ o' ∈ O, ∀ f, Inv s f -> ((5 : Z5) ^ n) • o' f = o f
variable {s} (D : CData s) (T : ℕ × Quotient s -> Z5)
def e (n : ℕ) : X -> Z5 := fun x => T (n, Quotient.mk s x)
def gen0 : Set (X -> Z5) := (D.ZB : Set (X -> Z5)) ∪ {v | ∃ o ∈ D.O, ∃ n, v = o (e T n)}
def Z0 : AddSubgroup (X -> Z5) :=
 CornerConcrete.purif (p := 5) (AddSubgroup.closure (gen0 D T))
lemma inv_e (n : ℕ) : Inv s (e T n) := fun x y h => by
 simp only [e]; rw [Quotient.sound h]
lemma Qmq : ∀ v ∈ AddSubgroup.closure (gen0 D T), Inv s v := by
 intro v hv
 induction hv using AddSubgroup.closure_induction with
 | mem v hv =>
   rcases hv with hv | ⟨o, ho, n, rfl⟩
   . exact D.Qde v hv
   . exact D.inv o ho _ (inv_e T n)
 | zero => intro x y _; rfl
 | add v w _ _ hv hw => intro x y h; simp [hv x y h, hw x y h]
 | neg v _ hv => intro x y h; simp [hv x y h]
lemma Qk7 {v : X -> Z5} (hv : v ∈ Z0 D T) : Inv s v := by
 obtain ⟨k, hk⟩ := hv
 intro x y h
 have := Qmq D T _ hk x y h
 simp only [Pi.smul_apply, smul_eq_mul] at this
 exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast (show (5 : ℕ) ≠ 0 by norm_num))) this
lemma Qo9 {o : Module.End Z5 (X -> Z5)} (ho : o ∈ D.O) :
   ∀ v ∈ AddSubgroup.closure (gen0 D T), o v ∈ AddSubgroup.closure (gen0 D T) := by
 intro v hv
 induction hv using AddSubgroup.closure_induction with
 | mem v hv =>
   apply AddSubgroup.subset_closure
   rcases hv with hv | ⟨o', ho', n, rfl⟩
   . exact Or.inl (D.ZB_O o ho v hv)
   . exact Or.inr ⟨o * o', D.O.mul_mem ho ho', n, rfl⟩
 | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
 | add v w _ _ hv hw => rw [map_add]; exact AddSubgroup.add_mem _ hv hw
 | neg v _ hv => rw [map_neg]; exact AddSubgroup.neg_mem _ hv
lemma O_Z0 {o : Module.End Z5 (X -> Z5)} (ho : o ∈ D.O) {v : X -> Z5} (hv : v ∈ Z0 D T) :
   o v ∈ Z0 D T := by
 obtain ⟨k, hk⟩ := hv
 refine ⟨k, ?_⟩
 rw [<- map_smul]
 exact Qo9 D T ho _ hk
lemma ZB_le : D.ZB ≤ Z0 D T :=
 fun v hv => CornerConcrete.Qc1 _ (AddSubgroup.subset_closure (Or.inl hv))
lemma e_mem (n : ℕ) : e T n ∈ Z0 D T :=
 CornerConcrete.Qc1 _ (AddSubgroup.subset_closure (Or.inr ⟨1, D.O.one_mem, n, rfl⟩))
lemma ann (n : ℕ) (hT : LinearIndependent K0 (fun c : Quotient s => (T (n, c) : Q5)))
   {o : Module.End Z5 (X -> Z5)} (ho : o ∈ D.O) (h : o (e T n) = 0) :
   ∀ w ∈ Z0 D T, o w = 0 := by
 intro w hw
 exact GenL.kills s (fun c => T (n, c)) hT (o := fun f => o f) (Qe0 (D.fin o ho)) h
   (Qk7 D T hw)
end CC
namespace GenAux
lemma Qc2 {α β : Type} (F : α →₀ Z5) (hF : ∀ a, F a ∈ Coef.Lam) (g : α -> β) (b : β) :
   Finsupp.mapDomain g F b ∈ Coef.Lam := by
 classical
 rw [Finsupp.mapDomain, Finsupp.sum_apply]
 refine Coef.Lam.sum_mem fun a _ => ?_
 show (Finsupp.single (g a) (F a)) b ∈ Coef.Lam
 rw [Finsupp.single_apply]; split_ifs
 . exact hF a
 . exact Coef.Lam.zero_mem
end GenAux
namespace CC
open Sig2
variable {X : Type} {s : Setoid X} (D : CData s) (T : ℕ × Quotient s -> Z5)
lemma Qpa (n : ℕ) (L : IntermediateField K0 Q5)
   (hT : AlgebraicIndependent L (fun c : Quotient s => (T (n, c) : Q5)))
   {o o' : (X -> Z5) -> (X -> Z5)} (ho : Qa o) (ho' : Qa o')
   {w : X -> Z5} (hw : ∀ x, ((w x : Z5) : Q5) ∈ L)
   (h : o (e T n) = o' w) : o (e T n) = 0 := by
 classical
 funext x
 obtain ⟨c, hcΛ, hc⟩ := ho x
 obtain ⟨c', hcΛ', hc'⟩ := ho' x
 have hK : ∀ a : Z5, a ∈ Coef.Lam -> ((a : Q5)) ∈ L := fun a ha =>
   L.algebraMap_mem (⟨_, Q3 ha⟩ : K0)
 have hv : ((o (e T n) x : Z5) : Q5) ∈ L := by
   rw [h, hc', Finsupp.sum, PadicInt.coe_sum]
   exact L.sum_mem fun y _ => by rw [PadicInt.coe_mul]; exact L.mul_mem (hK _ (hcΛ' y)) (hw y)
 set C : Quotient s →₀ Z5 := Finsupp.mapDomain (Quotient.mk s) c
 have hCΛ : ∀ q, C q ∈ Coef.Lam := fun q => GenAux.Qc2 c hcΛ _ q
 have hval : ((o (e T n) x : Z5) : Q5)
     = ∑ q ∈ C.support, algebraMap L Q5 (⟨(C q : Q5), hK _ (hCΛ q)⟩ : L) * (T (n, q) : Q5) := by
   have e1 : C.sum (fun q a => (a : Q5) * (T (n, q) : Q5))
       = c.sum (fun y a => (a : Q5) * (T (n, Quotient.mk s y) : Q5)) := by
     rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
   have e2 : ((o (e T n) x : Z5) : Q5)
       = c.sum (fun y a => (a : Q5) * (T (n, Quotient.mk s y) : Q5)) := by
     rw [hc]; simp [Finsupp.sum, PadicInt.coe_sum, e]
   rw [e2, <- e1]; rfl
 have key := GenL.lin_one hT C.support (-⟨_, hv⟩) (fun q => ⟨(C q : Q5), hK _ (hCΛ q)⟩) (by
   rw [map_neg, <- hval]; simp)
 have h0 : (⟨_, hv⟩ : L) = 0 := neg_eq_zero.mp key.1
 exact Subtype.ext (by simpa using congrArg Subtype.val h0)
end CC
namespace CC
open Sig2
variable {X : Type} {s : Setoid X} (D : CData s) (T : ℕ × Quotient s -> Z5)
def Wne (n : ℕ) : IntermediateField K0 Q5 :=
 IntermediateField.adjoin K0 ((fun k => (T k : Q5)) '' {k | k.1 ≠ n})
def Wlt (N : ℕ) : IntermediateField K0 Q5 :=
 IntermediateField.adjoin K0 ((fun k => (T k : Q5)) '' {k | k.1 < N})
lemma Qk8 {N N' : ℕ} (h : N ≤ N') : Wlt T N ≤ Wlt T N' :=
 IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun k hk => lt_of_lt_of_le hk h)
lemma Qn9 {N n : ℕ} (h : N ≤ n) : Wlt T N ≤ Wne T n :=
 IntermediateField.adjoin.mono _ _ _ (Set.image_mono fun k (hk : k.1 < N) => by
   show k.1 ≠ n; omega)
lemma Qqm (n : ℕ) (x : X) : ((e T n x : Z5) : Q5) ∈ Wlt T (n + 1) :=
 IntermediateField.subset_adjoin _ _ ⟨(n, Quotient.mk s x), by simp, rfl⟩
lemma Qqn {m n : ℕ} (h : m ≠ n) (x : X) : ((e T m x : Z5) : Q5) ∈ Wne T n :=
 IntermediateField.subset_adjoin _ _ ⟨(m, Quotient.mk s x), by simpa using h, rfl⟩
lemma Qjk (L : IntermediateField K0 Q5) {o : (X -> Z5) -> (X -> Z5)}
   (ho : Qa o) {w : X -> Z5} (hw : ∀ x, ((w x : Z5) : Q5) ∈ L) (x : X) :
   ((o w x : Z5) : Q5) ∈ L := by
 obtain ⟨c, hcΛ, hc⟩ := ho x
 rw [hc, Finsupp.sum, PadicInt.coe_sum]
 exact L.sum_mem fun y _ => by
   rw [PadicInt.coe_mul]
   exact L.mul_mem (L.algebraMap_mem (⟨_, Q3 (hcΛ y)⟩ : K0)) (hw y)
lemma vals {v : X -> Z5} (hv : v ∈ Z0 D T) : ∃ N, ∀ x, ((v x : Z5) : Q5) ∈ Wlt T N := by
 obtain ⟨k, hk⟩ := hv
 have hcl : ∀ u ∈ AddSubgroup.closure (gen0 D T), ∃ N, ∀ x, ((u x : Z5) : Q5) ∈ Wlt T N := by
   intro u hu
   induction hu using AddSubgroup.closure_induction with
   | mem u hu =>
     rcases hu with hu | ⟨o, ho, n, rfl⟩
     . exact ⟨0, fun x => (Wlt T 0).algebraMap_mem (⟨_, D.Qin u hu x⟩ : K0)⟩
     . exact ⟨n + 1, Qjk (Wlt T (n + 1)) (D.fin o ho) (Qqm T n)⟩
   | zero => exact ⟨0, fun x => by simp⟩
   | add u w _ _ hu hw =>
     obtain ⟨N, hN⟩ := hu; obtain ⟨N', hN'⟩ := hw
     refine ⟨max N N', fun x => ?_⟩
     rw [Pi.add_apply, PadicInt.coe_add]
     exact (Wlt T _).add_mem (Qk8 T (le_max_left N N') (hN x)) (Qk8 T (le_max_right N N') (hN' x))
   | neg u _ hu =>
     obtain ⟨N, hN⟩ := hu
     exact ⟨N, fun x => by rw [Pi.neg_apply, PadicInt.coe_neg]; exact (Wlt T N).neg_mem (hN x)⟩
 obtain ⟨N, hN⟩ := hcl _ hk
 refine ⟨N, fun x => ?_⟩
 have h := hN x
 simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow] at h
 have h5 : (((5 : ℕ) : Z5) : Q5) ^ k ≠ 0 := by
   rw [PadicInt.coe_natCast]; exact pow_ne_zero _ (by norm_num)
 have : ((v x : Z5) : Q5) = ((((5 : ℕ) : Z5) : Q5) ^ k)⁻¹ *
     (((((5 : ℕ) : Z5) : Q5) ^ k) * (v x : Q5)) := by
   rw [<- mul_assoc, inv_mul_cancel₀ h5, one_mul]
 rw [this]
 have h5m : (((5 : ℕ) : Z5) : Q5) ∈ Wlt T N := by
   rw [PadicInt.coe_natCast]
   have := (Wlt T N).algebraMap_mem (5 : K0); simpa using this
 exact (Wlt T N).mul_mem ((Wlt T N).inv_mem (pow_mem h5m k)) h
variable {T}
lemma Qhd (hT : AlgebraicIndependent K0 (fun k => (T k : Q5))) (n : ℕ) :
   AlgebraicIndependent (Wne T n) (fun c : Quotient s => (T (n, c) : Q5)) := by
 have h := ((AlgebraicIndependent.iff_adjoin_image {k : ℕ × Quotient s | k.1 ≠ n}).mp hT).2
 have h2 : AlgebraicIndependent (Algebra.adjoin K0 ((fun k => (T k : Q5)) '' {k | k.1 ≠ n}))
     (fun c : Quotient s => (T (n, c) : Q5)) :=
   h.comp (fun c => (⟨(n, c), by simp⟩ : ({k : ℕ × Quotient s | k.1 ≠ n}ᶜ : Set _)))
     (fun c c' hc => by simpa using congrArg (fun k : ({k : ℕ × Quotient s | k.1 ≠ n}ᶜ : Set _) => k.1.2) hc)
 exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h2
lemma Qc3 (hT : AlgebraicIndependent K0 (fun k => (T k : Q5))) (n : ℕ) :
   LinearIndependent K0 (fun c : Quotient s => (T (n, c) : Q5)) :=
 (hT.comp (fun c => (n, c)) (fun c c' h => by simpa using h)).linearIndependent
lemma free (hT : AlgebraicIndependent K0 (fun k => (T k : Q5))) {w : X -> Z5} (hw : w ∈ Z0 D T) :
   ∃ e' ∈ Z0 D T, (∀ o ∈ D.O, o e' = 0 -> ∀ w ∈ Z0 D T, o w = 0) ∧ Corner.Indep D.O e' w ∧
     Corner.Indep D.O e' (e T 0) := by
 obtain ⟨N, hN⟩ := vals D T hw
 set n := N + 1
 refine ⟨e T n, e_mem D T n, fun o ho h => ann D T n (Qc3 hT n) ho h, ?_, ?_⟩
 . intro o ho o' ho' h
   exact Qpa T n (Wne T n) (Qhd hT n) (D.fin o ho) (D.fin o' ho')
     (fun x => Qn9 T (by omega) (hN x)) h
 . intro o ho o' ho' h
   exact Qpa T n (Wne T n) (Qhd hT n) (D.fin o ho) (D.fin o' ho')
     (fun x => Qqn T (by omega) x) h
end CC
namespace CC
open Sig2
variable {X : Type} {s : Setoid X} (D : CData s) (T : ℕ × Quotient s -> Z5)
def Qcr (c : Z5) : Prop := ∃ q : ℚ, (c : Q5) = q
def Wall : IntermediateField K0 Q5 :=
 IntermediateField.adjoin K0 (Set.range (fun k => (T k : Q5)))
lemma Qhe (N : ℕ) : Wlt T N ≤ Wall T :=
 IntermediateField.adjoin.mono _ _ _ (Set.image_subset_range _ _)
abbrev Idx (X : Type) := (X -> Z5) ⊕ (ℕ -> Bool)
def GenT : Set (Idx X × (X -> Z5)) :=
 {g | (∃ w ∈ Z0 D T, ∃ o ∈ D.O, g = (Sum.inl w, o w)) ∨
      (∃ (b : ℕ -> Bool) (c : Z5), c • (fun _ => (1 : Z5)) ∈ D.ZB ∧ g = (Sum.inr b, c • (fun _ => (1 : Z5))))}
variable (π : Idx X -> Z5)
def Zc : AddSubgroup (X -> Z5) :=
 CornerConcrete.purif (p := 5) (CornerConcrete.genN π (Z0 D T) (GenT D T))
lemma Qih {y : X -> Z5} (hy : y ∈ Zc D T π) : Inv s y := by
 obtain ⟨k, hk⟩ := hy
 have hcl : ∀ u ∈ CornerConcrete.genN π (Z0 D T) (GenT D T), Inv s u := by
   intro u hu
   induction hu using AddSubgroup.closure_induction with
   | mem u hu =>
     rcases hu with hu | ⟨g, hg, rfl⟩
     . exact Qk7 D T hu
     . have : g.2 ∈ Z0 D T := by
         rcases hg with ⟨w, hw, o, ho, rfl⟩ | ⟨b, c, hc, rfl⟩
         . exact O_Z0 D T ho hw
         . exact ZB_le D T hc
       intro x y h; simp [Qk7 D T this x y h]
   | zero => intro x y _; rfl
   | add u w _ _ hu hw => intro x y h; simp [hu x y h, hw x y h]
   | neg u _ hu => intro x y h; simp [hu x y h]
 intro x y h
 have := hcl _ hk x y h
 simp only [Pi.smul_apply, smul_eq_mul] at this
 exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast (show (5 : ℕ) ≠ 0 by norm_num))) this
variable {T π}
lemma Qgp (hT : AlgebraicIndependent K0 (fun k => (T k : Q5)))
   (hπ : AlgebraicIndependent (Wall T) (fun j => (π j : Q5)))
   (φ : Zc D T π →+ Zc D T π) : ∃ o ∈ D.O, ∀ y : Zc D T π, ((φ y : Zc D T π) : X -> Z5) = o y := by
 classical
 refine CornerConcrete.Qid (Wall T) π hπ D.O (Z0 D T) (GenT D T) ?_ ?_ Sum.inl ?_ ?_
   (e T 0) (e_mem D T 0) (fun o ho h => ann D T 0 (Qc3 hT 0) ho h)
   (fun w hw => free D hT hw) ?_ φ
 ·
   intro z hz t
   obtain ⟨N, hN⟩ := vals D T hz
   exact ⟨⟨_, Qhe T N (hN t)⟩, rfl⟩
 . intro g hg
   rcases hg with ⟨w, hw, o, ho, rfl⟩ | ⟨b, c, hc, rfl⟩
   . exact O_Z0 D T ho hw
   . exact ZB_le D T hc
 . intro w hw
   exact Or.inl ⟨w, hw, 1, D.O.one_mem, rfl⟩
 . intro w hw z hz
   rcases hz with ⟨w', hw', o, ho, he⟩ | ⟨b, c, -, he⟩
   . simp only [Prod.mk.injEq, Sum.inl.injEq] at he
     obtain ⟨rfl, rfl⟩ := he
     exact ⟨o, ho, rfl⟩
   . simp at he
 ·
   intro n o ho hdiv
   have hZB : ∀ z ∈ D.ZB, ∀ x, ∃ v : Z5, o z x = 5 ^ n * v := by
     intro z hz x
     have hzZ : z ∈ CornerConcrete.purif (p := 5) (CornerConcrete.genN π (Z0 D T) (GenT D T)) :=
       CornerConcrete.Qc1 _ (AddSubgroup.subset_closure (Or.inl (ZB_le D T hz)))
     obtain ⟨y', -, hy'⟩ := hdiv z hzZ
     refine ⟨y' x, ?_⟩
     have := congrFun hy' x
     simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at this
     exact this.symm
   obtain ⟨o', ho', h'⟩ := D.sat n o ho hZB
   refine ⟨o', ho', fun y hy => ?_⟩
   have := h' y (Qih D T π hy)
   simpa using this
end CC
namespace CC
open Sig2 Cardinal
variable {X : Type} {s : Setoid X}
lemma Qeq {K A ι : Type} [Field K] [CommRing A] [Algebra K A] {x : ι -> A}
   (hx : AlgebraicIndependent K x) (c : ι -> K) (hc : ∀ i, c i ≠ 0) :
   AlgebraicIndependent K (fun i => algebraMap K A (c i) * x i) := by
 open MvPolynomial in
 rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
 set φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval (fun i => C (c i) * X i)
 set ψ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval (fun i => C (c i)⁻¹ * X i)
 have hψφ : ψ.comp φ = AlgHom.id K _ := by
   apply MvPolynomial.algHom_ext
   intro i
   rw [AlgHom.comp_apply, aeval_X, map_mul, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
     <- mul_assoc, <- C_mul, mul_inv_cancel₀ (hc i), C_1, one_mul, AlgHom.id_apply]
 have hφ : Function.Injective φ := by
   intro a b h
   have := congrArg ψ h
   rwa [<- AlgHom.comp_apply, <- AlgHom.comp_apply, hψφ] at this
 have hcomp : (aeval (fun i => algebraMap K A (c i) * x i) : MvPolynomial ι K →ₐ[K] A)
     = (aeval x).comp φ := by
   apply MvPolynomial.algHom_ext
   intro i
   rw [AlgHom.comp_apply, aeval_X, aeval_X, map_mul, aeval_C, aeval_X]
 rw [hcomp]
 exact hx.comp hφ
lemma Qii [Countable X] : #((ℕ × Quotient s) ⊕ Idx X) ≤ 𝔠 := by
 have h1 : #(ℕ × Quotient s) ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
 have h2 : #(X -> Z5) ≤ 𝔠 := by
   rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
   calc #Z5 ^ #X ≤ 𝔠 ^ #X := Cardinal.power_le_power_right (Found.Qfa 5)
     _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero Cardinal.mk_le_aleph0
     _ = 𝔠 := Cardinal.continuum_power_aleph0
 have h3 : #(ℕ -> Bool) = 𝔠 := by simp
 rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_sum, Cardinal.lift_id,
   Cardinal.lift_id, h3]
 calc #(ℕ × Quotient s) + (#(X -> Z5) + 𝔠) ≤ 𝔠 + (𝔠 + 𝔠) := add_le_add h1 (add_le_add h2 le_rfl)
   _ = 𝔠 := by rw [Cardinal.continuum_add_self, Cardinal.continuum_add_self]
lemma Qjl [Countable X] :
   ∃ (T : ℕ × Quotient s -> Z5) (π : Idx X -> Z5),
     AlgebraicIndependent ℚ (Sum.elim (fun k => (T k : Q5)) (fun j => (π j : Q5))) := by
 obtain ⟨g⟩ : Nonempty ((ℕ × Quotient s) ⊕ Idx X ↪ (ℕ -> Bool)) := by
   rw [<- Cardinal.le_def]; simpa using (Qii (s := s))
 obtain ⟨u, -, hu⟩ := Generic.Qbo 5 (F := ℚ)
 have hu' := hu.comp g g.injective
 have hk : ∀ i, ∃ k : ℕ, ‖u (g i)‖ ≤ (5 : ℝ) ^ k := fun i =>
   (pow_unbounded_of_one_lt _ (by norm_num)).imp fun _ h => h.le
 choose k hk using hk
 set v : (ℕ × Quotient s) ⊕ Idx X -> Q5 :=
   fun i => algebraMap ℚ Q5 ((5 : ℚ) ^ k i) * u (g i) with hv
 have hvi : AlgebraicIndependent ℚ v :=
   Qeq hu' (fun i => (5 : ℚ) ^ k i) (fun i => by positivity)
 have hnorm : ∀ i, ‖v i‖ ≤ 1 := by
   intro i
   simp only [hv, norm_mul, map_pow]
   have h5 : ‖algebraMap ℚ Q5 5‖ = (5 : ℝ)⁻¹ := by
     have := Padic.norm_p (p := 5); simpa using this
   rw [norm_pow, h5]
   calc (5 : ℝ)⁻¹ ^ k i * ‖u (g i)‖ ≤ (5 : ℝ)⁻¹ ^ k i * 5 ^ k i :=
         mul_le_mul_of_nonneg_left (hk i) (by positivity)
     _ = 1 := by rw [<- mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
 refine ⟨fun k => ⟨v (Sum.inl k), hnorm _⟩, fun j => ⟨v (Sum.inr j), hnorm _⟩, ?_⟩
 convert hvi using 1
 funext i; cases i <;> rfl
variable {T : ℕ × Quotient s -> Z5} {π : Idx X -> Z5}
 (h : AlgebraicIndependent ℚ (Sum.elim (fun k => (T k : Q5)) (fun j => (π j : Q5))))
include h
lemma hT_of : AlgebraicIndependent K0 (fun k => (T k : Q5)) :=
 (h.extendScalars K0).comp Sum.inl Sum.inl_injective
lemma hπ_of : AlgebraicIndependent (Wall T) (fun j => (π j : Q5)) := by
 set x := Sum.elim (fun k => (T k : Q5)) (fun j => (π j : Q5))
 have h' : AlgebraicIndependent K0 x := h.extendScalars K0
 have h1 := ((AlgebraicIndependent.iff_adjoin_image (Set.range Sum.inl)).mp h').2
 have h2 : AlgebraicIndependent (Algebra.adjoin K0 (x '' Set.range Sum.inl)) (fun j => (π j : Q5)) :=
   h1.comp (fun j => (⟨Sum.inr j, by simp⟩ : ((Set.range (Sum.inl : ℕ × Quotient s -> (ℕ × Quotient s) ⊕ Idx X))ᶜ : Set _)))
     (fun j j' hj => by simpa using congrArg Subtype.val hj)
 have h3 := IntermediateField.algebraicIndependent_adjoin_iff.mpr h2
 have hset : x '' Set.range Sum.inl = Set.range (fun k => (T k : Q5)) := by
   rw [<- Set.range_comp]; rfl
 rw [hset] at h3
 exact h3
end CC
namespace CC
open Sig2
variable {X : Type} {s : Setoid X} (D : CData s)
structure Qbw : Prop where
 eps : ∀ o ∈ D.O, ∃ q : Z5, o (fun _ => 1) = q • (fun _ => (1 : Z5))
 const : ∀ c, Qcr c -> c • (fun _ => (1 : Z5)) ∈ D.ZB
 diff : ∀ z ∈ D.ZB, ∀ x y, z x - z y ∈ Coef.Lam
variable {D} (E : Qbw D) (T : ℕ × Quotient s -> Z5) (π : Idx X -> Z5)
lemma Qft {a b : Z5} (ha : Qcr a) (hb : Qcr b) : Qcr (a * b) := by
 obtain ⟨q, hq⟩ := ha; obtain ⟨r, hr⟩ := hb
 exact ⟨q * r, by rw [PadicInt.coe_mul, hq, hr]; push_cast; ring⟩
include E in
lemma Qs9 {o : Module.End Z5 (X -> Z5)} (ho : o ∈ D.O) :
   ∀ u ∈ CornerConcrete.genN π (Z0 D T) (GenT D T), o u ∈ CornerConcrete.genN π (Z0 D T) (GenT D T) := by
 intro u hu
 induction hu using AddSubgroup.closure_induction with
 | mem u hu =>
   apply AddSubgroup.subset_closure
   rcases hu with hu | ⟨g, hg, rfl⟩
   . exact Or.inl (O_Z0 D T ho hu)
   . right
     rw [map_smul]
     rcases hg with ⟨w, hw, o', ho', rfl⟩ | ⟨b, c, hcZ, rfl⟩
     . exact ⟨(Sum.inl w, (o * o') w), Or.inl ⟨w, hw, o * o', D.O.mul_mem ho ho', rfl⟩, rfl⟩
     . obtain ⟨q, hoq⟩ := E.eps o ho
       have hmem : (c * q) • (fun _ => (1 : Z5)) ∈ D.ZB := by
         have := D.ZB_O o ho _ hcZ
         rwa [map_smul, hoq, smul_smul] at this
       refine ⟨(Sum.inr b, (c * q) • (fun _ => (1 : Z5))), Or.inr ⟨b, c * q, hmem, rfl⟩, ?_⟩
       simp only
       rw [map_smul, hoq, smul_smul, smul_smul, smul_smul, mul_assoc]
 | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
 | add u w _ _ hu hw => rw [map_add]; exact AddSubgroup.add_mem _ hu hw
 | neg u _ hu => rw [map_neg]; exact AddSubgroup.neg_mem _ hu
include E in
lemma O_Zc {o : Module.End Z5 (X -> Z5)} (ho : o ∈ D.O) {y : X -> Z5} (hy : y ∈ Zc D T π) :
   o y ∈ Zc D T π := by
 obtain ⟨k, hk⟩ := hy
 exact ⟨k, by rw [<- map_smul]; exact Qs9 E T π ho _ hk⟩
end CC
namespace CC
open Sig2
variable {X : Type} {s : Setoid X} (D : CData s) (T : ℕ × Quotient s -> Z5) (π : Idx X -> Z5)
def xfam : (ℕ × Quotient s) ⊕ Idx X -> Q5 := Sum.elim (fun k => (T k : Q5)) (fun j => (π j : Q5))
variable {T π} (hx : AlgebraicIndependent ℚ (xfam T π)) {y : (ℕ × Quotient s) ⊕ Idx X -> ℚ_[3]}
 (hy : AlgebraicIndependent ℚ y) (hyn : ∀ i, ‖y i‖ ≤ 1)
def Good (a : Q5) : Prop :=
 ∃ h : a ∈ IntermediateField.adjoin K0 (Set.range (xfam T π)), IsIntegral ℤ_[3] (sig hx hy ⟨a, h⟩)
lemma Qk9 {a b : Q5} (ha : Good hx hy a) (hb : Good hx hy b) : Good hx hy (a + b) := by
 obtain ⟨h1, n1⟩ := ha; obtain ⟨h2, n2⟩ := hb
 refine ⟨IntermediateField.add_mem _ h1 h2, ?_⟩
 have e : (⟨a + b, IntermediateField.add_mem _ h1 h2⟩ : IntermediateField.adjoin K0 (Set.range (xfam T π)))
     = ⟨a, h1⟩ + ⟨b, h2⟩ := rfl
 rw [e, map_add]; exact n1.add n2
lemma Qqo {a b : Q5} (ha : Good hx hy a) (hb : Good hx hy b) : Good hx hy (a * b) := by
 obtain ⟨h1, n1⟩ := ha; obtain ⟨h2, n2⟩ := hb
 refine ⟨IntermediateField.mul_mem _ h1 h2, ?_⟩
 have e : (⟨a * b, IntermediateField.mul_mem _ h1 h2⟩ : IntermediateField.adjoin K0 (Set.range (xfam T π)))
     = ⟨a, h1⟩ * ⟨b, h2⟩ := rfl
 rw [e, map_mul]; exact n1.mul n2
lemma Qqp {a : Q5} (ha : Good hx hy a) : Good hx hy (-a) := by
 obtain ⟨h1, n1⟩ := ha
 refine ⟨IntermediateField.neg_mem _ h1, ?_⟩
 have e : (⟨-a, IntermediateField.neg_mem _ h1⟩ : IntermediateField.adjoin K0 (Set.range (xfam T π)))
     = -⟨a, h1⟩ := rfl
 rw [e, map_neg]; exact n1.neg
lemma good_zero : Good hx hy 0 :=
 ⟨IntermediateField.zero_mem _, by
   have e : (⟨0, IntermediateField.zero_mem _⟩ : IntermediateField.adjoin K0 (Set.range (xfam T π))) = 0 := rfl
   rw [e, map_zero]; exact isIntegral_zero⟩
lemma Qla {c : Z5} (hc : c ∈ Coef.Lam) : Good hx hy (c : Q5) :=
 ⟨Qci hc, Qez hx hy hc⟩
include hyn in
lemma Qlb (i : (ℕ × Quotient s) ⊕ Idx X) : Good hx hy (xfam T π i) :=
 ⟨Qfb i, by rw [sig_gen]; exact y_int (hyn i)⟩
lemma Qqq {ι : Type} (t : Finset ι) (f : ι -> Q5) (hf : ∀ i ∈ t, Good hx hy (f i)) :
   Good hx hy (∑ i ∈ t, f i) :=
 Finset.sum_induction f (Good hx hy) (fun _ _ => Qk9 hx hy) (good_zero hx hy) hf
def ValG (v : X -> Z5) : Prop := ∀ x, Good hx hy ((v x : Z5) : Q5)
include hyn in
lemma Qta (n : ℕ) : ValG hx hy (e T n) := fun x => by
 have := Qlb hx hy hyn (Sum.inl (n, Quotient.mk s x)); simpa [xfam, e] using this
lemma Qmr {o : (X -> Z5) -> (X -> Z5)} (ho : Qa o) {v : X -> Z5}
   (hv : ValG hx hy v) : ValG hx hy (o v) := by
 intro x
 obtain ⟨c, hcΛ, hc⟩ := ho x
 rw [hc, Finsupp.sum, PadicInt.coe_sum]
 exact Qqq hx hy _ _ fun y _ => by rw [PadicInt.coe_mul]; exact Qqo hx hy (Qla hx hy (hcΛ y)) (hv y)
variable (p0 : X)
lemma Qlc {v : X -> Z5} (hv : ValG hx hy v) : IntD hx hy p0 v := by
 intro pt
 have hg := Qk9 hx hy (hv pt) (Qqp hx hy (hv p0))
 rw [<- sub_eq_add_neg] at hg
 exact hg
lemma Qld {v : X -> Z5} (hv : ∀ x y, v x - v y ∈ Coef.Lam) : IntD hx hy p0 v := by
 intro pt
 obtain ⟨h, n⟩ := Qla hx hy (hv pt p0)
 refine ⟨by simpa using h, ?_⟩
 convert n using 3; simp
include hyn in
lemma Qkp (i : Idx X) {v : X -> Z5} (hv : IntD hx hy p0 v) : IntD hx hy p0 (π i • v) := by
 intro pt
 obtain ⟨h1, n1⟩ := hv pt
 obtain ⟨hg, ng⟩ := Qlb hx hy hyn (Sum.inr i)
 have hm : (((π i • v) pt : Z5) : Q5) - (((π i • v) p0 : Z5) : Q5)
     = xfam T π (Sum.inr i) * ((v pt : Q5) - v p0) := by
   simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, xfam, Sum.elim_inr]; ring
 refine ⟨hm ▸ IntermediateField.mul_mem _ hg h1, ?_⟩
 have e : (⟨_, hm ▸ IntermediateField.mul_mem _ hg h1⟩ : IntermediateField.adjoin K0 (Set.range (xfam T π)))
     = ⟨_, hg⟩ * ⟨_, h1⟩ := Subtype.ext hm
 rw [e, map_mul]; exact ng.mul n1
end CC
namespace CC
open Sig2
variable {X : Type} {s : Setoid X} {D : CData s} (E : Qbw D) {T : ℕ × Quotient s -> Z5}
 {π : Idx X -> Z5} (hx : AlgebraicIndependent ℚ (xfam T π)) {y : (ℕ × Quotient s) ⊕ Idx X -> ℚ_[3]}
 (hy : AlgebraicIndependent ℚ y) (hyn : ∀ i, ‖y i‖ ≤ 1) (p0 : X)
lemma Qj8 {v : X -> Z5} (k : ℕ) (h : IntD hx hy p0 ((((5 : ℕ) : Z5) ^ k) • v)) :
   IntD hx hy p0 v :=
 IntD_purif hx hy p0 k (by simpa using h)
include E hyn in
lemma Qnk {v : X -> Z5} (hv : v ∈ Z0 D T) : IntD hx hy p0 v := by
 obtain ⟨k, hk⟩ := hv
 apply Qj8 hx hy p0 k
 revert hk
 generalize (((5 : ℕ) : Z5) ^ k) • v = u'
 intro hk
 induction hk using AddSubgroup.closure_induction with
 | mem u hu =>
   rcases hu with hu | ⟨o, ho, n, rfl⟩
   . exact Qld hx hy p0 (E.diff u hu)
   . exact Qlc hx hy p0 (Qmr hx hy (D.fin o ho) (Qta hx hy hyn n))
 | zero => exact IntD_zero hx hy p0
 | add u w _ _ hu hw => exact IntD_add hx hy p0 hu hw
 | neg u _ hu => exact IntD_neg hx hy p0 hu
include E hyn in
lemma Qnl {v : X -> Z5} (hv : v ∈ Zc D T π) : IntD hx hy p0 v := by
 obtain ⟨k, hk⟩ := hv
 apply Qj8 hx hy p0 k
 revert hk
 generalize (((5 : ℕ) : Z5) ^ k) • v = u'
 intro hk
 induction hk using AddSubgroup.closure_induction with
 | mem u hu =>
   rcases hu with hu | ⟨g, hg, rfl⟩
   . exact Qnk E hx hy hyn p0 hu
   . have hg2 : g.2 ∈ Z0 D T := by
       rcases hg with ⟨w, hw, o, ho, rfl⟩ | ⟨b, c, hc, rfl⟩
       . exact O_Z0 D T ho hw
       . exact ZB_le D T hc
     exact Qkp hx hy hyn p0 g.1 (Qnk E hx hy hyn p0 hg2)
 | zero => exact IntD_zero hx hy p0
 | add u w _ _ hu hw => exact IntD_add hx hy p0 hu hw
 | neg u _ hu => exact IntD_neg hx hy p0 hu
include E hx hy hyn in
lemma Qhx {z : X -> Z5}
   (hdiv : ∀ N : ℕ, ∃ w ∈ Zc D T π, z = (3 : Z5) ^ N • w) : ∀ pt, z pt = z p0 :=
 const_of_div3 hx hy p0 fun N => by
   obtain ⟨w, hw, hzw⟩ := hdiv N
   exact ⟨w, Qnl E hx hy hyn p0 hw, hzw⟩
end CC
namespace CC
open Sig2 Cardinal
variable {X : Type} {s : Setoid X}
lemma Qqr [Countable X] :
   ∃ y : (ℕ × Quotient s) ⊕ Idx X -> ℚ_[3], AlgebraicIndependent ℚ y ∧ ∀ i, ‖y i‖ ≤ 1 := by
 obtain ⟨g⟩ : Nonempty ((ℕ × Quotient s) ⊕ Idx X ↪ (ℕ -> Bool)) := by
   rw [<- Cardinal.le_def]; simpa using (Qii (s := s))
 obtain ⟨u, -, hu⟩ := Generic.Qbo 3 (F := ℚ)
 have hu' := hu.comp g g.injective
 have hk : ∀ i, ∃ k : ℕ, ‖u (g i)‖ ≤ (3 : ℝ) ^ k := fun i =>
   (pow_unbounded_of_one_lt _ (by norm_num)).imp fun _ h => h.le
 choose k hk using hk
 refine ⟨fun i => algebraMap ℚ ℚ_[3] ((3 : ℚ) ^ k i) * u (g i),
   Qeq hu' (fun i => (3 : ℚ) ^ k i) (fun i => by positivity), fun i => ?_⟩
 simp only [norm_mul, map_pow]
 have h3 : ‖algebraMap ℚ ℚ_[3] 3‖ = (3 : ℝ)⁻¹ := by
   have := Padic.norm_p (p := 3); simpa using this
 rw [norm_pow, h3]
 calc (3 : ℝ)⁻¹ ^ k i * ‖u (g i)‖ ≤ (3 : ℝ)⁻¹ ^ k i * 3 ^ k i :=
       mul_le_mul_of_nonneg_left (hk i) (by positivity)
   _ = 1 := by rw [<- mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
variable (D : CData s) (T : ℕ × Quotient s -> Z5) (π : Idx X -> Z5)
def one : X -> Z5 := fun _ => 1
def Dp : AddSubgroup Z5 where
 carrier := {c | ∀ q : Z5, Qcr q -> (q * c) • one ∈ Zc D T π}
 zero_mem' := fun q _ => by simp
 add_mem' := by
   intro a b ha hb q hq
   rw [mul_add, add_smul]; exact AddSubgroup.add_mem _ (ha q hq) (hb q hq)
 neg_mem' := by
   intro a ha q hq
   rw [mul_neg, neg_smul]; exact AddSubgroup.neg_mem _ (ha q hq)
variable {D}
lemma Qrw {y : X -> Z5} (k : ℕ) (h : ((5 : Z5) ^ k) • y ∈ Zc D T π) : y ∈ Zc D T π := by
 have h' : ((((5 : ℕ) : Z5)) ^ k) • y ∈ Zc D T π := by simpa using h
 exact CornerConcrete.Qic _ k y h'
lemma Qfu : Z0 D T ≤ Zc D T π :=
 fun v hv => CornerConcrete.Qc1 _ (AddSubgroup.subset_closure (Or.inl hv))
lemma Qd2 {d : Z5} (hd : d ∈ Dp D T π) {q : Z5} (hq : Qcr q) : q * d ∈ Dp D T π :=
 fun r hr => by rw [<- mul_assoc]; exact hd _ (Qft hr hq)
lemma Qij {d : Z5} (hd : d ∈ Dp D T π) : d • one ∈ Zc D T π := by
 have := hd 1 ⟨1, by simp⟩; simpa using this
lemma Qik (n : ℤ) : Qcr (n : Z5) := ⟨n, by simp⟩
lemma Qgb (E : Qbw D) {q : Z5} (hq : Qcr q) : q • one ∈ Zc D T π :=
 Qfu T π (ZB_le D T (E.const q hq))
lemma Qd3 (E : Qbw D) (n : ℤ) : (n : Z5) ∈ Dp D T π :=
 fun q hq => Qgb T π E (Qft hq (Qik n))
lemma Qfc (E : Qbw D) {d : Z5} (hd : d ∈ Dp D T π) :
   ∃ n : ℤ, ∃ d' ∈ Dp D T π, d = n + 5 * d' := by
 have h := PadicInt.appr_spec 1 d
 rw [Ideal.mem_span_singleton] at h
 obtain ⟨d', hd'⟩ := h
 have hdd : d = ((d.appr 1 : ℕ) : Z5) + 5 * d' := by
   rw [<- sub_eq_iff_eq_add']; simpa using hd'
 refine ⟨d.appr 1, d', fun q hq => ?_, by push_cast; linear_combination hdd⟩
 apply Qrw T π 1
 have e : ((5 : Z5) ^ 1) • ((q * d') • one : X -> Z5)
     = (q * d) • one - (q * ((d.appr 1 : ℕ) : Z5)) • one := by
   rw [smul_smul, <- sub_smul]; congr 1; linear_combination -q * hdd
 rw [e]
 refine AddSubgroup.sub_mem _ (hd q hq) (Qgb T π E (Qft hq ?_))
 exact_mod_cast Qik (d.appr 1)
lemma Qpb (E : Qbw D) (b : ℕ -> Bool) : π (Sum.inr b) ∈ Dp D T π := by
 intro q hq
 apply CornerConcrete.Qc1
 apply AddSubgroup.subset_closure
 refine Or.inr ⟨(Sum.inr b, q • one), Or.inr ⟨b, q, E.const q hq, rfl⟩, ?_⟩
 simp only; rw [smul_smul, mul_comm]
lemma Qfd (E : Qbw D) (hπi : Function.Injective π) : #(Dp D T π) = 𝔠 := by
 apply le_antisymm
 . exact (Cardinal.mk_subtype_le _).trans (Found.Qfa 5)
 . have hinj : Function.Injective (fun b : ℕ -> Bool => (⟨π (Sum.inr b), Qpb T π E b⟩ : Dp D T π)) :=
     fun b b' h => Sum.inr_injective (hπi (congrArg Subtype.val h))
   simpa using Cardinal.mk_le_of_injective hinj
lemma Qms (E : Qbw D)
   (hsc : ∀ c ∈ Coef.Lam, (c • (1 : Module.End Z5 (X -> Z5))) ∈ D.O)
   {c : Z5} (hc : ∀ m : ℕ, ∃ w ∈ Zc D T π, c • one = ((3 : Z5) ^ m) • w) : c ∈ Dp D T π := by
 intro q hq
 obtain ⟨r, hr⟩ := hq
 set β := r.den.factorization 3
 set b' := r.den / 3 ^ β
 have hden : 3 ^ β * b' = r.den := Nat.ordProj_mul_ordCompl_eq_self r.den 3
 have hb' : ¬ 3 ∣ b' := Nat.not_dvd_ordCompl Nat.prime_three r.den_ne_zero
 set lam : Z5 := (3 : Z5) ^ β * q
 have hlam : lam ∈ Coef.Lam := by
   refine ⟨b', hb', ?_⟩
   have e : ((b' : ℕ) : Q5) * ((lam : Z5) : Q5) = ((r.num : ℤ) : Q5) := by
     simp only [lam, PadicInt.coe_mul, PadicInt.coe_pow, hr]
     have h3 : ((3 : Z5) : Q5) = 3 := by
       have : ((3 : ℕ) : Z5) = 3 := by norm_num
       rw [<- this, PadicInt.coe_natCast]; norm_num
     rw [h3, <- mul_assoc, mul_comm ((b' : ℕ) : Q5)]
     have h1 : (3 : Q5) ^ β * ((b' : ℕ) : Q5) = ((r.den : ℕ) : Q5) := by
       rw [<- hden]; push_cast; ring
     rw [h1]
     have h2 : ((r.den : ℚ) * r : ℚ) = (r.num : ℚ) := Rat.den_mul_eq_num r
     have h3' := congrArg (fun t : ℚ => (t : Q5)) h2
     push_cast at h3'
     exact h3'
   rw [e]; exact isIntegral_algebraMap
 obtain ⟨w, hw, hcw⟩ := hc β
 have hlw : lam • w ∈ Zc D T π := by
   have := O_Zc E T π (hsc lam hlam) hw
   simpa using this
 have h3ne : ((3 : Z5) ^ β) ≠ 0 := pow_ne_zero _ (by
   have : ((3 : ℕ) : Z5) ≠ 0 := by exact_mod_cast (show (3 : ℕ) ≠ 0 by norm_num)
   simpa using this)
 have key : ((3 : Z5) ^ β) • ((q * c) • one : X -> Z5) = ((3 : Z5) ^ β) • (lam • w) := by
   rw [smul_comm _ lam w, <- hcw, smul_smul, smul_smul]
   congr 1; simp only [lam]; ring
 have := smul_right_injective (X -> Z5) h3ne key
 rw [this]; exact hlw
end CC
namespace CC
open Sig2
variable {X : Type} {s : Setoid X} {D : CData s} {T : ℕ × Quotient s -> Z5}
def TLin (T : ℕ × Quotient s -> Z5) (a : Q5) : Prop :=
 ∃ G : (ℕ × Quotient s) →₀ K0, a = G.sum (fun k b => (b : Q5) * (T k : Q5))
lemma Qle {a b : Q5} (ha : TLin T a) (hb : TLin T b) : TLin T (a + b) := by
 obtain ⟨G, rfl⟩ := ha; obtain ⟨H, rfl⟩ := hb
 exact ⟨G + H, by rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]⟩
lemma Qlf {a : Q5} (ha : TLin T a) : TLin T (-a) := by
 obtain ⟨G, rfl⟩ := ha
 exact ⟨-G, by rw [Finsupp.sum_neg_index (by simp)]; simp [Finsupp.sum, Finset.sum_neg_distrib]⟩
lemma Qj9 : TLin T 0 := ⟨0, by simp⟩
lemma Qqs {a b : Q5} (ha : TLin T a) (hb : TLin T b) : TLin T (a - b) := by
 rw [sub_eq_add_neg]; exact Qle ha (Qlf hb)
lemma Qrx {o : (X -> Z5) -> (X -> Z5)} (ho : Qa o) (n : ℕ) (x : X) :
   TLin T ((o (e T n) x : Z5) : Q5) := by
 classical
 obtain ⟨c, hc⟩ := Qe0 ho x
 refine ⟨Finsupp.mapDomain (fun y => (n, Quotient.mk s y)) c, ?_⟩
 rw [hc, Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
 rfl
lemma Qry (hT : AlgebraicIndependent K0 (fun k => (T k : Q5))) {a : Q5} (ha : TLin T a)
   (hK : a ∈ K0) : a = 0 := by
 classical
 obtain ⟨G, rfl⟩ := ha
 have key := GenL.lin_one hT G.support (-⟨_, hK⟩) (fun k => G k) (by
   rw [map_neg]; simp [Finsupp.sum])
 have := congrArg Subtype.val (neg_eq_zero.mp key.1)
 simpa using this
lemma Qmt {v : X -> Z5} (hv : v ∈ AddSubgroup.closure (gen0 D T)) :
   ∃ zB ∈ D.ZB, ∀ x, TLin T (((v x : Z5) : Q5) - ((zB x : Z5) : Q5)) := by
 induction hv using AddSubgroup.closure_induction with
 | mem v hv =>
   rcases hv with hv | ⟨o, ho, n, rfl⟩
   . exact ⟨v, hv, fun x => by simpa using (Qj9 (T := T))⟩
   . exact ⟨0, D.ZB.zero_mem, fun x => by simpa using Qrx (D.fin o ho) n x⟩
 | zero => exact ⟨0, D.ZB.zero_mem, fun x => by simpa using (Qj9 (T := T))⟩
 | add v w _ _ hv hw =>
   obtain ⟨a, ha, hA⟩ := hv; obtain ⟨b, hb, hB⟩ := hw
   refine ⟨a + b, D.ZB.add_mem ha hb, fun x => ?_⟩
   have := Qle (hA x) (hB x)
   convert this using 1; simp only [Pi.add_apply, PadicInt.coe_add]; ring
 | neg v _ hv =>
   obtain ⟨a, ha, hA⟩ := hv
   refine ⟨-a, D.ZB.neg_mem ha, fun x => ?_⟩
   have := Qlf (hA x)
   convert this using 1; simp only [Pi.neg_apply, PadicInt.coe_neg]; ring
variable (E : Qbw D)
include E
lemma vt_Z0 (hT : AlgebraicIndependent K0 (fun k => (T k : Q5))) {v : X -> Z5} (hv : v ∈ Z0 D T)
   (x0 : X) (hd : ∀ x, ((v x : Z5) : Q5) - ((v x0 : Z5) : Q5) ∈ K0) :
   ∃ zB ∈ D.ZB, ∃ k : ℕ, ∀ x, ((5 : Q5) ^ k) * (((v x : Z5) : Q5) - ((v x0 : Z5) : Q5))
     = ((zB x : Z5) : Q5) - ((zB x0 : Z5) : Q5) := by
 obtain ⟨k, hk⟩ := hv
 obtain ⟨zB, hzB, hrep⟩ := Qmt hk
 refine ⟨zB, hzB, k, fun x => ?_⟩
 have h5g : ∀ y, ((((((5 : ℕ) : Z5) ^ k • v) y : Z5)) : Q5) = (5 : Q5) ^ k * (v y : Q5) := by
   intro y
   simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
   push_cast; ring
 have h5 := h5g x
 have hdiff := Qqs (hrep x) (hrep x0)
 have hdB : ((zB x : Z5) : Q5) - ((zB x0 : Z5) : Q5) ∈ K0 := by
   have := Q3 (E.diff zB hzB x x0); simpa using this
 have hK : ((((((5 : ℕ) : Z5) ^ k • v) x : Z5) : Q5) - ((zB x : Z5) : Q5))
     - (((((((5 : ℕ) : Z5) ^ k • v) x0 : Z5) : Q5) - ((zB x0 : Z5) : Q5))) ∈ K0 := by
   have e : ((((((5 : ℕ) : Z5) ^ k • v) x : Z5) : Q5) - ((zB x : Z5) : Q5))
       - (((((((5 : ℕ) : Z5) ^ k • v) x0 : Z5) : Q5) - ((zB x0 : Z5) : Q5)))
       = (5 : Q5) ^ k * (((v x : Z5) : Q5) - ((v x0 : Z5) : Q5))
         - (((zB x : Z5) : Q5) - ((zB x0 : Z5) : Q5)) := by
     rw [h5, h5g x0]; ring
   rw [e]
   have h5K : (5 : Q5) ∈ K0 := by
     have := K0.algebraMap_mem (5 : ℚ); simpa using this
   exact K0.sub_mem (K0.mul_mem (pow_mem h5K k) (hd x)) hdB
 have h0 := Qry hT hdiff hK
 rw [h5, h5g x0] at h0
 linear_combination h0
end CC
namespace CC
open Sig2
variable {X : Type} {s : Setoid X} {D : CData s} {T : ℕ × Quotient s -> Z5} {π : Idx X -> Z5}
lemma coeffG_le (j : Idx X) : CornerConcrete.Qdc (GenT D T) j ≤ Z0 D T := by
 rw [CornerConcrete.Qdc, AddSubgroup.closure_le]
 rintro z hz
 rcases hz with ⟨w, hw, o, ho, he⟩ | ⟨b, c, hc, he⟩
 . simp only [Prod.mk.injEq] at he; rw [he.2]; exact O_Z0 D T ho hw
 . simp only [Prod.mk.injEq] at he; rw [he.2]; exact ZB_le D T hc
variable (E : Qbw D)
include E
lemma vt (hT : AlgebraicIndependent K0 (fun k => (T k : Q5)))
   (hπ : AlgebraicIndependent (Wall T) (fun j => (π j : Q5)))
   {z : X -> Z5} (hz : z ∈ Zc D T π) (x0 : X)
   (hd : ∀ x, ((z x : Z5) : Q5) - ((z x0 : Z5) : Q5) ∈ K0) :
   ∃ zB ∈ D.ZB, ∃ k : ℕ, ∀ x, ((5 : Q5) ^ k) * (((z x : Z5) : Q5) - ((z x0 : Z5) : Q5))
     = ((zB x : Z5) : Q5) - ((zB x0 : Z5) : Q5) := by
 classical
 obtain ⟨k, hk⟩ := hz
 obtain ⟨z0, hz0, c, hc, hEq⟩ := CornerConcrete.Qfs π (Z0 D T) (GenT D T) hk
 have h5g : ∀ y, ((((((5 : ℕ) : Z5) ^ k • z) y : Z5)) : Q5) = (5 : Q5) ^ k * (z y : Q5) := by
   intro y
   simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
   push_cast; ring
 have hcZ : ∀ j, c j ∈ Z0 D T := fun j => coeffG_le j (hc j)
 have hW : ∀ v ∈ Z0 D T, ∀ y, ((v y : Z5) : Q5) ∈ Wall T := by
   intro v hv y
   obtain ⟨N, hN⟩ := vals D T hv
   exact Qhe T N (hN y)
 have h5K : (5 : Q5) ∈ K0 := by have := K0.algebraMap_mem (5 : ℚ); simpa using this
 have hz0d : ∀ x, ((z0 x : Z5) : Q5) - ((z0 x0 : Z5) : Q5)
     = (5 : Q5) ^ k * (((z x : Z5) : Q5) - ((z x0 : Z5) : Q5)) := by
   intro x
   have ex := CornerConcrete.Qcc π z0 c x
   have ex0 := CornerConcrete.Qcc π z0 c x0
   rw [<- hEq, h5g] at ex ex0
   have hdW : (5 : Q5) ^ k * (((z x : Z5) : Q5) - ((z x0 : Z5) : Q5)) ∈ Wall T :=
     (Wall T).algebraMap_mem (⟨_, K0.mul_mem (pow_mem h5K k) (hd x)⟩ : K0)
   set a : Wall T := ⟨((z0 x : Z5) : Q5) - ((z0 x0 : Z5) : Q5)
       - (5 : Q5) ^ k * (((z x : Z5) : Q5) - ((z x0 : Z5) : Q5)),
     (Wall T).sub_mem ((Wall T).sub_mem (hW z0 hz0 x) (hW z0 hz0 x0)) hdW⟩
   have key := GenL.lin_one hπ c.support a
     (fun j => ⟨((c j x : Z5) : Q5) - ((c j x0 : Z5) : Q5),
       (Wall T).sub_mem (hW _ (hcZ j) x) (hW _ (hcZ j) x0)⟩) (by
     simp only [a, IntermediateField.algebraMap_apply]
     rw [mul_sub, mul_sub] at *
     have : ∑ j ∈ c.support, (((c j x : Z5) : Q5) - ((c j x0 : Z5) : Q5)) * (π j : Q5)
         = ∑ j ∈ c.support, (π j : Q5) * (c j x : Q5) - ∑ j ∈ c.support, (π j : Q5) * (c j x0 : Q5) := by
       rw [<- Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
     rw [this]
     linear_combination ex0 - ex)
   have := congrArg Subtype.val key.1
   simp only [a, ZeroMemClass.coe_zero] at this
   exact sub_eq_zero.mp this
 obtain ⟨zB, hzB, k', hk'⟩ := vt_Z0 E hT hz0 x0 (fun x => by
   rw [hz0d]; exact K0.mul_mem (pow_mem h5K k) (hd x))
 refine ⟨zB, hzB, k' + k, fun x => ?_⟩
 rw [<- hk' x, hz0d x, pow_add]; ring
end CC
namespace FinalX
open Template TemplateF TemplateM BaerF S1Red FinalT
variable {J : Type} (j0 : J)
abbrev PX (J : Type) := Pt2 × J
abbrev FX (J : Type) := PX J -> Z5
def pb : Fn →ₗ[Z5] FX J where
 toFun f := fun x => f x.1
 map_add' f g := rfl
 map_smul' c f := rfl
def trX (a : Pt2) : FX J →+ FX J where
 toFun g := fun x => g (x.1 - a, x.2)
 map_zero' := rfl
 map_add' g h := rfl
def slX (i : Fin 2) : FX J →ₗ[Z5] Z5 where
 toFun g := g (Qb i, j0) - g (0, j0)
 map_add' g h := by simp only [Pi.add_apply]; ring
 map_smul' c g := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
lemma Qfe (i : Fin 2) (f : Fn) : slX j0 i (pb f) = slope i f := rfl
lemma Qtb (a : Pt2) (f : Fn) : trX a (pb (J := J) f) = pb (Qe a f) := rfl
variable (Λ : Subring Z5)
structure ZHypX (Z : AddSubgroup (FX J)) : Prop where
 per : ∀ z ∈ Z, ∀ (i : Fin 2) (y : PX J), z (y.1 + Qb i, y.2) = z y
 half : ∀ z ∈ Z, half • z ∈ Z
 trans : ∀ (a : Pt2) (z : FX J), z ∈ Z -> trX a z ∈ Z
 ZT_le : ∀ z ∈ ZT Λ, pb z ∈ Z
def MTX : AddSubgroup (FX J) := (MT Λ).map (pb (J := J)).toAddMonoidHom
lemma Qnm {g : FX J} : g ∈ MTX Λ ↔ ∃ m ∈ MT Λ, pb m = g := by
 simp [MTX]
variable {Λ} {Z : AddSubgroup (FX J)} (hZ : ZHypX Λ Z)
include hZ
omit hZ in
def MfX (Λ : Subring Z5) (Z : AddSubgroup (FX J)) : AddSubgroup (FX J) := Z ⊔ MTX Λ
def oneX : FX J := fun _ => 1
lemma Qcf {z : FX J} (hz : z ∈ Z) (i : Fin 2) : slX j0 i z = 0 := by
 have := hZ.per z hz i (0, j0)
 simp only [zero_add] at this
 simp only [slX, LinearMap.coe_mk, AddHom.coe_mk, this, sub_self]
omit hZ in
lemma Qb4 {g : FX J} : g ∈ MfX Λ Z ↔ ∃ z ∈ Z, ∃ m ∈ MT Λ, z + pb m = g := by
 rw [MfX, AddSubgroup.mem_sup]
 constructor
 . rintro ⟨z, hz, m', hm', rfl⟩
   obtain ⟨m, hm, rfl⟩ := (Qnm Λ).mp hm'
   exact ⟨z, hz, m, hm, rfl⟩
 . rintro ⟨z, hz, m, hm, rfl⟩
   exact ⟨z, hz, pb m, (Qnm Λ).mpr ⟨m, hm, rfl⟩, rfl⟩
lemma Qqt (hΛ : half ∈ Λ) : ∀ g ∈ MfX Λ Z, half • g ∈ MfX Λ Z := by
 intro g hg
 obtain ⟨z, hz, m, hm, rfl⟩ := Qb4.mp hg
 rw [smul_add, <- map_smul]
 exact Qb4.mpr ⟨_, hZ.half z hz, _, Qnh Λ hΛ m hm, rfl⟩
lemma Qlg : ∀ c : Z5, IsRat c -> c • oneX ∈ MfX Λ Z := by
 intro c hc
 apply AddSubgroup.mem_sup_left
 have h := hZ.ZT_le (c • (fun _ => (1 : Z5))) (AddSubgroup.mem_sup_right ⟨c, hc, by funext; simp⟩)
 convert h using 1
 funext x; simp [oneX, pb]
lemma Qrz : ∀ g ∈ MfX Λ Z, IsRat (slX j0 0 g) ∧ IsRat (slX j0 1 g) := by
 intro g hg
 obtain ⟨z, hz, m, hm, rfl⟩ := Qb4.mp hg
 rw [map_add, map_add, Qcf j0 hZ hz, Qcf j0 hZ hz, zero_add, zero_add, Qfe, Qfe]
 exact ⟨Qo1 Λ m hm 0, Qo1 Λ m hm 1⟩
omit hZ in
lemma Qr0 (x : PX J) (c : Z5) (h : c • (oneX : FX J) = 0) : c = 0 := by
 have := congrFun h x; simpa [oneX] using this
lemma MfX_R : ∀ g ∈ MfX Λ Z, ∃ s : ℕ, IsR (3 ^ s * slX j0 0 g) ∧ IsR (3 ^ s * slX j0 1 g) := by
 intro g hg
 obtain ⟨z, hz, m, hm, rfl⟩ := Qb4.mp hg
 obtain ⟨s, a0, a1⟩ := MT_R Λ m hm
 refine ⟨s, ?_, ?_⟩ <;>
 . rw [map_add, Qcf j0 hZ hz, zero_add, Qfe]; assumption
lemma Qoa (i : Fin 2) (m : ℕ) : pb (xm i m) ∈ MfX Λ Z :=
 Qb4.mpr ⟨0, Z.zero_mem, xm i m,
   AddSubgroup.subset_closure (Or.inr ⟨i, m, 0, by simp⟩), by simp⟩
lemma Qr1 (hΛ : half ∈ Λ) {g : FX J} (hg : g ∈ MfX Λ Z) (h0 : slX j0 0 g = 0) (h1 : slX j0 1 g = 0) :
   g ∈ Z := by
 obtain ⟨z, hz, m, hm, rfl⟩ := Qb4.mp hg
 rw [map_add, Qcf j0 hZ hz, zero_add, Qfe] at h0 h1
 exact Z.add_mem hz (hZ.ZT_le _ (Qem Λ hΛ hm h0 h1))
lemma Qdj : ∀ g ∈ MfX Λ Z, ∀ (i : Fin 2) (y : PX J),
   g (y.1 + Qb i, y.2) - g y = slX j0 i g := by
 intro g hg i y
 obtain ⟨z, hz, m, hm, rfl⟩ := Qb4.mp hg
 rw [map_add, Qcf j0 hZ hz, zero_add, Qfe, <- Qco Λ m hm i y.1]
 simp only [Pi.add_apply, hZ.per z hz i y, pb, LinearMap.coe_mk, AddHom.coe_mk]; ring
lemma Qil (hΛ : half ∈ Λ) (a : Pt2) : ∀ g ∈ MfX Λ Z, trX a g ∈ MfX Λ Z := by
 intro g hg
 obtain ⟨z, hz, m, hm, rfl⟩ := Qb4.mp hg
 rw [map_add, Qtb]
 exact Qb4.mpr ⟨_, hZ.trans a z hz, _, Qo2 Λ hΛ a m hm, rfl⟩
lemma Qer (a : Pt2) {g : FX J} (hg : g ∈ MfX Λ Z) (i : Fin 2) :
   slX j0 i (trX a g) = slX j0 i g := by
 have := Qdj j0 hZ g hg i (-a, j0)
 simp only [slX, trX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk] at this ⊢
 rw [<- this, zero_sub, show Qb i - a = -a + Qb i by abel]
lemma Qff {g : FX J} (hg : g ∈ MfX Λ Z) (i : Fin 2) (y : PX J) :
   ∀ k : ℤ, g (y.1 + k • Qb i, y.2) = g y + (k : Z5) * slX j0 i g := by
 intro k
 induction k using Int.induction_on generalizing y with
 | zero => simp
 | succ k ih =>
   have := Qdj j0 hZ g hg i (y.1 + (k : ℤ) • Qb i, y.2)
   rw [show y.1 + ((k : ℤ) + 1) • Qb i = y.1 + (k : ℤ) • Qb i + Qb i by
     rw [add_smul, one_smul, add_assoc]]
   rw [sub_eq_iff_eq_add] at this
   rw [this, ih]; push_cast; ring
 | pred k ih =>
   have := Qdj j0 hZ g hg i (y.1 + (-(k : ℤ) - 1) • Qb i, y.2)
   simp only at this
   rw [add_assoc, show (-(k : ℤ) - 1) • Qb i + Qb i = -(k : ℤ) • Qb i by
     rw [sub_smul, one_smul]; abel, ih] at this
   push_cast at this ⊢
   linear_combination -this
def trAut (hΛ : half ∈ Λ) (a : Pt2) : AddAut (MfX Λ Z) where
 toFun g := ⟨trX a g, Qil hZ hΛ a g g.2⟩
 invFun g := ⟨trX (-a) g, Qil hZ hΛ (-a) g g.2⟩
 left_inv g := Subtype.ext (funext fun x => by
   simp only [trX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_neg_eq_add, add_sub_cancel_right])
 right_inv g := Subtype.ext (funext fun x => by
   simp only [trX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_neg_eq_add, sub_add_cancel])
 map_add' g h := Subtype.ext (by simp only [AddSubgroup.coe_add, map_add])
lemma Qhf (hΛ : half ∈ Λ) (a : Pt2) (g : MfX Λ Z) :
   ((trAut hZ hΛ a g : MfX Λ Z) : FX J) = trX a g := rfl
lemma Qpc (hΛ : half ∈ Λ) (a b : Pt2) :
   trAut hZ hΛ (a + b) = trAut hZ hΛ a + trAut hZ hΛ b := by
 ext g t
 simp only [AddAut.add_apply, Qhf, trX, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
 congr 2; abel
lemma Qpd (hΛ : half ∈ Λ) (n₀ n₁ : ℤ) (g : MfX Λ Z) :
   ((trAut hZ hΛ (n₀ • Qb 0 + n₁ • Qb 1) g : MfX Λ Z) : FX J)
     = (g : FX J) - ((n₀ : Z5) * slX j0 0 g + (n₁ : Z5) * slX j0 1 g) • oneX := by
 funext t
 simp only [Qhf, trX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
   smul_eq_mul, oneX, mul_one]
 have e : t.1 - (n₀ • Qb 0 + n₁ • Qb 1) = t.1 + (-n₀) • Qb 0 + (-n₁) • Qb 1 := by
   simp only [neg_smul]; abel
 rw [e]
 have h1 := Qff j0 hZ g.2 1 (t.1 + (-n₀) • Qb 0, t.2) (-n₁)
 have h0 := Qff j0 hZ g.2 0 t (-n₀)
 simp only at h1 h0
 rw [h1, h0]; push_cast; ring
lemma Qpe (hΛ : half ∈ Λ) (a : Pt2) (h1 h2 h3 h4 h5) :
   trAut hZ hΛ a ∈ Assembly.autMf (baerB (MfX Λ Z) (slX j0 0) (slX j0 1) oneX h1 h2 h3 h4 h5) := by
 intro x y
 apply Subtype.ext
 show det (slX j0 0) (slX j0 1) (trX a x) (trX a y) • oneX
   = trX a (det (slX j0 0) (slX j0 1) (x : FX J) y • oneX)
 have hx0 := Qer j0 hZ a x.2 0
 have hx1 := Qer j0 hZ a x.2 1
 have hy0 := Qer j0 hZ a y.2 0
 have hy1 := Qer j0 hZ a y.2 1
 simp only [det, hx0, hx1, hy0, hy1]
 funext t; simp [trX, oneX]
omit hZ in
lemma Qqu (x : PX J) (a : Pt2) (h : ∀ z ∈ ZT Λ, trX a (pb (J := J) z) = pb z) (i : Fin 2) :
   ∃ n : ℤ, coord i a = n := by
 refine FinalT.Qmn (Λ := Λ) a (fun z hz => ?_) i
 funext y
 have := congrFun (h z hz) (y, x.2)
 simpa [trX, pb, Qe] using this
end FinalX
namespace S2R
open TemplateF FinalX CC
abbrev Jx := ℕ →₀ ZMod 5
abbrev Xs := PX Jx
abbrev Fx := Xs -> Z5
abbrev _root_.EF := Module.End Z5 Fx
def es (t : ℕ) : Jx := Finsupp.single t 1
def sX : Setoid Xs where
 r x y := x.2 = y.2 ∧ x.1 - y.1 ∈ Gen.Lat
 iseqv := ⟨fun x => ⟨rfl, by simp⟩,
   fun h => ⟨h.1.symm, by rw [<- neg_sub]; exact Gen.Lat.neg_mem h.2⟩,
   fun h h' => ⟨h.1.trans h'.1, by
     have := Gen.Lat.add_mem h.2 h'.2; rwa [sub_add_sub_cancel] at this⟩⟩
def sig (a : Pt2) : EF where
 toFun f x := f (x.1 - a, x.2)
 map_add' f g := rfl
 map_smul' c f := rfl
def scal (c : Z5) : EF := c • (1 : EF)
def Qd (t : ℕ) (d : EF) : EF where
 toFun f x := if x.2 t = 0 then d f (x.1, x.2 - es t) else f (x.1, x.2 - es t)
 map_add' f g := by
   funext x; simp only [map_add, Pi.add_apply]; split_ifs <;> rfl
 map_smul' c f := by
   funext x; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
lemma Q4 {o o' : EF} (ho : Qa o) (ho' : Qa o') :
   Qa (o + o' : EF) := by
 intro x
 obtain ⟨c, hc, he⟩ := ho x
 obtain ⟨c', hc', he'⟩ := ho' x
 refine ⟨c + c', fun y => Coef.Lam.add_mem (hc y) (hc' y), fun f => ?_⟩
 simp only [LinearMap.add_apply, Pi.add_apply, he, he']
 rw [Finsupp.sum_add_index' (by simp) (by intros; ring)]
lemma Qu {o : EF} (ho : Qa o) : Qa (-o) := by
 intro x
 obtain ⟨c, hc, he⟩ := ho x
 refine ⟨-c, fun y => Coef.Lam.neg_mem (hc y), fun f => ?_⟩
 simp only [LinearMap.neg_apply, Pi.neg_apply, he]
 rw [Finsupp.sum_neg_index (by simp)]
 simp [Finsupp.sum, Finset.sum_neg_distrib]
lemma Qbi {o o' : EF} (ho : Qa o) (ho' : Qa o') :
   Qa (o * o') := by
 classical
 intro x
 obtain ⟨c, hc, he⟩ := ho x
 choose c' hc' he' using ho'
 refine ⟨c.sum (fun y a => a • c' y), fun z => ?_, fun f => ?_⟩
 . rw [Finsupp.sum_apply]
   exact Coef.Lam.sum_mem fun y _ => by
     simp only [Finsupp.smul_apply, smul_eq_mul]; exact Coef.Lam.mul_mem (hc y) (hc' y z)
 . rw [Module.End.mul_apply, he]
   simp_rw [he']
   rw [Finsupp.sum_sum_index (by simp) (by intros; ring)]
   refine Finsupp.sum_congr (fun y _ => ?_)
   rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
   refine Finsupp.sum_congr (fun z _ => ?_)
   ring
lemma Qj : Qa (1 : EF) := by
 intro x
 refine ⟨Finsupp.single x 1, fun y => ?_, fun f => ?_⟩
 . rw [Finsupp.single_apply]; split_ifs
   . exact Coef.Lam.one_mem
   . exact Coef.Lam.zero_mem
 . rw [Finsupp.sum_single_index (by simp)]; simp
lemma Qbm : Qa (0 : EF) := by
 intro x; exact ⟨0, fun y => Coef.Lam.zero_mem, fun f => by simp⟩
lemma Qb8 (a : Pt2) : Qa (sig a) := by
 intro x
 refine ⟨Finsupp.single (x.1 - a, x.2) 1, fun y => ?_, fun f => ?_⟩
 . rw [Finsupp.single_apply]; split_ifs
   . exact Coef.Lam.one_mem
   . exact Coef.Lam.zero_mem
 . rw [Finsupp.sum_single_index (by simp)]; simp [sig]
lemma Q1 {c : Z5} (hc : c ∈ Coef.Lam) : Qa (scal c) := by
 intro x
 refine ⟨Finsupp.single x c, fun y => ?_, fun f => ?_⟩
 . rw [Finsupp.single_apply]; split_ifs
   . exact hc
   . exact Coef.Lam.zero_mem
 . rw [Finsupp.sum_single_index (by simp)]; simp [scal]
lemma Qcd (t : ℕ) {d : EF} (hd : Qa d) : Qa (Qd t d) := by
 intro x
 by_cases h : x.2 t = 0
 . obtain ⟨c, hc, he⟩ := hd (x.1, x.2 - es t)
   exact ⟨c, hc, fun f => by simp only [Qd, LinearMap.coe_mk, AddHom.coe_mk, if_pos h, he]⟩
 . refine ⟨Finsupp.single (x.1, x.2 - es t) 1, fun y => ?_, fun f => ?_⟩
   . rw [Finsupp.single_apply]; split_ifs
     . exact Coef.Lam.one_mem
     . exact Coef.Lam.zero_mem
   . rw [Finsupp.sum_single_index (by simp)]
     simp [Qd, h]
def Qfg (o : EF) : Prop := ∀ f, Inv sX f -> Inv sX (o f)
lemma Qmu (a : Pt2) : Qfg (sig a) := by
 intro f hf x y h
 exact hf _ _ ⟨h.1, by simpa [sub_sub_sub_cancel_right] using h.2⟩
lemma Qkq (t : ℕ) {d : EF} (hd : Qfg d) : Qfg (Qd t d) := by
 intro f hf x y h
 obtain ⟨h1, h2⟩ := h
 have hr : sX (x.1, y.2 - es t) (y.1, y.2 - es t) := ⟨rfl, h2⟩
 simp only [Qd, LinearMap.coe_mk, AddHom.coe_mk, h1]
 split_ifs
 . exact hd f hf _ _ hr
 . exact hf _ _ hr
def Qlh (o : EF) : Prop := ∃ q : Z5, o (fun _ => 1) = q • (fun _ => (1 : Z5))
lemma Q8 (t : ℕ) {d : EF} (hd : d (fun _ => 1) = fun _ => 1) :
   Qd t d (fun _ => 1) = fun _ => 1 := by
 funext x; simp only [Qd, LinearMap.coe_mk, AddHom.coe_mk, hd]; split_ifs <;> rfl
end S2R
namespace S2R
open TemplateF FinalX CC
section CountClosure
variable {R : Type} [Ring R]
def step (C : Set R) : Set R :=
 C ∪ Set.image2 (· + ·) C C ∪ Set.image2 (· * ·) C C ∪ (fun a => -a) '' C
def iter (s : Set R) : ℕ -> Set R
 | 0 => s ∪ {0, 1}
 | n + 1 => step (iter s n)
lemma Qes (s : Set R) {n m : ℕ} (h : n ≤ m) : iter s n ⊆ iter s m := by
 induction h with
 | refl => exact le_rfl
 | step _ ih => exact ih.trans (fun x hx => Or.inl (Or.inl (Or.inl hx)))
lemma Qfh {s : Set R} (hs : s.Countable) : ∀ n, (iter s n).Countable
 | 0 => hs.union (Set.toFinite _).countable
 | n + 1 => by
   have h := Qfh hs n
   exact ((h.union (h.image2 h _)).union (h.image2 h _)).union (h.image _)
def Qr2 (s : Set R) : Subring R where
 carrier := ⋃ n, iter s n
 zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (by simp)⟩
 one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (by simp)⟩
 add_mem' := by
   intro a b ha hb
   obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
   exact Set.mem_iUnion.mpr ⟨max n m + 1, Or.inl (Or.inl (Or.inr
     ⟨a, Qes s (le_max_left n m) hn, b, Qes s (le_max_right n m) hm, rfl⟩))⟩
 mul_mem' := by
   intro a b ha hb
   obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hb
   exact Set.mem_iUnion.mpr ⟨max n m + 1, Or.inl (Or.inr
     ⟨a, Qes s (le_max_left n m) hn, b, Qes s (le_max_right n m) hm, rfl⟩)⟩
 neg_mem' := by
   intro a ha
   obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
   exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨a, hn, rfl⟩⟩
lemma Qg9 {s : Set R} (hs : s.Countable) : Countable (Subring.closure s) := by
 have hle : Subring.closure s ≤ Qr2 s :=
   Subring.closure_le.mpr fun x hx => Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
 have hc : (⋃ n, iter s n).Countable := Set.countable_iUnion (Qfh hs)
 exact (hc.mono hle).to_subtype
end CountClosure
variable (d : ℕ -> EF)
open Classical in
def tw (t : ℕ) : EF := if d t = 1 then 1 else Qd t (d t)
lemma Qbx {t : ℕ} (h : d t = 1) : tw d t = 1 := by simp [tw, h]
lemma Qbc {t : ℕ} (h : d t ≠ 1) : tw d t = Qd t (d t) := by simp [tw, h]
lemma Qbp {S : Subring (EF)} {t : ℕ} (h : d t ≠ 1 -> Qd t (d t) ∈ S) :
   tw d t ∈ S := by
 by_cases h1 : d t = 1
 . rw [Qbx d h1]; exact S.one_mem
 . rw [Qbc d h1]; exact h h1
def gensT (t : ℕ) : Set (EF) :=
 {o | ∃ c ∈ Coef.Lam, o = scal c} ∪ Set.range sig ∪ {o | ∃ t' < t, o = tw d t'}
def Qjm : Set (EF) :=
 {o | ∃ c ∈ Coef.Lam, o = scal c} ∪ Set.range sig ∪ {o | ∃ t', o = tw d t'}
def Ot (t : ℕ) : Subring (EF) := Subring.closure (gensT d t)
def Os : Subring (EF) := Subring.closure (Qjm d)
lemma Qm (t : ℕ) : Ot d t ≤ Os d := by
 apply Subring.closure_mono
 rintro o ((h | h) | ⟨t', -, rfl⟩)
 . exact Or.inl (Or.inl h)
 . exact Or.inl (Or.inr h)
 . exact Or.inr ⟨t', rfl⟩
lemma Os_le (hd : ∀ t, d t ∈ Ot d t) (S : Subring (EF))
   (hsc : ∀ c ∈ Coef.Lam, scal c ∈ S) (hsig : ∀ a, sig a ∈ S)
   (hsh : ∀ t, d t ∈ S -> Qd t (d t) ∈ S) : Os d ≤ S := by
 have hOt : ∀ t, Ot d t ≤ S := by
   intro t
   induction t using Nat.strong_induction_on with
   | _ t ih =>
     apply Subring.closure_le.mpr
     rintro o ((⟨c, hc, rfl⟩ | ⟨a, rfl⟩) | ⟨t', ht', rfl⟩)
     . exact hsc c hc
     . exact hsig a
     . exact Qbp d fun _ => hsh t' (ih t' ht' (hd t'))
 apply Subring.closure_le.mpr
 rintro o ((⟨c, hc, rfl⟩ | ⟨a, rfl⟩) | ⟨t', rfl⟩)
 . exact hsc c hc
 . exact hsig a
 . exact Qbp d fun _ => hsh t' (hOt t' (hd t'))
lemma Qha : (Qjm d).Countable := by
 refine ((?_ : Set.Countable _).union (Set.countable_range sig)).union ?_
 . have : {o | ∃ c ∈ Coef.Lam, o = scal c} = scal '' (Coef.Lam : Set Z5) := by
     ext o; simp [eq_comm]
   rw [this]
   haveI := Coef.countable
   exact (Set.countable_coe_iff.mp inferInstance).image _
 . have : {o | ∃ t', o = tw d t'} = Set.range (fun t' => tw d t') := by
     ext o; simp [eq_comm]
   rw [this]; exact Set.countable_range _
lemma Qd4 : Countable (Os d) := Qg9 (Qha d)
def Qtc : Subring (EF) where
 carrier := {o | Qa o}
 mul_mem' := Qbi
 one_mem' := Qj
 add_mem' := Q4
 zero_mem' := Qbm
 neg_mem' := Qu
def Qtd : Subring (EF) where
 carrier := {o | Qfg o}
 mul_mem' := fun ha hb f hf => ha _ (hb f hf)
 one_mem' := fun f hf => hf
 add_mem' := fun ha hb f hf x y h => by
   simp only [LinearMap.add_apply, Pi.add_apply, ha f hf x y h, hb f hf x y h]
 zero_mem' := fun f _ x y _ => rfl
 neg_mem' := fun ha f hf x y h => by
   simp only [LinearMap.neg_apply, Pi.neg_apply, ha f hf x y h]
def Qte : Subring (EF) where
 carrier := {o | Qlh o}
 mul_mem' := by
   rintro a b ⟨q, hq⟩ ⟨r, hr⟩
   exact ⟨r * q, by rw [Module.End.mul_apply, hr, map_smul, hq, smul_smul]⟩
 one_mem' := ⟨1, by simp⟩
 add_mem' := by
   rintro a b ⟨q, hq⟩ ⟨r, hr⟩
   exact ⟨q + r, by rw [LinearMap.add_apply, hq, hr, add_smul]⟩
 zero_mem' := ⟨0, by simp⟩
 neg_mem' := by
   rintro a ⟨q, hq⟩
   exact ⟨-q, by rw [LinearMap.neg_apply, hq, neg_smul]⟩
variable {d} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qdd : ∀ o ∈ Os d, Qa o := fun o ho =>
 Os_le d hd Qtc (fun c hc => Q1 hc) Qb8 (fun t h => Qcd t h) ho
lemma Qfi : ∀ o ∈ Os d, Qfg o := fun o ho =>
 Os_le d hd Qtd (fun c _ f hf x y h => by simp [scal, hf x y h]) Qmu
   (fun t h => Qkq t h) ho
lemma Qpf (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1) : ∀ o ∈ Os d, Qlh o := fun o ho =>
 Os_le d hd Qte (fun c _ => ⟨c, by simp [scal]⟩) (fun a => ⟨1, by funext x; simp [sig]⟩)
   (fun t _ => ⟨1, by rw [Q8 t (hd1 t), one_smul]⟩) ho
end S2R
namespace S2R
open TemplateF TemplateM FinalX CC
def cell (ℓ : ℕ) (a : Pt2) : Fn := fun x =>
 if ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * coord 0 (x - a)⌋) ∧ ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * coord 1 (x - a)⌋)
 then 1 else 0
lemma Qe1 (ℓ : ℕ) (a b : Pt2) : Qe b (cell ℓ a) = cell ℓ (a + b) := by
 funext x
 simp only [Qe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cell]
 rw [sub_sub, add_comm b a]
def BG : Set Fn := {z | z ∈ ZT Coef.Lam ∨ ∃ ℓ a, z = cell ℓ a}
lemma Qpg (a : Pt2) {z : Fn} (hz : z ∈ BG) : Qe a z ∈ BG := by
 rcases hz with hz | ⟨ℓ, b, rfl⟩
 . left
   obtain ⟨l, hl, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hz
   rw [map_add, Qgl a hc]
   exact AddSubgroup.mem_sup.mpr ⟨_, Qk1 Coef.Lam a hl, c, hc, rfl⟩
 . exact Or.inr ⟨ℓ, b + a, Qe1 ℓ b a⟩
def ZTL : AddSubgroup Fn := AddSubgroup.closure {g | ∃ c ∈ Coef.Lam, ∃ z ∈ BG, g = c • z}
def L0 : AddSubgroup Fn := AddSubgroup.closure {g | ∃ a : Pt2, ∃ z ∈ ZTL, g = Qe a z - z}
lemma Qfv {c : Z5} (hc : c ∈ Coef.Lam) {g : Fn} (hg : g ∈ ZTL) : c • g ∈ ZTL := by
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨c', hc', z, hz, rfl⟩ := hg
   exact AddSubgroup.subset_closure ⟨c * c', Coef.Lam.mul_mem hc hc', z, hz, by rw [smul_smul]⟩
 | zero => rw [smul_zero]; exact AddSubgroup.zero_mem _
 | add g h _ _ hg hh => rw [smul_add]; exact AddSubgroup.add_mem _ hg hh
 | neg g _ hg => rw [smul_neg]; exact AddSubgroup.neg_mem _ hg
lemma Qim (a : Pt2) {g : Fn} (hg : g ∈ ZTL) : Qe a g ∈ ZTL := by
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨c, hc, z, hz, rfl⟩ := hg
   exact AddSubgroup.subset_closure ⟨c, hc, Qe a z, Qpg a hz, rfl⟩
 | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
 | add g h _ _ hg hh => rw [map_add]; exact AddSubgroup.add_mem _ hg hh
 | neg g _ hg => rw [map_neg]; exact AddSubgroup.neg_mem _ hg
lemma Qcs (ℓ : ℕ) (a : Pt2) : cell ℓ a ∈ ZTL :=
 AddSubgroup.subset_closure ⟨1, Coef.Lam.one_mem, _, Or.inr ⟨ℓ, a, rfl⟩, by rw [one_smul]⟩
lemma Qcj : ZT Coef.Lam ≤ ZTL := fun z hz =>
 AddSubgroup.subset_closure ⟨1, Coef.Lam.one_mem, z, Or.inl hz, by rw [one_smul]⟩
lemma Qgq (a : Pt2) {z : Fn} (hz : z ∈ ZTL) : Qe a z - z ∈ L0 :=
 AddSubgroup.subset_closure ⟨a, z, hz, rfl⟩
lemma Qnn {c : Z5} (hc : c ∈ Coef.Lam) {g : Fn} (hg : g ∈ L0) : c • g ∈ L0 := by
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨a, z, hz, rfl⟩ := hg
   rw [smul_sub, <- Qey]; exact Qgq a (Qfv hc hz)
 | zero => rw [smul_zero]; exact AddSubgroup.zero_mem _
 | add g h _ _ hg hh => rw [smul_add]; exact AddSubgroup.add_mem _ hg hh
 | neg g _ hg => rw [smul_neg]; exact AddSubgroup.neg_mem _ hg
lemma Qph (a : Pt2) {g : Fn} (hg : g ∈ L0) : Qe a g ∈ L0 := by
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨b, z, hz, rfl⟩ := hg
   have e : Qe a (Qe b z - z) = Qe b (Qe a z) - Qe a z := by
     funext x
     show z (x - a - b) - z (x - a) = z (x - b - a) - z (x - a)
     rw [sub_right_comm]
   rw [e]; exact Qgq b (Qim a hz)
 | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
 | add g h _ _ hg hh => rw [map_add]; exact AddSubgroup.add_mem _ hg hh
 | neg g _ hg => rw [map_neg]; exact AddSubgroup.neg_mem _ hg
def slice (f : Fx) (j : Jx) : Fn := fun p => f (p, j)
def Qqv (f : Fx) (N : ℕ) : Prop := ∀ p (j j' : Jx), (∀ i < N, j i = j' i) -> f (p, j) = f (p, j')
def ZB : AddSubgroup Fx where
 carrier := {f | (∃ N, Qqv f N) ∧ (∀ j, slice f j ∈ ZTL) ∧ ∀ j j', slice f j - slice f j' ∈ L0}
 zero_mem' := ⟨⟨0, fun _ _ _ _ => rfl⟩, fun j => AddSubgroup.zero_mem _, fun j j' => by
   have : slice (0 : Fx) j - slice 0 j' = 0 := by funext p; simp [slice]
   rw [this]; exact AddSubgroup.zero_mem _⟩
 add_mem' := by
   rintro f g ⟨⟨N, hN⟩, hs, hd⟩ ⟨⟨N', hN'⟩, hs', hd'⟩
   refine ⟨⟨max N N', fun p j j' h => ?_⟩, fun j => ?_, fun j j' => ?_⟩
   . simp only [Pi.add_apply]
     rw [hN p j j' (fun i hi => h i (lt_max_of_lt_left hi)), hN' p j j' (fun i hi => h i (lt_max_of_lt_right hi))]
   . exact AddSubgroup.add_mem _ (hs j) (hs' j)
   . have e : slice (f + g) j - slice (f + g) j' = (slice f j - slice f j') + (slice g j - slice g j') := by
       funext p; simp [slice]; ring
     rw [e]; exact AddSubgroup.add_mem _ (hd j j') (hd' j j')
 neg_mem' := by
   rintro f ⟨⟨N, hN⟩, hs, hd⟩
   refine ⟨⟨N, fun p j j' h => by simp only [Pi.neg_apply]; rw [hN p j j' h]⟩, fun j => ?_, fun j j' => ?_⟩
   . have : slice (-f) j = -slice f j := rfl
     rw [this]; exact AddSubgroup.neg_mem _ (hs j)
   . have : slice (-f) j - slice (-f) j' = -(slice f j - slice f j') := by funext p; simp [slice]; ring
     rw [this]; exact AddSubgroup.neg_mem _ (hd j j')
def PZ (o : EF) : Prop :=
 ∃ e ∈ Coef.Lam, o (fun _ => 1) = e • (fun _ => (1 : Z5)) ∧
   ∀ f ∈ ZB, o f ∈ ZB ∧ ∀ k, slice (o f) k - e • slice f k ∈ L0
lemma Qfw (c : Z5) (f : Fx) (k : Jx) : slice (c • f) k = c • slice f k := rfl
lemma Qpi (f g : Fx) (k : Jx) : slice (f + g) k = slice f k + slice g k := rfl
end S2R
namespace S2R
open TemplateF TemplateM FinalX CC
lemma Qjn {c : Z5} (hc : c ∈ Coef.Lam) {f : Fx} (hf : f ∈ ZB) : c • f ∈ ZB := by
 obtain ⟨⟨N, hN⟩, hs, hd⟩ := hf
 refine ⟨⟨N, fun p j j' h => by simp only [Pi.smul_apply]; rw [hN p j j' h]⟩, fun j => ?_, fun j j' => ?_⟩
 . rw [Qfw]; exact Qfv hc (hs j)
 . rw [Qfw, Qfw, <- smul_sub]; exact Qnn hc (hd j j')
lemma Qet (a : Pt2) (f : Fx) (k : Jx) : slice (sig a f) k = Qe a (slice f k) := rfl
lemma Qtf (a : Pt2) {f : Fx} (hf : f ∈ ZB) : sig a f ∈ ZB := by
 obtain ⟨⟨N, hN⟩, hs, hd⟩ := hf
 refine ⟨⟨N, fun p j j' h => hN (p - a) j j' h⟩, fun j => ?_, fun j j' => ?_⟩
 . rw [Qet]; exact Qim a (hs j)
 . rw [Qet, Qet, <- map_sub]; exact Qph a (hd j j')
lemma Qc7 (t : ℕ) (d : EF) (f : Fx) (k : Jx) :
   slice (Qd t d f) k = if k t = 0 then slice (d f) (k - es t) else slice f (k - es t) := by
 funext p; simp only [slice, Qd, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
lemma Qd5 {N t : ℕ} {j j' : Jx} (h : ∀ i < N, j i = j' i) :
   ∀ i < N, (j - es t) i = (j' - es t) i := fun i hi => by
 simp only [Finsupp.coe_sub, Pi.sub_apply, h i hi]
lemma Qhy (t : ℕ) {d : EF} (hd1 : d (fun _ => 1) = fun _ => 1)
   (hpz : PZ d) : PZ (Qd t d) := by
 obtain ⟨e, he, hde, hd⟩ := hpz
 have he1 : e = 1 := by
   have := congrFun (hde.symm.trans hd1) ((0 : Pt2), (0 : Jx)); simpa using this
 subst he1
 refine ⟨1, Coef.Lam.one_mem, by rw [one_smul]; exact Q8 t hd1, fun f hf => ?_⟩
 obtain ⟨hdf, hdl⟩ := hd f hf
 have hdl' : ∀ k, slice (d f) k - slice f k ∈ L0 := fun k => by simpa using hdl k
 obtain ⟨⟨N, hN⟩, hs, hdiff⟩ := hf
 obtain ⟨⟨N₂, hN₂⟩, hs₂, hdiff₂⟩ := hdf
 have hmixed : ∀ k k', slice (d f) k - slice f k' ∈ L0 := fun k k' => by
   have e : slice (d f) k - slice f k' = (slice (d f) k - slice f k) + (slice f k - slice f k') := by abel
   rw [e]; exact AddSubgroup.add_mem _ (hdl' k) (hdiff k k')
 refine ⟨⟨⟨max (max N N₂) (t + 1), fun p j j' h => ?_⟩, fun k => ?_, fun k k' => ?_⟩, fun k => ?_⟩
 . have ht : j t = j' t := h t (lt_max_of_lt_right (Nat.lt_succ_self t))
   have h1 := Qd5 (t := t) (fun i hi => h i (lt_max_of_lt_left (lt_max_of_lt_left hi)))
   have h2 := Qd5 (t := t) (fun i hi => h i (lt_max_of_lt_left (lt_max_of_lt_right hi)))
   simp only [Qd, LinearMap.coe_mk, AddHom.coe_mk, ht]
   split_ifs
   . exact hN₂ p _ _ h2
   . exact hN p _ _ h1
 . rw [Qc7]; split_ifs
   . exact hs₂ _
   . exact hs _
 . rw [Qc7, Qc7]
   split_ifs
   . exact hdiff₂ _ _
   . exact hmixed _ _
   . have := AddSubgroup.neg_mem _ (hmixed (k' - es t) (k - es t))
     rwa [neg_sub] at this
   . exact hdiff _ _
 . rw [one_smul, Qc7]
   split_ifs
   . exact hmixed _ _
   . exact hdiff _ _
def pzSub : Subring (EF) where
 carrier := {o | PZ o}
 one_mem' := ⟨1, Coef.Lam.one_mem, by simp, fun f hf => ⟨hf, fun k => by
   simp only [Module.End.one_apply, one_smul, sub_self]; exact AddSubgroup.zero_mem _⟩⟩
 zero_mem' := ⟨0, Coef.Lam.zero_mem, by simp, fun f _ => ⟨ZB.zero_mem, fun k => by
   have : slice ((0 : EF) f) k - (0 : Z5) • slice f k = 0 := by
     funext p; simp [slice]
   rw [this]; exact AddSubgroup.zero_mem _⟩⟩
 add_mem' := by
   rintro a b ⟨e, he, hae, ha⟩ ⟨e', he', hbe, hb⟩
   refine ⟨e + e', Coef.Lam.add_mem he he', by rw [LinearMap.add_apply, hae, hbe, add_smul],
     fun f hf => ⟨ZB.add_mem (ha f hf).1 (hb f hf).1, fun k => ?_⟩⟩
   have eq : slice ((a + b) f) k - (e + e') • slice f k
       = (slice (a f) k - e • slice f k) + (slice (b f) k - e' • slice f k) := by
     rw [LinearMap.add_apply, Qpi, add_smul]; abel
   rw [eq]; exact AddSubgroup.add_mem _ ((ha f hf).2 k) ((hb f hf).2 k)
 neg_mem' := by
   rintro a ⟨e, he, hae, ha⟩
   refine ⟨-e, Coef.Lam.neg_mem he, by rw [LinearMap.neg_apply, hae, neg_smul],
     fun f hf => ⟨ZB.neg_mem (ha f hf).1, fun k => ?_⟩⟩
   have eq : slice ((-a) f) k - (-e) • slice f k = -(slice (a f) k - e • slice f k) := by
     funext p; simp [slice]; ring
   rw [eq]; exact AddSubgroup.neg_mem _ ((ha f hf).2 k)
 mul_mem' := by
   rintro a b ⟨e, he, hae, ha⟩ ⟨e', he', hbe, hb⟩
   refine ⟨e * e', Coef.Lam.mul_mem he he', by
       rw [Module.End.mul_apply, hbe, map_smul, hae, smul_smul, mul_comm],
     fun f hf => ⟨(ha _ (hb f hf).1).1, fun k => ?_⟩⟩
   have eq : slice ((a * b) f) k - (e * e') • slice f k
       = (slice (a (b f)) k - e • slice (b f) k) + e • (slice (b f) k - e' • slice f k) := by
     rw [Module.End.mul_apply, smul_sub, smul_smul]; abel
   rw [eq]
   exact AddSubgroup.add_mem _ ((ha _ (hb f hf).1).2 k) (Qnn he ((hb f hf).2 k))
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
include hd hd1
lemma Os_pz : ∀ o ∈ Os d, PZ o := fun o ho =>
 Os_le d hd pzSub
   (fun c hc => ⟨c, hc, by simp [scal], fun f hf => ⟨by simpa [scal] using Qjn hc hf, fun k => by
     have : slice (scal c f) k - c • slice f k = 0 := by funext p; simp [scal, slice]
     rw [this]; exact AddSubgroup.zero_mem _⟩⟩)
   (fun a => ⟨1, Coef.Lam.one_mem, by funext x; simp [sig], fun f hf => ⟨Qtf a hf, fun k => by
     rw [one_smul, Qet]; exact Qgq a (hf.2.1 k)⟩⟩)
   (fun t h => Qhy t (hd1 t) h) ho
lemma Os_ZB {o : EF} (ho : o ∈ Os d) {f : Fx} (hf : f ∈ ZB) : o f ∈ ZB := by
 obtain ⟨e, -, -, h⟩ := Os_pz hd hd1 o ho
 exact (h f hf).1
end S2R
namespace S2R
open TemplateF TemplateM FinalX CC Sig2
lemma Qr3 {z : Fn} (hz : z ∈ ZT Coef.Lam) (i : Fin 2) (p : Pt2) : z (p + Qb i) = z p := by
 have h := Qco Coef.Lam z (AddSubgroup.subset_closure (Or.inl hz)) i p
 rw [Qd0 Coef.Lam hz i] at h
 exact sub_eq_zero.mp h
lemma Qhg {z : Fn} (hz : ∀ i p, z (p + Qb i) = z p) {l : Pt2} (hl : l ∈ Gen.Lat) (p : Pt2) :
   z (p + l) = z p := by
 induction hl using AddSubgroup.closure_induction generalizing p with
 | mem l hl =>
   rcases hl with rfl | rfl
   . exact hz 0 p
   . exact hz 1 p
 | zero => simp
 | add l l' _ _ ih ih' => rw [<- add_assoc, ih', ih]
 | neg l _ ih => have := ih (p + -l); rw [neg_add_cancel_right] at this; exact this.symm
lemma Qtg {z : Fn} (hz : z ∈ ZT Coef.Lam) {l : Pt2} (hl : l ∈ Gen.Lat) (p : Pt2) : z (p + l) = z p :=
 Qhg (fun i p => Qr3 hz i p) hl p
lemma Qjo (ℓ : ℕ) (y : ℚ) (k : ℤ) :
   ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * (y + k)⌋) ↔ ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * y⌋) := by
 have e : (5 : ℚ) ^ ℓ * (y + k) = (5 : ℚ) ^ ℓ * y + (((5 : ℤ) ^ ℓ * k : ℤ) : ℚ) := by push_cast; ring
 rw [e, Int.floor_add_intCast]
 exact (dvd_add_left (dvd_mul_right _ _))
lemma Qpj (ℓ : ℕ) (a : Pt2) (i : Fin 2) (p : Pt2) : cell ℓ a (p + Qb i) = cell ℓ a p := by
 simp only [cell]
 have h : ∀ j : Fin 2, coord j (p + Qb i - a) = coord j (p - a) + ((if i = j then 1 else 0 : ℤ) : ℚ) := by
   intro j
   rw [show p + Qb i - a = (p - a) + Qb i by abel, Qcz]
   split_ifs <;> simp
 simp only [h 0, h 1, Qjo]
lemma Qth {z : Fn} (hz : z ∈ BG) {l : Pt2} (hl : l ∈ Gen.Lat) (p : Pt2) : z (p + l) = z p := by
 rcases hz with hz | ⟨ℓ, a, rfl⟩
 . exact Qtg hz hl p
 . exact Qhg (fun i p => Qpj ℓ a i p) hl p
lemma Qno {g : Fn} (hg : g ∈ ZTL) {l : Pt2} (hl : l ∈ Gen.Lat) (p : Pt2) : g (p + l) = g p := by
 induction hg using AddSubgroup.closure_induction generalizing p with
 | mem g hg =>
   obtain ⟨c, -, z, hz, rfl⟩ := hg
   simp only [Pi.smul_apply, Qth hz hl p]
 | zero => rfl
 | add g h _ _ ihg ihh => simp only [Pi.add_apply, ihg, ihh]
 | neg g _ ih => simp only [Pi.neg_apply, ih]
lemma Qde {f : Fx} (hf : f ∈ ZB) : Inv sX f := by
 rintro ⟨p, j⟩ ⟨p', j'⟩ ⟨h1, h2⟩
 simp only at h1 h2; subst h1
 have := Qno (hf.2.1 j) h2 p'
 simp only [slice, add_sub_cancel] at this
 exact this
lemma Qr4 {z : Fn} (hz : z ∈ ZT Coef.Lam) (p p' : Pt2) : z p - z p' ∈ Coef.Lam := by
 obtain ⟨l, hl, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hz
 obtain ⟨ℓ, G₁, G₂, h1, h2, hg⟩ := hl
 obtain ⟨c', -, rfl⟩ := hc
 simp only [Pi.add_apply, hg, add_sub_add_right_eq_sub]
 exact Coef.Lam.sub_mem (Coef.Lam.add_mem (h1.2 _) (h2.2 _)) (Coef.Lam.add_mem (h1.2 _) (h2.2 _))
lemma Qfx (ℓ : ℕ) (a : Pt2) (p : Pt2) : cell ℓ a p = 0 ∨ cell ℓ a p = 1 := by
 simp only [cell]; split_ifs <;> simp
lemma Qr5 {z : Fn} (hz : z ∈ BG) (p p' : Pt2) : z p - z p' ∈ Coef.Lam := by
 rcases hz with hz | ⟨ℓ, a, rfl⟩
 . exact Qr4 hz p p'
 . rcases Qfx ℓ a p with h | h <;> rcases Qfx ℓ a p' with h' | h' <;> rw [h, h'] <;>
     simp [Coef.Lam.zero_mem, Coef.Lam.one_mem, Coef.Lam.neg_mem Coef.Lam.one_mem]
lemma Qfy {g : Fn} (hg : g ∈ ZTL) (p p' : Pt2) : g p - g p' ∈ Coef.Lam := by
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨c, hc, z, hz, rfl⟩ := hg
   simp only [Pi.smul_apply, smul_eq_mul, <- mul_sub]; exact Coef.Lam.mul_mem hc (Qr5 hz p p')
 | zero => simp [Coef.Lam.zero_mem]
 | add g h _ _ ihg ihh =>
   have e : (g + h) p - (g + h) p' = (g p - g p') + (h p - h p') := by simp; ring
   rw [e]; exact Coef.Lam.add_mem ihg ihh
 | neg g _ ih =>
   have e : (-g) p - (-g) p' = -(g p - g p') := by simp; ring
   rw [e]; exact Coef.Lam.neg_mem ih
lemma Qti {g : Fn} (hg : g ∈ L0) (p : Pt2) : g p ∈ Coef.Lam := by
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨a, z, hz, rfl⟩ := hg
   exact Qfy hz (p - a) p
 | zero => exact Coef.Lam.zero_mem
 | add g h _ _ ihg ihh => exact Coef.Lam.add_mem ihg ihh
 | neg g _ ih => exact Coef.Lam.neg_mem ih
lemma Qr6 {f : Fx} (hf : f ∈ ZB) (x y : Xs) : f x - f y ∈ Coef.Lam := by
 have e : f x - f y = (slice f x.2 x.1 - slice f x.2 y.1) + (slice f x.2 - slice f y.2) y.1 := by
   simp [slice]
 rw [e]
 exact Coef.Lam.add_mem (Qfy (hf.2.1 x.2) _ _) (Qti (hf.2.2 _ _) _)
lemma Qtj {z : Fn} (hz : z ∈ ZT Coef.Lam) (p : Pt2) : ((z p : Z5) : Q5) ∈ K0 := by
 obtain ⟨l, hl, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hz
 obtain ⟨ℓ, G₁, G₂, h1, h2, hg⟩ := hl
 obtain ⟨c', ⟨q, hq⟩, rfl⟩ := hc
 simp only [Pi.add_apply, hg, PadicInt.coe_add, hq]
 refine K0.add_mem (Q3 (Coef.Lam.add_mem (h1.2 _) (h2.2 _))) ?_
 exact K0.algebraMap_mem q |> fun h => by simpa using h
lemma Qtk {z : Fn} (hz : z ∈ BG) (p : Pt2) : ((z p : Z5) : Q5) ∈ K0 := by
 rcases hz with hz | ⟨ℓ, a, rfl⟩
 . exact Qtj hz p
 . rcases Qfx ℓ a p with h | h <;> rw [h] <;> simp [K0.zero_mem, K0.one_mem]
lemma Qr7 {g : Fn} (hg : g ∈ ZTL) (p : Pt2) : ((g p : Z5) : Q5) ∈ K0 := by
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨c, hc, z, hz, rfl⟩ := hg
   simp only [Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul]
   exact K0.mul_mem (Q3 hc) (Qtk hz p)
 | zero => simp
 | add g h _ _ ihg ihh => simp only [Pi.add_apply, PadicInt.coe_add]; exact K0.add_mem ihg ihh
 | neg g _ ih => simp only [Pi.neg_apply, PadicInt.coe_neg]; exact K0.neg_mem ih
lemma Qin {f : Fx} (hf : f ∈ ZB) (x : Xs) : ((f x : Z5) : Q5) ∈ K0 :=
 Qr7 (hf.2.1 x.2) x.1
lemma Qli {c : Z5} (hc : Qcr c) : c • (fun _ => (1 : Z5)) ∈ ZB := by
 refine ⟨⟨0, fun _ _ _ _ => rfl⟩, fun j => Qcj (AddSubgroup.mem_sup_right ⟨c, hc, ?_⟩), fun j j' => ?_⟩
 . funext p; simp [slice]
 . have : slice (c • (fun _ => (1 : Z5))) j - slice (c • fun _ => 1) j' = 0 := by funext p; simp [slice]
   rw [this]; exact AddSubgroup.zero_mem _
end S2R
namespace S2R
open TemplateF FinalX CC
def shC (t : ℕ) : EF where
 toFun f x := f (x.1, x.2 - es t)
 map_add' f g := rfl
 map_smul' c f := rfl
def mulC (t : ℕ) (φ : ZMod 5 -> Z5) : EF where
 toFun f x := φ (x.2 t) * f x
 map_add' f g := by funext x; simp [mul_add]
 map_smul' c f := by funext x; simp; ring
def ind (t : ℕ) (c : ZMod 5) : EF := mulC t (fun z => if z = c then 1 else 0)
lemma Qnp (t : ℕ) : (es t) t = 1 := by simp [es]
lemma es_ne {t i : ℕ} (h : i ≠ t) : (es t) i = 0 := by simp [es, Finsupp.single_apply, Ne.symm h]
lemma Qe2 (j : Jx) (t : ℕ) : (j - es t) t = j t - 1 := by
 simp [Finsupp.coe_sub, Pi.sub_apply, Qnp]
lemma Qgr (j : Jx) {t i : ℕ} (h : i ≠ t) : (j - es t) i = j i := by
 simp [Finsupp.coe_sub, Pi.sub_apply, es_ne h]
lemma Qlj (t : ℕ) (d : EF) :
   Qd t d = shC t * (ind t 4 * d + (1 - ind t 4)) := by
 ext f x
 simp only [Qd, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, shC, LinearMap.add_apply,
   LinearMap.sub_apply, Module.End.one_apply, ind, mulC, Pi.add_apply, Pi.sub_apply, Qe2]
 have h : ∀ z : ZMod 5, (z - 1 = 4) ↔ z = 0 := by decide
 have hm1 : (-1 : ZMod 5) = 4 := by decide
 by_cases hz : x.2 t = 0
 . simp [hz, hm1]
 . have : ¬ (x.2 t - 1 = 4) := fun e => hz ((h _).mp e)
   simp [hz, this]
def Loc (t : ℕ) (o : EF) : Prop :=
 o * shC t = shC t * o ∧ ∀ φ, o * mulC t φ = mulC t φ * o
lemma Qob {t : ℕ} {d o : EF} (ho : Loc t o) (hod : o * d = d * o) :
   o * Qd t d = Qd t d * o := by
 obtain ⟨hS, hM⟩ := ho
 have hI : o * ind t 4 = ind t 4 * o := hM _
 rw [Qlj]
 calc o * (shC t * (ind t 4 * d + (1 - ind t 4)))
     = shC t * (o * (ind t 4 * d + (1 - ind t 4))) := by rw [<- mul_assoc, hS, mul_assoc]
   _ = shC t * ((ind t 4 * d + (1 - ind t 4)) * o) := by
       congr 1
       have h2 : o * (ind t 4 * d) = ind t 4 * d * o := by
         rw [<- mul_assoc, hI, mul_assoc, hod, <- mul_assoc]
       rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h2, hI]
   _ = shC t * (ind t 4 * d + (1 - ind t 4)) * o := by rw [mul_assoc]
def Qtl (t : ℕ) : Subring (EF) where
 carrier := {o | Loc t o}
 mul_mem' := by
   rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
   refine ⟨by rw [mul_assoc, hb, <- mul_assoc, ha, mul_assoc], fun φ => ?_⟩
   rw [mul_assoc, hb', <- mul_assoc, ha', mul_assoc]
 one_mem' := ⟨by simp, fun φ => by simp⟩
 add_mem' := by
   rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
   exact ⟨by rw [add_mul, mul_add, ha, hb], fun φ => by rw [add_mul, mul_add, ha', hb']⟩
 zero_mem' := ⟨by simp, fun φ => by simp⟩
 neg_mem' := by
   rintro a ⟨ha, ha'⟩
   refine ⟨?_, fun φ => ?_⟩
   . ext f : 1
     simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg]
     rw [<- Module.End.mul_apply, ha, Module.End.mul_apply]
   . ext f : 1
     simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg]
     rw [<- Module.End.mul_apply, ha', Module.End.mul_apply]
lemma Qr8 (t : ℕ) (a : Pt2) : Loc t (sig a) := ⟨by ext f x; rfl, fun φ => by ext f x; rfl⟩
lemma Qqw (t : ℕ) (c : Z5) : Loc t (scal c) :=
 ⟨by ext f x; simp [scal, shC], fun φ => by ext f x; simp [scal, mulC, mul_left_comm]⟩
lemma Qpk {t s : ℕ} (hts : s ≠ t) {d : EF} (hd : Loc t d) :
   Loc t (Qd s d) := by
 obtain ⟨hS, hM⟩ := hd
 refine ⟨?_, fun φ => ?_⟩
 . ext f x
   have h1 := congrFun (LinearMap.congr_fun hS f) (x.1, x.2 - es s)
   simp only [Module.End.mul_apply, Qd, shC, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
   rw [Qgr _ hts]
   split_ifs
   . rw [h1, sub_right_comm]
   . rw [sub_right_comm]
 . ext f x
   have h1 := congrFun (LinearMap.congr_fun (hM φ) f) (x.1, x.2 - es s)
   simp only [Module.End.mul_apply, Qd, mulC, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
   rw [Qgr _ (Ne.symm hts)] at h1 ⊢
   split_ifs
   . exact h1
   . rfl
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qd6 : ∀ t t', t ≤ t' -> Ot d t ≤ Qtl t' := by
 intro t
 induction t using Nat.strong_induction_on with
 | _ t ih =>
   intro t' htt'
   apply Subring.closure_le.mpr
   rintro o ((⟨c, -, rfl⟩ | ⟨a, rfl⟩) | ⟨s, hs, rfl⟩)
   . exact Qqw t' c
   . exact Qr8 t' a
   . exact Qbp d fun _ => Qpk (by omega) (ih s hs t' (by omega) (hd s))
end S2R
namespace S2R
open TemplateF FinalX CC
lemma Qgs {R : Type} [Ring R] {s : Set R} (h : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) :
   ∀ a ∈ Subring.closure s, ∀ b ∈ Subring.closure s, a * b = b * a := by
 have h1 : Subring.closure s ≤ Subring.centralizer s :=
   Subring.closure_le.mpr fun x hx => Subring.mem_centralizer_iff.mpr fun g hg => h g hg x hx
 have h2 : Subring.closure s ≤ Subring.centralizer (Subring.closure s : Set R) :=
   Subring.closure_le.mpr fun x hx => Subring.mem_centralizer_iff.mpr fun g hg =>
     (Subring.mem_centralizer_iff.mp (h1 hg) x hx).symm
 intro a ha b hb
 exact Subring.mem_centralizer_iff.mp (h2 hb) a ha
lemma Qbg (c : Z5) (o : EF) : scal c * o = o * scal c := by
 ext f x; simp [scal]
lemma Qqx (a b : Pt2) : sig a * sig b = sig b * sig a := by
 ext f x; simp only [sig, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 2; abel
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qio (t : ℕ) (a : Pt2) : sig a ∈ Ot d t := Subring.subset_closure (Or.inl (Or.inr ⟨a, rfl⟩))
lemma Qd7 {s t : ℕ} (h : s < t) : tw d s ∈ Ot d t :=
 Subring.subset_closure (Or.inr ⟨s, h, rfl⟩)
lemma Qgt {N : ℕ} (h1 : d N = 1) : Ot d (N + 1) ≤ Ot d N := by
 apply Subring.closure_le.mpr
 rintro o ((h | h) | ⟨t, ht, rfl⟩)
 . exact Subring.subset_closure (Or.inl (Or.inl h))
 . exact Subring.subset_closure (Or.inl (Or.inr h))
 . rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
   . exact Qd7 hd h
   . rw [Qbx d h1]; exact (Ot d _).one_mem
lemma Qr9 : ∀ t, ∀ a ∈ Ot d t, ∀ b ∈ Ot d t, a * b = b * a := by
 intro t
 induction t using Nat.strong_induction_on with
 | _ t ih =>
   have hTs : ∀ s < t, ∀ g ∈ gensT d s ∪ {tw d s}, g * tw d s = tw d s * g := by
     intro s hs g hg
     rcases hg with hg | hg
     . have hgO : g ∈ Ot d s := Subring.subset_closure hg
       by_cases h1 : d s = 1
       . rw [Qbx d h1, mul_one, one_mul]
       . rw [Qbc d h1]
         exact Qob (Qd6 hd s s le_rfl hgO) (ih s hs g hgO (d s) (hd s))
     . rw [Set.mem_singleton_iff.mp hg]
   apply Qgs
   rintro a ((⟨c, -, rfl⟩ | ⟨a', rfl⟩) | ⟨s, hs, rfl⟩) b ((⟨c', -, rfl⟩ | ⟨b', rfl⟩) | ⟨s', hs', rfl⟩)
   . exact Qbg _ _
   . exact Qbg _ _
   . exact Qbg _ _
   . exact (Qbg _ _).symm
   . exact Qqx _ _
   . exact hTs s' hs' _ (Or.inl (Or.inl (Or.inr ⟨a', rfl⟩)))
   . exact (Qbg _ _).symm
   . exact (hTs s hs _ (Or.inl (Or.inl (Or.inr ⟨b', rfl⟩)))).symm
   . rcases lt_trichotomy s s' with hlt | rfl | hgt
     . exact hTs s' hs' _ (Or.inl (Or.inr ⟨s, hlt, rfl⟩))
     . rfl
     . exact (hTs s hs _ (Or.inl (Or.inr ⟨s', hgt, rfl⟩))).symm
lemma Qn : ∀ a ∈ Os d, ∀ b ∈ Os d, a * b = b * a := by
 apply Qgs
 intro a ha b hb
 have hmem : ∀ g ∈ Qjm d, ∃ t, g ∈ gensT d t := by
   rintro g ((h | h) | ⟨s, rfl⟩)
   . exact ⟨0, Or.inl (Or.inl h)⟩
   . exact ⟨0, Or.inl (Or.inr h)⟩
   . exact ⟨s + 1, Or.inr ⟨s, Nat.lt_succ_self s, rfl⟩⟩
 obtain ⟨t, ht⟩ := hmem a ha
 obtain ⟨t', ht'⟩ := hmem b hb
 have mono : ∀ {u v : ℕ}, u ≤ v -> gensT d u ⊆ gensT d v := by
   intro u v huv g hg
   rcases hg with hg | ⟨s, hs, rfl⟩
   . exact Or.inl hg
   . exact Or.inr ⟨s, lt_of_lt_of_le hs huv, rfl⟩
 exact Qr9 hd (max t t') a (Subring.subset_closure (mono (le_max_left _ _) ht)) b
   (Subring.subset_closure (mono (le_max_right _ _) ht'))
end S2R
namespace S2R
open TemplateF FinalX CC
section Pow5
variable (t : ℕ)
lemma Qsa (c : ZMod 5) : shC t * ind t c = ind t (c + 1) * shC t := by
 ext f x
 simp only [Module.End.mul_apply, shC, ind, mulC, LinearMap.coe_mk, AddHom.coe_mk, Qe2]
 congr 1
 by_cases h : x.2 t = c + 1
 . rw [if_pos (by rw [h]; ring), if_pos h]
 . rw [if_neg (fun h' => h (by rw [<- h']; ring)), if_neg h]
lemma Qbj {a b : ZMod 5} (hab : a ≠ b) : ind t a * ind t b = 0 := by
 ext f x
 simp only [Module.End.mul_apply, ind, mulC, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
   Pi.zero_apply]
 split_ifs with h1 h2 <;> simp_all
lemma Qsb : ind t 0 + ind t 1 + ind t 2 + ind t 3 + ind t 4 = 1 := by
 ext f x
 simp only [LinearMap.add_apply, ind, mulC, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
   Module.End.one_apply]
 generalize x.2 t = z
 rcases (show z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 by revert z; decide) with rfl | rfl | rfl | rfl | rfl <;>
   simp [show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide, show (0 : ZMod 5) ≠ 3 by decide,
     show (0 : ZMod 5) ≠ 4 by decide, show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
     show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide, show (2 : ZMod 5) ≠ 4 by decide,
     show (3 : ZMod 5) ≠ 4 by decide, show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide,
     show (3 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
     show (3 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
     show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]
lemma Qqy : shC t ^ 5 = 1 := by
 ext f x
 simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, shC, LinearMap.coe_mk, AddHom.coe_mk,
   Module.End.one_apply]
 congr 2
 ext i
 simp only [Finsupp.coe_sub, Pi.sub_apply]
 by_cases hi : i = t
 . subst hi; rw [Qnp]
   have : (x.2 i : ZMod 5) - 1 - 1 - 1 - 1 - 1 = x.2 i - 5 := by ring
   rw [this, show (5 : ZMod 5) = 0 by decide, sub_zero]
 . rw [es_ne hi]; ring
variable {t} {d : EF} (hS : d * shC t = shC t * d) (hM : ∀ φ, d * mulC t φ = mulC t φ * d)
include hS hM
lemma Qip : Qd t d ^ 5 = d := by
 have hDS : (d - 1) * shC t = shC t * (d - 1) := by rw [sub_mul, mul_sub, hS, one_mul, mul_one]
 have hDI : ∀ c, (d - 1) * ind t c = ind t c * (d - 1) := fun c => by
   rw [sub_mul, mul_sub, one_mul, mul_one, ind, hM]
 have hT : Qd t d = shC t * (1 + ind t 4 * (d - 1)) := by
   rw [Qlj]; congr 1; rw [mul_sub, mul_one]; abel
 have hQS : ∀ (c : ZMod 5) X, (1 + ind t (c + 1) * (d - 1)) * (shC t * X)
     = shC t * ((1 + ind t c * (d - 1)) * X) := by
   intro c X
   rw [add_mul, one_mul, add_mul, one_mul, mul_add]
   congr 1
   calc ind t (c + 1) * (d - 1) * (shC t * X) = ind t (c + 1) * ((d - 1) * shC t) * X := by
         simp only [mul_assoc]
     _ = ind t (c + 1) * (shC t * (d - 1)) * X := by rw [hDS]
     _ = (ind t (c + 1) * shC t) * (d - 1) * X := by simp only [mul_assoc]
     _ = (shC t * ind t c) * (d - 1) * X := by rw [Qsa]
     _ = shC t * (ind t c * (d - 1) * X) := by simp only [mul_assoc]
 have e4 : (4 : ZMod 5) = 3 + 1 := by decide
 have e3 : (3 : ZMod 5) = 2 + 1 := by decide
 have e2 : (2 : ZMod 5) = 1 + 1 := by decide
 have e1 : (1 : ZMod 5) = 0 + 1 := by decide
 have h5 : Qd t d ^ 5 = shC t ^ 5 * ((1 + ind t 0 * (d - 1)) * ((1 + ind t 1 * (d - 1)) *
     ((1 + ind t 2 * (d - 1)) * ((1 + ind t 3 * (d - 1)) * (1 + ind t 4 * (d - 1)))))) := by
   rw [hT]
   simp only [pow_succ, pow_zero, one_mul, mul_assoc]
   rw [e4, hQS 3, hQS 3, hQS 3, hQS 3, <- e4]
   rw [e3, hQS 2, hQS 2, hQS 2, <- e3]
   rw [e2, hQS 1, hQS 1, <- e2]
   rw [e1, hQS 0, <- e1]
 have key : ∀ (a : ZMod 5) (R : EF), ind t a * R = 0 -> R * (d - 1) = (d - 1) * R →
     (1 + ind t a * (d - 1)) * (1 + R * (d - 1)) = 1 + (ind t a + R) * (d - 1) := by
   intro a R h0 hRD
   have h3 : ind t a * (d - 1) * (R * (d - 1)) = 0 := by
     rw [mul_assoc, <- mul_assoc (d - 1) R, <- hRD, mul_assoc R, <- mul_assoc (ind t a) R, h0, zero_mul]
   rw [add_mul, one_mul, mul_add, mul_one, h3, add_zero, add_mul]; abel
 rw [h5, key 3 _ (Qbj t (by decide)) (hDI 4).symm]
 rw [key 2 (ind t 3 + ind t 4) (by rw [mul_add, Qbj t (by decide), Qbj t (by decide), add_zero])
   (by rw [add_mul, mul_add, (hDI 3).symm, (hDI 4).symm])]
 rw [key 1 (ind t 2 + (ind t 3 + ind t 4))
   (by rw [mul_add, mul_add, Qbj t (by decide), Qbj t (by decide), Qbj t (by decide)]; simp)
   (by rw [add_mul, add_mul, mul_add, mul_add, (hDI 2).symm, (hDI 3).symm, (hDI 4).symm])]
 rw [key 0 (ind t 1 + (ind t 2 + (ind t 3 + ind t 4)))
   (by rw [mul_add, mul_add, mul_add, Qbj t (by decide), Qbj t (by decide),
     Qbj t (by decide), Qbj t (by decide)]; simp)
   (by rw [add_mul, add_mul, add_mul, mul_add, mul_add, mul_add, (hDI 1).symm, (hDI 2).symm,
     (hDI 3).symm, (hDI 4).symm])]
 have hsum : ind t 0 + (ind t 1 + (ind t 2 + (ind t 3 + ind t 4))) = 1 := by
   rw [<- Qsb t]; abel
 rw [hsum, one_mul, Qqy, one_mul]
 abel
end Pow5
end S2R
namespace S2R
open TemplateF FinalX CC
variable (d : ℕ -> EF)
def Tsh (s : ℕ) : EF := tw d s
def tm (e : ℕ -> ℕ) : ℕ -> EF
 | 0 => 1
 | N + 1 => tm e N * Tsh d N ^ e N
def monos (N : ℕ) : Set (EF) :=
 {m | ∃ c ∈ Coef.Lam, ∃ g : Pt2, ∃ e : ℕ -> ℕ, (∀ t, e t < 5) ∧ (∀ t, d t = 1 -> e t = 0) ∧
   m = scal c * (sig g * tm d e N)}
def Mspan (N : ℕ) : AddSubgroup (EF) := AddSubgroup.closure (monos d N)
def lmSub (N : ℕ) : Subring (EF) where
 carrier := {m | ∀ x ∈ Mspan d N, m * x ∈ Mspan d N}
 mul_mem' := fun ha hb x hx => by rw [mul_assoc]; exact ha _ (hb x hx)
 one_mem' := fun x hx => by rwa [one_mul]
 add_mem' := fun ha hb x hx => by rw [add_mul]; exact AddSubgroup.add_mem _ (ha x hx) (hb x hx)
 zero_mem' := fun x _ => by rw [zero_mul]; exact AddSubgroup.zero_mem _
 neg_mem' := fun {m} ha x hx => by
   have e : -m * x = -(m * x) := by ext f; simp
   rw [e]; exact AddSubgroup.neg_mem _ (ha x hx)
lemma Qmv {N : ℕ} {m : EF} (h : ∀ x ∈ monos d N, m * x ∈ Mspan d N) :
   m ∈ lmSub d N := by
 intro x hx
 induction hx using AddSubgroup.closure_induction with
 | mem x hx => exact h x hx
 | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
 | add x y _ _ hx hy => rw [mul_add]; exact AddSubgroup.add_mem _ hx hy
 | neg x _ hx =>
   have e : m * -x = -(m * x) := by ext f; simp
   rw [e]; exact AddSubgroup.neg_mem _ hx
lemma Qq {t t' : ℕ} (h : t ≤ t') : Ot d t ≤ Ot d t' := by
 apply Subring.closure_mono
 rintro o (ho | ⟨s, hs, rfl⟩)
 . exact Or.inl ho
 . exact Or.inr ⟨s, lt_of_lt_of_le hs h, rfl⟩
variable {d} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qbf (s : ℕ) : Tsh d s ∈ Os d := Subring.subset_closure (Or.inr ⟨s, rfl⟩)
lemma Ql (a : Pt2) : sig a ∈ Os d := Subring.subset_closure (Or.inl (Or.inr ⟨a, rfl⟩))
lemma Qfj (e : ℕ -> ℕ) : ∀ N, tm d e N ∈ Os d
 | 0 => (Os d).one_mem
 | N + 1 => (Os d).mul_mem (Qfj e N) ((Os d).pow_mem (Qbf hd N) _)
lemma Qiq (e : ℕ -> ℕ) : ∀ N, ∀ s < N, Tsh d s * tm d e N = tm d (Function.update e s (e s + 1)) N := by
 intro N
 induction N with
 | zero => intro s hs; omega
 | succ N ih =>
   intro s hs
   simp only [tm]
   rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
   . rw [<- mul_assoc, ih s hlt, Function.update_of_ne (by omega)]
   . have hfix : ∀ k ≤ s, tm d (Function.update e s (e s + 1)) k = tm d e k := by
       intro k
       induction k with
       | zero => intro _; rfl
       | succ k ihk =>
         intro hk; simp only [tm]; rw [ihk (by omega), Function.update_of_ne (by omega)]
     rw [hfix s le_rfl, Function.update_self, pow_succ', <- mul_assoc, <- mul_assoc,
       Qn hd _ (Qbf hd s) _ (Qfj hd e s)]
lemma Qhh (e : ℕ -> ℕ) {N s : ℕ} (hs : s < N) (he : e s = 4) :
   Tsh d s * tm d e N = d s * tm d (Function.update e s 0) N := by
 rw [Qiq hd e N s hs, he]
 have h5 : tm d (Function.update e s 5) N = Tsh d s ^ 5 * tm d (Function.update e s 0) N := by
   have : ∀ k : ℕ, tm d (Function.update e s k) N = Tsh d s ^ k * tm d (Function.update e s 0) N := by
     intro k
     induction k with
     | zero => simp
     | succ k ih =>
       have := Qiq hd (Function.update e s k) N s hs
       rw [Function.update_self, Function.update_idem] at this
       rw [<- this, ih, <- mul_assoc, pow_succ']
   exact this 5
 rw [h5, Tsh]
 by_cases h1 : d s = 1
 . rw [Qbx d h1, h1, one_pow]
 . rw [Qbc d h1, Qip]
   . exact ((Qd6 hd s s le_rfl) (hd s)).1
   . exact ((Qd6 hd s s le_rfl) (hd s)).2
omit hd in
lemma Qnq (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1) (s : ℕ) : Tsh d s (fun _ => 1) = fun _ => 1 := by
 rw [Tsh]
 by_cases h1 : d s = 1
 . rw [Qbx d h1]; rfl
 . rw [Qbc d h1]; exact Q8 s (hd1 s)
lemma Qfz (s : ℕ) : Tsh d s ^ 5 = d s := by
 rw [Tsh]
 by_cases h1 : d s = 1
 . rw [Qbx d h1, h1, one_pow]
 . rw [Qbc d h1]
   exact Qip ((Qd6 hd s s le_rfl) (hd s)).1 ((Qd6 hd s s le_rfl) (hd s)).2
lemma Qhz : ∀ t N, t ≤ N -> Ot d t ≤ lmSub d N := by
 intro t
 induction t using Nat.strong_induction_on with
 | _ t ih =>
   intro N htN
   apply Subring.closure_le.mpr
   rintro o ((⟨c', hc', rfl⟩ | ⟨a, rfl⟩) | ⟨s, hs, rfl⟩) <;> apply Qmv <;>
     rintro x ⟨c, hc, g, e, he, hz, rfl⟩
   . apply AddSubgroup.subset_closure
     exact ⟨c' * c, Coef.Lam.mul_mem hc' hc, g, e, he, hz, by simp [scal, smul_smul, mul_comm]⟩
   . apply AddSubgroup.subset_closure
     refine ⟨c, hc, a + g, e, he, hz, ?_⟩
     rw [<- mul_assoc, <- Qbg, mul_assoc, <- mul_assoc (sig a)]
     congr 2
     ext f x; simp only [sig, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 2; abel
   . by_cases hs1 : d s = 1
     . rw [Qbx d hs1, one_mul]; exact AddSubgroup.subset_closure ⟨c, hc, g, e, he, hz, rfl⟩
     have hcomm : Tsh d s * (scal c * (sig g * tm d e N)) = scal c * (sig g * (Tsh d s * tm d e N)) := by
       rw [<- mul_assoc, Qn hd _ (Qbf hd s) _ (Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))),
         mul_assoc, <- mul_assoc (Tsh d s), Qn hd _ (Qbf hd s) _ (Ql hd g), mul_assoc]
     change Tsh d s * _ ∈ _
     rw [hcomm]
     by_cases h4 : e s = 4
     . rw [Qhh hd e (by omega) h4]
       have hdlm : d s ∈ lmSub d N := ih s hs N (by omega) (hd s)
       have hx : scal c * (sig g * tm d (Function.update e s 0) N) ∈ Mspan d N :=
         AddSubgroup.subset_closure ⟨c, hc, g, _, fun t => by
           rw [Function.update_apply]; split_ifs
           . omega
           . exact he t, fun t ht => by
           rw [Function.update_apply]; split_ifs
           . rfl
           . exact hz t ht, rfl⟩
       have := hdlm _ hx
       rwa [<- mul_assoc, Qn hd _ (hd s |> Qm d s) _
           (Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))), mul_assoc, <- mul_assoc (d s),
         Qn hd _ (hd s |> Qm d s) _ (Ql hd g), mul_assoc] at this
     . apply AddSubgroup.subset_closure
       refine ⟨c, hc, g, _, fun t => ?_, fun t ht1 => ?_, by rw [Qiq hd e N s (by omega)]⟩
       . rw [Function.update_apply]; split_ifs with ht
         . subst ht; have := he t; omega
         . exact he t
       . rw [Function.update_apply]; split_ifs with ht
         . subst ht; exact absurd ht1 hs1
         . exact hz t ht1
lemma Qdk (N : ℕ) : (1 : EF) ∈ Mspan d N := by
 apply AddSubgroup.subset_closure
 refine ⟨1, Coef.Lam.one_mem, 0, 0, fun _ => by norm_num, fun _ _ => rfl, ?_⟩
 have h0 : ∀ N, tm d 0 N = 1 := by
   intro N; induction N with
   | zero => rfl
   | succ N ih => simp [tm, ih]
 rw [h0]; ext f x; simp [scal, sig]
lemma Qqz {o : EF} (ho : o ∈ Os d) : ∃ N, o ∈ Mspan d N := by
 have hdir : ∀ o ∈ Os d, ∃ t, o ∈ Ot d t := by
   intro o ho
   induction ho using Subring.closure_induction with
   | mem o ho =>
     rcases ho with (h | h) | ⟨s, rfl⟩
     . exact ⟨0, Subring.subset_closure (Or.inl (Or.inl h))⟩
     . exact ⟨0, Subring.subset_closure (Or.inl (Or.inr h))⟩
     . exact ⟨s + 1, Subring.subset_closure (Or.inr ⟨s, Nat.lt_succ_self s, rfl⟩)⟩
   | zero => exact ⟨0, (Ot d 0).zero_mem⟩
   | one => exact ⟨0, (Ot d 0).one_mem⟩
   | add a b _ _ ha hb =>
     obtain ⟨t, ht⟩ := ha; obtain ⟨t', ht'⟩ := hb
     exact ⟨max t t', (Ot d _).add_mem (Qq d (le_max_left _ _) ht) (Qq d (le_max_right _ _) ht')⟩
   | mul a b _ _ ha hb =>
     obtain ⟨t, ht⟩ := ha; obtain ⟨t', ht'⟩ := hb
     exact ⟨max t t', (Ot d _).mul_mem (Qq d (le_max_left _ _) ht) (Qq d (le_max_right _ _) ht')⟩
   | neg a _ ha => obtain ⟨t, ht⟩ := ha; exact ⟨t, (Ot d t).neg_mem ht⟩
 obtain ⟨t, ht⟩ := hdir o ho
 refine ⟨t, ?_⟩
 have := Qhz hd t t le_rfl ht 1 (Qdk hd t)
 rwa [mul_one] at this
end S2R
namespace S2R
open TemplateF FinalX CC
variable (d : ℕ -> EF)
lemma Qjp (s : ℕ) (D : EF) (f : Fx) {p : Pt2} {j : Jx} (h : j s ≠ 0) :
   Qd s D f (p, j) = f (p, j - es s) := by
 simp [Qd, h]
lemma Qhb (j : Jx) (s k : ℕ) : (j - k • es s) s = j s - k := by
 simp [es]
lemma Qkr (s : ℕ) (hs1 : d s ≠ 1) (f : Fx) (p : Pt2) {j : Jx} (hj : j s = 4) :
   ∀ k ≤ 4, (Tsh d s ^ k) f (p, j) = f (p, j - k • es s) := by
 intro k
 induction k generalizing f with
 | zero => intro _; simp
 | succ k ih =>
   intro hk
   rw [pow_succ, Module.End.mul_apply, ih _ (by omega), Tsh, Qbc d hs1, Qjp]
   . congr 2; rw [succ_nsmul, sub_add_eq_sub_sub]
   . rw [Qhb, hj]
     have hk3 : k ≤ 3 := by omega
     interval_cases k <;> decide
def Esh (e : ℕ -> ℕ) (N : ℕ) : Jx := ∑ t ∈ Finset.range N, e t • es t
lemma Qlk (e : ℕ -> ℕ) {N i : ℕ} (h : N ≤ i) : Esh e N i = 0 := by
 simp only [Esh, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply]
 refine Finset.sum_eq_zero fun t ht => ?_
 have : i ≠ t := by simp at ht; omega
 simp [es, Finsupp.single_apply, Ne.symm this]
lemma Qd8 (e : ℕ -> ℕ) {N i : ℕ} (h : i < N) : Esh e N i = e i := by
 simp only [Esh, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply]
 rw [Finset.sum_eq_single i]
 . simp [es]
 . intro t _ ht; simp [es, Finsupp.single_apply, ht]
 . intro hi; simp at hi; omega
lemma Qq0 (e : ℕ -> ℕ) (he : ∀ t, e t ≤ 4) (hz : ∀ t, d t = 1 -> e t = 0) :
   ∀ N (f : Fx) (p : Pt2) (j : Jx), (∀ t < N, j t = 4) -> tm d e N f (p, j) = f (p, j - Esh e N) := by
 intro N
 induction N with
 | zero => intro f p j _; simp [tm, Esh]
 | succ N ih =>
   intro f p j hj
   simp only [tm, Module.End.mul_apply]
   rw [ih _ p j (fun t ht => hj t (by omega))]
   have hjN : (j - Esh e N) N = 4 := by
     rw [Finsupp.coe_sub, Pi.sub_apply, Qlk e le_rfl, sub_zero]
     exact hj N (Nat.lt_succ_self N)
   by_cases hN1 : d N = 1
   . rw [hz N hN1, pow_zero, Module.End.one_apply]
     congr 2
     simp only [Esh, Finset.sum_range_succ, hz N hN1, zero_smul, add_zero]
   rw [Qkr d N hN1 f p hjN (e N) (he N)]
   congr 2
   simp only [Esh, Finset.sum_range_succ]
   abel
lemma Qq1 {e e' : ℕ -> ℕ} : ∀ N, (∀ t < N, e t = e' t) -> tm d e N = tm d e' N := by
 intro N
 induction N with
 | zero => intro _; rfl
 | succ N ih => intro h; simp only [tm]; rw [ih (fun t ht => h t (by omega)), h N (Nat.lt_succ_self N)]
lemma Q6 {l : Pt2} : l ∈ Gen.Lat ↔ ∀ i, ∃ n : ℤ, coord i l = n := by
 constructor
 . intro hl
   induction hl using AddSubgroup.closure_induction with
   | mem l hl =>
     intro i
     rcases hl with rfl | rfl <;> fin_cases i
     . exact ⟨1, by simp [coord, Qb]⟩
     . exact ⟨0, by simp [coord, Qb]⟩
     . exact ⟨0, by simp [coord, Qb]⟩
     . exact ⟨1, by simp [coord, Qb]⟩
   | zero => intro i; exact ⟨0, by fin_cases i <;> simp [coord]⟩
   | add l l' _ _ ih ih' =>
     intro i
     obtain ⟨n, hn⟩ := ih i; obtain ⟨n', hn'⟩ := ih' i
     refine ⟨n + n', ?_⟩
     fin_cases i <;> simp [coord] at hn hn' ⊢ <;> rw [hn, hn']
   | neg l _ ih =>
     intro i
     obtain ⟨n, hn⟩ := ih i
     refine ⟨-n, ?_⟩
     fin_cases i <;> simp [coord] at hn ⊢ <;> rw [hn]
 . intro h
   obtain ⟨n0, h0⟩ := h 0
   obtain ⟨n1, h1⟩ := h 1
   have e : l = n0 • Qb 0 + n1 • Qb 1 := by
     have c0 : coord 0 l = coord 0 (n0 • Qb 0 + n1 • Qb 1) := by
       rw [h0]; simp [coord, Qb]
     have c1 : coord 1 l = coord 1 (n0 • Qb 0 + n1 • Qb 1) := by
       rw [h1]; simp [coord, Qb]
     simp only [coord] at c0 c1
     refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
     . simpa using c0
     . simpa using c1
   rw [e]
   exact Gen.Lat.add_mem (Gen.Lat.zsmul_mem (AddSubgroup.subset_closure (by simp)) n0)
     (Gen.Lat.zsmul_mem (AddSubgroup.subset_closure (by simp)) n1)
end S2R
namespace S2R
open TemplateF FinalX CC
variable (d : ℕ -> EF)
abbrev Key := Pt2 × (ℕ -> ℕ)
def mono (N : ℕ) (k : Key) : EF := sig k.1 * tm d k.2 N
lemma Qh0 (a b : Z5) : scal (a + b) = scal a + scal b := by simp [scal, add_smul]
lemma Qbq : scal 0 = 0 := by simp [scal]
lemma Qdl {N : ℕ} {o : EF} (ho : o ∈ Mspan d N) :
   ∃ F : Key →₀ Z5, (∀ k, F k ∈ Coef.Lam) ∧ (∀ k ∈ F.support, (∀ t, k.2 t < 5) ∧ ∀ t, d t = 1 -> k.2 t = 0) ∧
     o = F.sum (fun k c => scal c * mono d N k) := by
 classical
 induction ho using AddSubgroup.closure_induction with
 | mem o ho =>
   obtain ⟨c, hc, g, e, he, hz, rfl⟩ := ho
   refine ⟨Finsupp.single (g, e) c, fun k => ?_, fun k hk => ?_, ?_⟩
   . rw [Finsupp.single_apply]; split_ifs
     . exact hc
     . exact Coef.Lam.zero_mem
   . have := Finsupp.support_single_subset hk
     rw [Finset.mem_singleton] at this; rw [this]; exact ⟨he, hz⟩
   . rw [Finsupp.sum_single_index (by rw [Qbq, zero_mul])]; rfl
 | zero => exact ⟨0, fun _ => Coef.Lam.zero_mem, by simp, by simp⟩
 | add a b _ _ ha hb =>
   obtain ⟨F, hF, hFs, rfl⟩ := ha
   obtain ⟨G, hG, hGs, rfl⟩ := hb
   refine ⟨F + G, fun k => Coef.Lam.add_mem (hF k) (hG k), fun k hk => ?_, ?_⟩
   . rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
     . exact hFs k h
     . exact hGs k h
   . rw [Finsupp.sum_add_index' (by intro; rw [Qbq, zero_mul])
       (by intros; rw [Qh0, add_mul])]
 | neg a _ ha =>
   obtain ⟨F, hF, hFs, rfl⟩ := ha
   refine ⟨-F, fun k => by simpa using Coef.Lam.neg_mem (hF k), fun k hk => hFs k (by simpa using hk), ?_⟩
   rw [Finsupp.sum_neg_index (by intro; rw [Qbq, zero_mul])]
   have hn : ∀ (c : Z5) (m : EF), scal (-c) * m = -(scal c * m) := by
     intro c m; ext f x; simp [scal]
   simp only [Finsupp.sum, hn, Finset.sum_neg_distrib]
def norm (N : ℕ) (k : Key) : Key :=
 ((QuotientAddGroup.mk k.1 : Gen.Torus).out, fun t => if t < N then k.2 t else 0)
lemma Qe3 (g : Pt2) : g - (QuotientAddGroup.mk g : Gen.Torus).out ∈ Gen.Lat := by
 have h := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (QuotientAddGroup.mk g : Gen.Torus))
 have e : g - (QuotientAddGroup.mk g : Gen.Torus).out = -(QuotientAddGroup.mk g : Gen.Torus).out + g := by abel
 rw [e]; exact h
lemma Qdm {g g' : Pt2} (hg : g - g' ∈ Gen.Lat) {h : Fx} (hh : Inv sX h) : sig g h = sig g' h := by
 funext x
 simp only [sig, LinearMap.coe_mk, AddHom.coe_mk]
 exact hh _ _ ⟨rfl, by rw [sub_sub_sub_cancel_left, <- Gen.Lat.neg_mem_iff, neg_sub]; exact hg⟩
variable {d} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qka {N : ℕ} (k : Key) {f : Fx} (hf : Inv sX f) : mono d N (norm N k) f = mono d N k f := by
 simp only [mono, norm, Module.End.mul_apply]
 rw [Qq1 d N (e' := k.2) (fun t ht => by simp [ht])]
 have hinv : Inv sX (tm d k.2 N f) := Qfi hd _ (Qfj hd k.2 N) f hf
 exact (Qdm (by rw [<- Gen.Lat.neg_mem_iff, neg_sub]; exact Qe3 k.1) hinv)
lemma Qh1 {N : ℕ} (F : Key →₀ Z5) {f : Fx} (hf : Inv sX f) :
   (F.sum (fun k c => scal c * mono d N k)) f
     = ((F.mapDomain (norm N)).sum (fun k c => scal c * mono d N k)) f := by
 classical
 rw [Finsupp.sum_mapDomain_index (by intro; rw [Qbq, zero_mul]) (by intros; rw [Qh0, add_mul])]
 simp only [Finsupp.sum, LinearMap.sum_apply, Module.End.mul_apply, Qka hd _ hf]
end S2R
namespace S2R
open TemplateF FinalX CC Template
lemma Qct (S : Finset Pt2) : ∃ L, ∀ g ∈ S, ∀ i, Lev L (coord i g) := by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨0, by simp⟩
 | insert g S _ ih =>
   obtain ⟨L, hL⟩ := ih
   obtain ⟨n0, h0⟩ := Qg 0 g
   obtain ⟨n1, h1⟩ := Qg 1 g
   refine ⟨L + n0 + n1, fun g' hg' i => ?_⟩
   rcases Finset.mem_insert.mp hg' with rfl | hg'
   . fin_cases i
     . exact Qi h0 (by omega)
     . exact Qi h1 (by omega)
   . exact Qi (hL g' hg' i) (by omega)
lemma Qks {L ℓ : ℕ} {y : ℚ} (hy : Lev L y) (hL : L ≤ ℓ) :
   ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * y⌋) ↔ ∃ n : ℤ, y = n := by
 obtain ⟨A, hA⟩ := hy
 have e : (5 : ℚ) ^ ℓ * y = (((5 : ℤ) ^ (ℓ - L) * A : ℤ) : ℚ) := by
   rw [show ℓ = (ℓ - L) + L by omega, pow_add, mul_assoc, hA]; push_cast
   rw [show ℓ - L + L - L = ℓ - L by omega]
 rw [e, Int.floor_intCast]
 constructor
 . rintro ⟨m, hm⟩
   refine ⟨m, ?_⟩
   have h5 : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
   apply mul_left_cancel₀ h5
   rw [e, hm]; push_cast; ring
 . rintro ⟨n, rfl⟩
   refine ⟨n, ?_⟩
   have h5 : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
   have : (((5 : ℤ) ^ (ℓ - L) * A : ℤ) : ℚ) = (((5 : ℤ) ^ ℓ * n : ℤ) : ℚ) := by
     rw [<- e]; push_cast; ring
   exact_mod_cast this
lemma Qgh {L ℓ : ℕ} {y : ℚ} (hy : Lev L y) (hL : L < ℓ) :
   ¬ ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * (y - ((5 : ℚ) ^ ℓ)⁻¹)⌋) := by
 obtain ⟨A, hA⟩ := hy
 have e : (5 : ℚ) ^ ℓ * (y - ((5 : ℚ) ^ ℓ)⁻¹) = (((5 : ℤ) ^ (ℓ - L) * A - 1 : ℤ) : ℚ) := by
   have h5 : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
   rw [mul_sub, mul_inv_cancel₀ h5, show ℓ = (ℓ - L) + L by omega, pow_add, mul_assoc, hA]; push_cast
   rw [show ℓ - L + L - L = ℓ - L by omega]
 rw [e, Int.floor_intCast]
 intro h
 have h5 : (5 : ℤ) ∣ (5 : ℤ) ^ (ℓ - L) * A - 1 :=
   (dvd_pow_self 5 (by omega : ℓ ≠ 0)).trans h
 have h5' : (5 : ℤ) ∣ (5 : ℤ) ^ (ℓ - L) * A := (dvd_pow_self 5 (by omega : ℓ - L ≠ 0)).mul_right A
 have := (Int.dvd_sub h5' h5)
 simp at this
def pre (N : ℕ) (j0 : Jx) (j : Jx) : Z5 := if ∀ t < N, j t = j0 t then 1 else 0
def tau (ℓ : ℕ) (q h : Pt2) (N : ℕ) (j0 : Jx) : Fx :=
 fun x => (cell ℓ q x.1 - cell ℓ (q + h) x.1) * pre N j0 x.2
lemma Qjq (ℓ : ℕ) (q h : Pt2) (N : ℕ) (j0 : Jx) : tau ℓ q h N j0 ∈ ZB := by
 have hdiff : cell ℓ q - cell ℓ (q + h) ∈ L0 := by
   have := AddSubgroup.neg_mem _ (Qgq h (Qcs ℓ q))
   rw [Qe1, neg_sub] at this; exact this
 have hsl : ∀ j, slice (tau ℓ q h N j0) j = pre N j0 j • (cell ℓ q - cell ℓ (q + h)) := by
   intro j; funext p; simp [slice, tau, mul_comm]
 refine ⟨⟨N, fun p j j' hjj => ?_⟩, fun j => ?_, fun j j' => ?_⟩
 . simp only [tau, pre]
   congr 2
   exact propext ⟨fun h t ht => (hjj t ht) ▸ h t ht, fun h t ht => (hjj t ht).symm ▸ h t ht⟩
 . rw [hsl]
   simp only [pre]; split_ifs
   . rw [one_smul]; exact AddSubgroup.sub_mem _ (Qcs ℓ q) (Qcs ℓ _)
   . rw [zero_smul]; exact AddSubgroup.zero_mem _
 . rw [hsl, hsl, <- sub_smul]
   simp only [pre]; split_ifs
   . rw [sub_self, zero_smul]; exact AddSubgroup.zero_mem _
   . rw [sub_zero, one_smul]; exact hdiff
   . rw [zero_sub, neg_smul, one_smul]; exact AddSubgroup.neg_mem _ hdiff
   . rw [sub_self, zero_smul]; exact AddSubgroup.zero_mem _
end S2R
namespace S2R
open TemplateF FinalX CC Template
lemma Qll {a b : ℕ} (ha : a < 5) (hb : b < 5) (h : (a : ZMod 5) = b) : a = b := by
 have := congrArg ZMod.val h
 rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
def hpt (ℓ : ℕ) : Pt2 := (⟨((5 : ℚ) ^ ℓ)⁻¹, ⟨ℓ, 1, by
 have : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
 rw [mul_inv_cancel₀ this]; norm_num⟩⟩, 0)
lemma Qoc (ℓ : ℕ) : coord 0 (hpt ℓ) = ((5 : ℚ) ^ ℓ)⁻¹ := by simp [coord, hpt]
lemma Qz (i : Fin 2) (x a : Pt2) : coord i (x - a) = coord i x - coord i a := by
 fin_cases i <;> simp [coord]
lemma Qmw (N : ℕ) (a b : Key) (h : (norm N b).1 - (norm N a).1 ∈ Gen.Lat) :
   (norm N a).1 = (norm N b).1 := by
 simp only [norm] at h ⊢
 have ha := QuotientAddGroup.out_eq' (QuotientAddGroup.mk a.1 : Gen.Torus)
 have hb := QuotientAddGroup.out_eq' (QuotientAddGroup.mk b.1 : Gen.Torus)
 have hab : (QuotientAddGroup.mk (QuotientAddGroup.mk a.1 : Gen.Torus).out : Gen.Torus)
     = QuotientAddGroup.mk (QuotientAddGroup.mk b.1 : Gen.Torus).out :=
   QuotientAddGroup.eq.mpr (by
     have e : -(QuotientAddGroup.mk a.1 : Gen.Torus).out + (QuotientAddGroup.mk b.1 : Gen.Torus).out
         = (QuotientAddGroup.mk b.1 : Gen.Torus).out - (QuotientAddGroup.mk a.1 : Gen.Torus).out := by abel
     rw [e]; exact h)
 rw [show (QuotientAddGroup.mk (QuotientAddGroup.mk a.1 : Gen.Torus).out : Gen.Torus) = QuotientAddGroup.mk a.1
     from ha, show (QuotientAddGroup.mk (QuotientAddGroup.mk b.1 : Gen.Torus).out : Gen.Torus) = QuotientAddGroup.mk b.1
     from hb] at hab
 rw [hab]
lemma Qmx (N : ℕ) (a b : Key) (ha : ∀ t, a.2 t < 5) (hb : ∀ t, b.2 t < 5) (jstar : Jx)
   (h : ∀ t < N, (jstar - Esh (norm N a).2 N) t = (jstar - Esh (norm N b).2 N) t) :
   (norm N a).2 = (norm N b).2 := by
 funext t
 by_cases htN : t < N
 . have e := h t htN
   rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_sub, Pi.sub_apply, Qd8 _ htN,
     Qd8 _ htN, sub_right_inj] at e
   simp only [norm, if_pos htN] at e ⊢
   exact Qll (ha t) (hb t) e
 . simp only [norm, if_neg htN]
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
include hd
open Classical in
lemma Qh2 (N L : ℕ) (k k0 : Key) (hk : ∀ t, k.2 t < 5) (hk0 : ∀ t, k0.2 t < 5)
   (hkz : ∀ t, d t = 1 -> k.2 t = 0)
   (hlev : ∀ i, Lev L (coord i ((norm N k0).1 - (norm N k).1))) :
   mono d N (norm N k) (tau (L + 1) (-(norm N k0).1) (hpt (L + 1)) N
       (Esh (fun _ => 4) N - Esh (norm N k0).2 N)) ((0 : Pt2), Esh (fun _ => 4) N)
     = if norm N k = norm N k0 then 1 else 0 := by
 have hjs : ∀ t < N, Esh (fun _ => 4) N t = 4 := fun t ht => by rw [Qd8 _ ht]; rfl
 have hsmall : ∀ t, (norm N k).2 t ≤ 4 := fun t => by
   simp only [norm]; split_ifs
   . have := hk t; omega
   . omega
 simp only [mono, Module.End.mul_apply, sig, LinearMap.coe_mk, AddHom.coe_mk, zero_sub]
 have hzn : ∀ t, d t = 1 -> (norm N k).2 t = 0 := fun t ht => by
   simp only [norm]; split_ifs
   . exact hkz t ht
   . rfl
 rw [Qq0 d _ hsmall hzn N _ _ _ hjs]
 simp only [tau, pre]
 set g := (norm N k0).1 - (norm N k).1 with hg
 have ecoord : ∀ i, coord i (-(norm N k).1 - -(norm N k0).1) = coord i g := by
   intro i; congr 1; rw [hg]; abel
 have hc2 : cell (L + 1) (-(norm N k0).1 + hpt (L + 1)) (-(norm N k).1) = 0 := by
   simp only [cell]
   rw [if_neg]
   rintro ⟨h0, -⟩
   have e : coord 0 (-(norm N k).1 - (-(norm N k0).1 + hpt (L + 1)))
       = coord 0 g - ((5 : ℚ) ^ (L + 1))⁻¹ := by
     rw [show -(norm N k).1 - (-(norm N k0).1 + hpt (L + 1)) = g - hpt (L + 1) by rw [hg]; abel,
       Qz, Qoc]
   rw [e] at h0
   exact Qgh (hlev 0) (Nat.lt_succ_self L) h0
 rw [hc2, sub_zero]
 have hiff : ∀ i, ((5 : ℤ) ^ (L + 1) ∣ ⌊(5 : ℚ) ^ (L + 1) * coord i g⌋) ↔ ∃ n : ℤ, coord i g = n :=
   fun i => Qks (hlev i) (Nat.le_succ L)
 by_cases heq : norm N k = norm N k0
 . rw [if_pos heq]
   have hg0 : g = 0 := by rw [hg, heq, sub_self]
   have hc1 : cell (L + 1) (-(norm N k0).1) (-(norm N k).1) = 1 := by
     simp only [cell, ecoord, hg0]
     rw [if_pos]; simp [coord]
   rw [hc1, one_mul, if_pos (fun t _ => by rw [heq])]
 . rw [if_neg heq]
   by_cases hl : g ∈ Gen.Lat
   . by_cases hp : ∀ t < N, (Esh (fun _ => 4) N - Esh (norm N k).2 N) t
         = (Esh (fun _ => 4) N - Esh (norm N k0).2 N) t
     . exfalso; apply heq
       exact Prod.ext (Qmw N k k0 hl) (Qmx N k k0 hk hk0 _ hp)
     . rw [if_neg hp, mul_zero]
   . have hc1 : cell (L + 1) (-(norm N k0).1) (-(norm N k).1) = 0 := by
       simp only [cell, ecoord]
       rw [if_neg]
       rintro ⟨h0, h1⟩
       exact hl (Q6.mpr fun i => by
         fin_cases i
         . exact (hiff 0).mp h0
         . exact (hiff 1).mp h1)
     rw [hc1, zero_mul]
lemma Qpl (n : ℕ) {o : EF} (ho : o ∈ Os d)
   (H : ∀ z ∈ ZB, ∀ x, ∃ v : Z5, o z x = 5 ^ n * v) :
   ∃ o' ∈ Os d, ∀ f, Inv sX f -> ((5 : Z5) ^ n) • o' f = o f := by
 classical
 obtain ⟨N, hN⟩ := Qqz hd ho
 obtain ⟨F, hFCoef.Lam, hFs, rfl⟩ := Qdl d hN
 set F' := F.mapDomain (norm N) with hF'
 have hF'Coef.Lam : ∀ k, F' k ∈ Coef.Lam := fun k => GenAux.Qc2 F hFCoef.Lam _ k
 have hF'n : ∀ k ∈ F'.support, ∃ k' ∈ F.support, k = norm N k' := by
   intro k hk
   obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
   exact ⟨k', hk', rfl⟩
 have hdiv : ∀ k0 ∈ F'.support, ∃ v ∈ Coef.Lam, F' k0 = 5 ^ n * v := by
   intro k0 hk0
   obtain ⟨k0', hk0'F, rfl⟩ := hF'n k0 hk0
   obtain ⟨L, hL⟩ := Qct (F'.support.image (fun k => (norm N k0').1 - k.1))
   set τ := tau (L + 1) (-(norm N k0').1) (hpt (L + 1)) N (Esh (fun _ => 4) N - Esh (norm N k0').2 N)
   have hτ : τ ∈ ZB := Qjq _ _ _ _ _
   obtain ⟨v, hv⟩ := H τ hτ ((0 : Pt2), Esh (fun _ => 4) N)
   have hsum := congrFun (Qh1 hd (N := N) F (Qde hτ)) ((0 : Pt2), Esh (fun _ => 4) N)
   rw [hv] at hsum
   have hcomp : ((F'.sum (fun k c => scal c * mono d N k)) τ) ((0 : Pt2), Esh (fun _ => 4) N)
       = F' (norm N k0') := by
     simp only [Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, scal,
       LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
     rw [Finset.sum_eq_single (norm N k0')]
     . rw [Qh2 hd N L k0' k0' (hFs k0' hk0'F).1 (hFs k0' hk0'F).1 (hFs k0' hk0'F).2
         (hL _ (Finset.mem_image.mpr ⟨_, hk0, rfl⟩)), if_pos rfl, mul_one]
     . intro k hk hne
       obtain ⟨k', hk'F, rfl⟩ := hF'n k hk
       rw [Qh2 hd N L k' k0' (hFs k' hk'F).1 (hFs k0' hk0'F).1 (hFs k' hk'F).2
         (hL _ (Finset.mem_image.mpr ⟨_, hk, rfl⟩)), if_neg hne, mul_zero]
     . intro h; exact absurd hk0 h
   rw [<- hF', hcomp] at hsum
   exact ⟨v, Coef.Qhw n (hF'Coef.Lam _) hsum.symm, hsum.symm⟩
 choose! w hwCoef.Lam hw using hdiv
 set G : Key →₀ Z5 := Finsupp.onFinset F'.support (fun k => if k ∈ F'.support then w k else 0)
   (fun k hk => by by_contra h; exact hk (if_neg h))
 have hG : ∀ k, (5 : Z5) ^ n * G k = F' k := by
   intro k
   simp only [G, Finsupp.onFinset_apply]; split_ifs with h
   . exact (hw k h).symm
   . rw [mul_zero]; exact (Finsupp.notMem_support_iff.mp h).symm
 have hGCoef.Lam : ∀ k, G k ∈ Coef.Lam := by
   intro k
   simp only [G, Finsupp.onFinset_apply]; split_ifs with h
   . exact hwCoef.Lam k h
   . exact Coef.Lam.zero_mem
 refine ⟨G.sum (fun k c => scal c * mono d N k), ?_, fun f hf => ?_⟩
 . exact (Os d).sum_mem fun k _ => (Os d).mul_mem (Subring.subset_closure (Or.inl (Or.inl ⟨_, hGCoef.Lam k, rfl⟩)))
     ((Os d).mul_mem (Ql hd _) (Qfj hd _ _))
 . rw [Qh1 hd (N := N) F hf]
   have e1 : ((5 : Z5) ^ n) • (G.sum (fun k c => scal c * mono d N k)) f
       = ∑ k ∈ F'.support, (5 : Z5) ^ n • (G k • mono d N k f) := by
     rw [Finsupp.sum_of_support_subset G (Finsupp.support_onFinset_subset) _ (by intro; simp [scal])]
     simp only [LinearMap.sum_apply, Module.End.mul_apply, scal, LinearMap.smul_apply,
       Module.End.one_apply, Finset.smul_sum]
   have e2 : (F'.sum (fun k c => scal c * mono d N k)) f = ∑ k ∈ F'.support, F' k • mono d N k f := by
     simp only [Finsupp.sum, LinearMap.sum_apply, Module.End.mul_apply, scal, LinearMap.smul_apply,
       Module.End.one_apply]
   rw [e1, e2]
   refine Finset.sum_congr rfl fun k _ => ?_
   rw [smul_smul, hG]
end S2R
namespace S2R
open TemplateF FinalX CC
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
def cdata : CData sX where
 O := Os d
 ZB := ZB
 fin := Qdd hd
 inv := Qfi hd
 ZB_O := fun o ho z hz => Os_ZB hd hd1 ho hz
 Qde := fun z hz => Qde hz
 Qin := fun z hz x => Qin hz x
 one_mem := by simpa using Qli (c := 1) ⟨1, by simp⟩
 cO := Qd4 d
 sat := fun n o ho H => Qpl hd n ho H
lemma Qcu : Qbw (cdata hd hd1) where
 eps := fun o ho => Qpf hd hd1 o ho
 const := fun c hc => Qli hc
 diff := fun z hz x y => Qr6 hz x y
lemma Qc4 {c : Z5} (hc : c ∈ Coef.Lam) :
   (c • (1 : EF)) ∈ (cdata hd hd1).O :=
 Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))
instance : Countable Xs := inferInstance
include hd hd1 in
lemma Qpm :
   ∃ (T : ℕ × Quotient sX -> Z5) (π : Idx Xs -> Z5),
     AlgebraicIndependent ℚ (xfam T π) ∧
     ∀ φ : Zc (cdata hd hd1) T π →+ Zc (cdata hd hd1) T π,
       ∃ o ∈ Os d, ∀ y : Zc (cdata hd hd1) T π, ((φ y : Zc (cdata hd hd1) T π) : Fx) = o y := by
 obtain ⟨T, π, h⟩ := Qjl (s := sX)
 exact ⟨T, π, h, fun φ => Qgp (cdata hd hd1) (hT_of h) (hπ_of h) φ⟩
end S2R
open Finset ComplexConjugate
namespace LemmaK
variable {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
lemma Qq2 (c : α -> ℂ) :
   ∑ ψ : AddChar α ℂ, (∑ x, c x * ψ x) * conj (∑ y, c y * ψ y)
     = (Fintype.card α : ℂ) * ∑ x, c x * conj (c x) := by
 have h1 : ∀ ψ : AddChar α ℂ, (∑ x, c x * ψ x) * conj (∑ y, c y * ψ y)
     = ∑ x, ∑ y, c x * conj (c y) * ψ (x - y) := by
   intro ψ
   rw [map_sum, Finset.sum_mul_sum]
   refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
   rw [map_mul, <- AddChar.map_neg_eq_conj, sub_eq_add_neg, AddChar.map_add_eq_mul]
   ring
 calc ∑ ψ : AddChar α ℂ, (∑ x, c x * ψ x) * conj (∑ y, c y * ψ y)
     = ∑ ψ : AddChar α ℂ, ∑ x, ∑ y, c x * conj (c y) * ψ (x - y) := by
       exact Finset.sum_congr rfl (fun ψ _ => h1 ψ)
   _ = ∑ x, ∑ y, ∑ ψ : AddChar α ℂ, c x * conj (c y) * ψ (x - y) := by
       rw [Finset.sum_comm]
       exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
   _ = ∑ x, ∑ y, c x * conj (c y) * (if x - y = 0 then (Fintype.card α : ℂ) else 0) := by
       refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
       rw [<- Finset.mul_sum, AddChar.sum_apply_eq_ite]
   _ = ∑ x, c x * conj (c x) * (Fintype.card α : ℂ) := by
       refine Finset.sum_congr rfl (fun x _ => ?_)
       simp [sub_eq_zero]
   _ = (Fintype.card α : ℂ) * ∑ x, c x * conj (c x) := by
       rw [Finset.mul_sum]
       exact Finset.sum_congr rfl (fun x _ => by ring)
lemma Qgu (c : α -> ℂ) (h : ∀ ψ : AddChar α ℂ, ‖∑ x, c x * ψ x‖ = 1) :
   ∑ x, ‖c x‖ ^ 2 = 1 := by
 have hp := Qq2 c
 have hl : ∀ ψ : AddChar α ℂ, (∑ x, c x * ψ x) * conj (∑ y, c y * ψ y) = 1 := by
   intro ψ
   rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h ψ]
   norm_num
 have hr : ∀ x, c x * conj (c x) = ((‖c x‖ ^ 2 : ℝ) : ℂ) := by
   intro x
   rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
 simp only [hl, hr, Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul, mul_one] at hp
 have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
 have h2 : ∑ x, ((‖c x‖ ^ 2 : ℝ) : ℂ) = 1 :=
   mul_left_cancel₀ hcard (hp.symm.trans (mul_one _).symm)
 exact_mod_cast h2
section Kronecker
variable {K : Type*} [Field K] [NumberField K]
lemma Qe4 (a : α -> K) (hint : ∀ x, IsIntegral ℤ (a x))
   (hval : ∀ (φ : K →+* ℂ) (ψ : AddChar α ℂ), ‖∑ x, φ (a x) * ψ x‖ = 1) :
   ∃ x₀, (∀ x, x ≠ x₀ -> a x = 0) ∧ ∃ n : ℕ, 0 < n ∧ a x₀ ^ n = 1 := by
 classical
 have hsum : ∀ φ : K →+* ℂ, ∑ x, ‖φ (a x)‖ ^ 2 = 1 :=
   fun φ => Qgu _ (hval φ)
 have hle : ∀ (φ : K →+* ℂ) x, ‖φ (a x)‖ ≤ 1 := by
   intro φ x
   have h1 : ‖φ (a x)‖ ^ 2 ≤ ∑ y, ‖φ (a y)‖ ^ 2 :=
     Finset.single_le_sum (f := fun y => ‖φ (a y)‖ ^ 2) (fun y _ => by positivity)
       (Finset.mem_univ x)
   rw [hsum φ] at h1
   nlinarith [norm_nonneg (φ (a x))]
 have hroot : ∀ x, a x ≠ 0 -> ∃ n : ℕ, 0 < n ∧ a x ^ n = 1 := by
   intro x hx
   obtain ⟨n, hn, h⟩ :=
     NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx (hint x) (fun φ => hle φ x)
   exact ⟨n, hn, h⟩
 have hnorm1 : ∀ (φ : K →+* ℂ) x, a x ≠ 0 -> ‖φ (a x)‖ = 1 := by
   intro φ x hx
   obtain ⟨n, hn, h⟩ := hroot x hx
   exact Complex.norm_eq_one_of_pow_eq_one (by rw [<- map_pow, h, map_one]) hn.ne'
 let φ0 : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := K)).toRingHom
 have hcount : ∑ x, ‖φ0 (a x)‖ ^ 2
     = ((Finset.univ.filter (fun x => a x ≠ 0)).card : ℝ) := by
   rw [Finset.card_filter]
   push_cast
   refine Finset.sum_congr rfl (fun x _ => ?_)
   by_cases hx : a x = 0
   . simp [hx]
   . simp [hx, hnorm1 φ0 x hx]
 have hc1 : (Finset.univ.filter (fun x => a x ≠ 0)).card = 1 := by
   have h := (hsum φ0).symm.trans hcount
   exact_mod_cast h.symm
 obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hc1
 have hmem : x₀ ∈ Finset.univ.filter (fun x => a x ≠ 0) := by
   rw [hx₀]; exact Finset.mem_singleton_self _
 have ha0 : a x₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
 refine ⟨x₀, fun x hx => ?_, hroot x₀ ha0⟩
 by_contra hne
 have hx' : x ∈ Finset.univ.filter (fun x => a x ≠ 0) :=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
 rw [hx₀, Finset.mem_singleton] at hx'
 exact hx hx'
end Kronecker
section GroupRing
variable {K : Type*} [Field K] [NumberField K]
end GroupRing
section Cyclotomic
open NumberField Ideal
end Cyclotomic
section Composite
open NumberField Ideal
variable {K : Type*} [Field K] [NumberField K]
end Composite
end LemmaK
namespace BL
open NumberField Ideal IsCyclotomicExtension.Rat Polynomial
instance f5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
abbrev Ω5 := AlgebraicClosure Q5
variable {k : ℕ} {K : Type*} [Field K] [NumberField K] [hK : IsCyclotomicExtension {5 ^ (k + 1)} ℚ K]
 {ζ : K} (hζ : IsPrimitiveRoot ζ (5 ^ (k + 1)))
lemma Qod : Associated ((hζ.toInteger - 1) ^ Module.finrank ℚ K) (5 : 𝓞 K) := by
 have h := map_eq_span_zeta_sub_one_pow 5 k hζ
 rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at h
 have := (Ideal.span_singleton_eq_span_singleton).mp h
 simpa using this.symm
lemma exists_int_mod (w : 𝓞 K) : ∃ c : ℤ, hζ.toInteger - 1 ∣ w - c := by
 obtain ⟨f, -, hf⟩ := hζ.integralPowerBasis.exists_eq_aeval w
 rw [hζ.integralPowerBasis_gen] at hf
 refine ⟨f.eval 1, ?_⟩
 have h := Polynomial.sub_dvd_eval_sub hζ.toInteger 1 (f.map (algebraMap ℤ (𝓞 K)))
 rw [Polynomial.eval_map, Polynomial.eval_map, <- Polynomial.aeval_def, <- hf] at h
 convert h using 2
 rw [Polynomial.eval₂_at_one]; simp
variable (φ : K →+* Ω5)
lemma Qf0 (z : 𝓞 K) : IsIntegral Z5 (φ (z : K)) :=
 ((RingOfIntegers.isIntegral_coe z).map φ.toIntAlgHom).tower_top
lemma Qd9 {q : Q5} (h : IsIntegral Z5 (algebraMap Q5 Ω5 q)) : ‖q‖ ≤ 1 := by
 have h' : IsIntegral Z5 q :=
   (isIntegral_algHom_iff (IsScalarTower.toAlgHom Z5 Q5 Ω5) (algebraMap Q5 Ω5).injective).mp h
 obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h'
 rw [<- hy]; exact y.2
include hζ in
lemma Qgi (x : K) (m : ℕ) (hden : IsIntegral ℤ ((5 : K) ^ m * x))
   (hloc : IsIntegral Z5 (φ x)) : IsIntegral ℤ x := by
 set ι := algebraMap (𝓞 K) K
 set π : 𝓞 K := hζ.toInteger - 1 with hπdef
 set N := Module.finrank ℚ K
 obtain ⟨η, hη⟩ := Qod hζ
 have hη' : ι π ^ N * ι η = 5 := by
   rw [<- map_pow, <- map_mul, hπdef, hη, map_ofNat]
 have hπ0 : ι π ≠ 0 := by
   intro h; apply (hζ.zeta_sub_one_prime).ne_zero
   exact (FaithfulSMul.algebraMap_injective (𝓞 K) K) (by rw [map_zero]; exact h)
 have hηK : ι η ≠ 0 := by
   intro h; exact η.ne_zero ((FaithfulSMul.algebraMap_injective (𝓞 K) K) (by rw [map_zero]; exact h))
 have hηinv : ι ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ι η = 1 := by
   rw [<- map_mul, Units.inv_mul, map_one]
 set y : 𝓞 K := ⟨(5 : K) ^ m * x, hden⟩
 have hyK : ι y = (5 : K) ^ m * x := rfl
 have h5m : (5 : K) ^ m = ι π ^ (N * m) * ι η ^ m := by
   rw [<- hη', mul_pow, pow_mul]
 have key : ∀ a, a ≤ N * m -> π ^ a ∣ y := by
   intro a
   induction a with
   | zero => intro _; simp
   | succ a ih =>
     intro ha
     obtain ⟨w, hw⟩ := ih (by omega)
     by_cases hπw : π ∣ w
     . obtain ⟨w', rfl⟩ := hπw; exact ⟨w', by rw [hw, pow_succ, mul_assoc]⟩
     . exfalso
       obtain ⟨c, t, ht⟩ := exists_int_mod hζ w
       have hc5 : ¬ (5 : ℤ) ∣ c := by
         intro h5c; apply hπw
         have : π ∣ (c : 𝓞 K) := (zeta_sub_one_dvd_intCast_iff 5 k hζ).mpr (by exact_mod_cast h5c)
         have hw' : w = (w - c) + c := by ring
         rw [hw']; exact dvd_add ⟨t, ht⟩ this
       set r := N * m - a
       have hwK : (5 : K) ^ m * x = ι π ^ a * ι w := by
         rw [<- hyK, hw, map_mul, map_pow]
       have hxw : ι w = x * ι π ^ r * ι η ^ m := by
         apply mul_left_cancel₀ (pow_ne_zero a hπ0)
         rw [<- hwK, h5m, show N * m = a + r by omega, pow_add]; ring
       have htK : ι w - (c : K) = ι π * ι t := by
         have := congrArg ι ht; rw [map_sub, map_mul, map_intCast] at this; exact this
       set Z : K := x * ι π ^ (r - 1) * ι η ^ m - ι t
       have hcZ : (c : K) = ι π * Z := by
         have hr' : ι π ^ r = ι π * ι π ^ (r - 1) := by
           rw [<- pow_succ']; congr 1; omega
         simp only [Z]; rw [mul_sub, <- htK, hxw, hr']; ring
       have hmain : ((c : K) ^ N) / 5 = ι ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * Z ^ N := by
         rw [hcZ, mul_pow, <- hη', div_eq_iff (mul_ne_zero (pow_ne_zero N hπ0) hηK)]
         linear_combination (-(ι π ^ N * Z ^ N)) * hηinv
       have hZint : IsIntegral Z5 (φ Z) := by
         simp only [Z, map_sub, map_mul, map_pow]
         exact (((hloc.mul ((Qf0 φ π).pow _)).mul ((Qf0 φ η).pow _))).sub (Qf0 φ t)
       have hint : IsIntegral Z5 (φ (((c : K) ^ N) / 5)) := by
         rw [hmain, map_mul, map_pow]; exact (Qf0 φ _).mul (hZint.pow _)
       have hq : φ (((c : K) ^ N) / 5) = algebraMap Q5 Ω5 (((c : Q5) ^ N) / 5) := by
         have e1 : ((c : K) ^ N) / 5 = (((c : ℚ) ^ N / 5 : ℚ) : K) := by push_cast; ring
         have e2 : ((c : Q5) ^ N) / 5 = (((c : ℚ) ^ N / 5 : ℚ) : Q5) := by push_cast; ring
         rw [e1, e2, map_ratCast, map_ratCast]
       rw [hq] at hint
       have hle := Qd9 hint
       have hc1 : ‖(c : Q5)‖ = 1 :=
         le_antisymm (Padic.norm_int_le_one c) (not_lt.mp (fun h => hc5 (by
           exact_mod_cast (Padic.norm_intCast_lt_one_iff).mp h)))
       rw [norm_div, norm_pow, hc1, one_pow] at hle
       have h5 : ‖(5 : Q5)‖ = (5 : ℝ)⁻¹ := by
         have := Padic.norm_p (p := 5); simpa using this
       rw [h5] at hle; norm_num at hle
 obtain ⟨w, hw⟩ := key (N * m) le_rfl
 have hwK : (5 : K) ^ m * x = ι π ^ (N * m) * ι w := by
   rw [<- hyK, hw, map_mul, map_pow]
 have hx : x = ι w * ι ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ m := by
   apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (N * m) hπ0) (pow_ne_zero m hηK))
   have e : ι π ^ (N * m) * ι η ^ m * x = ι π ^ (N * m) * ι w := by rw [<- h5m, hwK]
   rw [e]
   have : ι η ^ m * ι ((η⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ^ m = 1 := by
     rw [<- mul_pow, mul_comm, hηinv, one_pow]
   linear_combination (-(ι π ^ (N * m) * ι w)) * this
 rw [hx]
 exact (RingOfIntegers.isIntegral_coe w).mul ((RingOfIntegers.isIntegral_coe _).pow _)
end BL
namespace K1
variable {F : Type*} [Field F] {m : ℕ} [NeZero m] (ξ : F)
def ez (c : ZMod m) : F := ξ ^ c.val
variable {ξ}
lemma Qea (hξ : ξ ^ m = 1) (a b : ZMod m) : ez ξ (a + b) = ez ξ a * ez ξ b := by
 simp only [ez, ZMod.val_add, <- pow_add]
 exact (pow_eq_pow_mod _ hξ).symm
lemma Qjr : ez ξ (0 : ZMod m) = 1 := by simp [ez]
lemma Qtm (hξ : ξ ^ m = 1) (c z : ZMod m) : ez ξ (c * z) = (ez ξ z) ^ c.val := by
 simp only [ez, ZMod.val_mul, <- pow_mul]
 rw [<- pow_eq_pow_mod _ hξ, mul_comm]
lemma Qtn (hξ : ξ ^ m = 1) {ι : Type*} (s : Finset ι) (f : ι -> ZMod m) :
   ez ξ (∑ i ∈ s, f i) = ∏ i ∈ s, ez ξ (f i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [Qjr]
 | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Qea hξ, ih]
lemma Qnr (f : ℕ -> F) : ∑ c : ZMod m, f c.val = ∑ i ∈ Finset.range m, f i := by
 obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
 rw [Finset.sum_range]
 rfl
lemma Qlm (hξ : IsPrimitiveRoot ξ m) (z : ZMod m) :
   ∑ c : ZMod m, ez ξ (c * z) = if z = 0 then (m : F) else 0 := by
 have h1 : ξ ^ m = 1 := hξ.pow_eq_one
 simp_rw [Qtm h1]
 rw [Qnr (fun i => (ez ξ z) ^ i)]
 split_ifs with hz
 . subst hz; simp [Qjr]
 . have hw : ez ξ z ≠ 1 := by
     simp only [ez]
     exact hξ.pow_ne_one_of_pos_of_lt (fun h => hz ((ZMod.val_eq_zero z).mp h)) (ZMod.val_lt z)
   rw [geom_sum_eq hw]
   have : (ez ξ z) ^ m = 1 := by simp only [ez]; rw [<- pow_mul, mul_comm, pow_mul, h1, one_pow]
   rw [this, sub_self, zero_div]
def dot {d : ℕ} (b x : Fin d -> ZMod m) : ZMod m := ∑ i, b i * x i
lemma Qf1 (hξ : IsPrimitiveRoot ξ m) {d : ℕ} (z : Fin d -> ZMod m) :
   ∑ b : Fin d -> ZMod m, ez ξ (dot b z) = if z = 0 then (m : F) ^ d else 0 := by
 classical
 have h1 : ξ ^ m = 1 := hξ.pow_eq_one
 simp only [dot, Qtn h1]
 rw [<- Fintype.piFinset_univ, <- Finset.prod_univ_sum (fun _ => Finset.univ) (fun i c => ez ξ (c * z i))]
 simp_rw [Qlm hξ]
 split_ifs with hz
 . subst hz; simp
 . obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
     by_contra h; push_neg at h; exact hz (funext h)
   exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
lemma Qjs {d : ℕ} (b x y : Fin d -> ZMod m) : dot b x - dot b y = dot b (x - y) := by
 simp [dot, mul_sub, Finset.sum_sub_distrib]
end K1
namespace K1
open NumberField BL
lemma Qir {k d m : ℕ} [NeZero m] (hmn : m ∣ 5 ^ (k + 1)) (r : ℕ) (hm5 : m = 5 ^ r)
   (ξ : Ω5) (hξ : IsPrimitiveRoot ξ m) (a : (Fin d -> ZMod m) -> Ω5) (hint : ∀ x, IsIntegral Z5 (a x))
   (hF : ∀ b, (∑ x, a x * ez ξ (dot b x)) ^ (5 ^ (k + 1)) = 1) : ∃ x₀, ∀ x, x ≠ x₀ -> a x = 0 := by
 classical
 set n := 5 ^ (k + 1) with hn
 set K := CyclotomicField n ℚ
 haveI : IsCyclotomicExtension {5 ^ (k + 1)} ℚ K := CyclotomicField.isCyclotomicExtension _ _
 set φ0 : K →+* Ω5 := (IsAlgClosed.lift (R := ℚ) (M := Ω5) (S := K)).toRingHom
 have hφ0 : Function.Injective φ0 := φ0.injective
 set ζK := IsCyclotomicExtension.zeta n ℚ K
 have hζK : IsPrimitiveRoot ζK n := IsCyclotomicExtension.zeta_spec n ℚ K
 have hζΩ : IsPrimitiveRoot (φ0 ζK) n := hζK.map_of_injective hφ0
 have hroot : ∀ w : Ω5, w ^ n = 1 -> ∃ v : K, φ0 v = w ∧ v ^ n = 1 := by
   intro w hw
   obtain ⟨i, -, hi⟩ := hζΩ.eq_pow_of_pow_eq_one hw
   exact ⟨ζK ^ i, by rw [map_pow, hi], by rw [<- pow_mul, mul_comm, pow_mul, hζK.pow_eq_one, one_pow]⟩
 have hξn : ξ ^ n = 1 := by
   obtain ⟨q, hq⟩ := hmn; rw [hq, pow_mul, hξ.pow_eq_one, one_pow]
 have hezn : ∀ c : ZMod m, (ez ξ c) ^ n = 1 := fun c => by
   simp only [ez]; rw [<- pow_mul, mul_comm, pow_mul, hξn, one_pow]
 set F : (Fin d -> ZMod m) -> Ω5 := fun b => ∑ x, a x * ez ξ (dot b x)
 have hinv : ∀ x, ((m : Ω5) ^ d) * a x = ∑ b, ez ξ (-(dot b x)) * F b := by
   intro x
   have h1 : ξ ^ m = 1 := hξ.pow_eq_one
   simp only [F, Finset.mul_sum]
   rw [Finset.sum_comm]
   have e : ∀ y, ∑ b : Fin d -> ZMod m, ez ξ (-(dot b x)) * (a y * ez ξ (dot b y))
       = a y * ∑ b, ez ξ (dot b (y - x)) := by
     intro y; rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun b _ => ?_
     rw [<- Qjs, sub_eq_add_neg, Qea h1]; ring
   simp_rw [e, Qf1 hξ, sub_eq_zero]
   simp [mul_comm]
 have hmem : ∀ x, a x ∈ φ0.fieldRange := by
   intro x
   have hm0 : ((m : Ω5) ^ d) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne m)
   have e : a x = ((m : Ω5) ^ d)⁻¹ * ∑ b, ez ξ (-(dot b x)) * F b := by
     rw [<- hinv, <- mul_assoc, inv_mul_cancel₀ hm0, one_mul]
   rw [e]
   refine φ0.fieldRange.mul_mem (φ0.fieldRange.inv_mem (φ0.fieldRange.pow_mem ?_ _))
     (φ0.fieldRange.sum_mem fun b _ => φ0.fieldRange.mul_mem ?_ ?_)
   . exact ⟨(m : K), map_natCast φ0 m⟩
   . obtain ⟨v, hv, -⟩ := hroot _ (hezn _); exact ⟨v, hv⟩
   . obtain ⟨v, hv, -⟩ := hroot _ (hF b); exact ⟨v, hv⟩
 choose aK haK using hmem
 have hintZ : ∀ x, IsIntegral ℤ (aK x) := by
   intro x
   have hv : ∀ b, ∃ v : K, φ0 v = ez ξ (-(dot b x)) ∧ v ^ n = 1 := fun b => hroot _ (hezn _)
   have hw : ∀ b, ∃ w : K, φ0 w = F b ∧ w ^ n = 1 := fun b => hroot _ (hF b)
   choose v hv1 hv2 using hv
   choose w hw1 hw2 using hw
   have heq : (5 : K) ^ (r * d) * aK x = ∑ b, v b * w b := by
     apply hφ0
     rw [map_mul, map_pow, map_ofNat, haK, pow_mul, map_sum]
     simp_rw [map_mul, hv1, hw1]
     rw [<- hinv, hm5]; push_cast; ring
   have hden : IsIntegral ℤ ((5 : K) ^ (r * d) * aK x) := by
     rw [heq]
     refine IsIntegral.sum _ fun b _ => IsIntegral.mul ?_ ?_
     . exact IsIntegral.of_pow (show 0 < n by positivity) (by rw [hv2]; exact isIntegral_one)
     . exact IsIntegral.of_pow (show 0 < n by positivity) (by rw [hw2]; exact isIntegral_one)
   exact BL.Qgi hζK φ0 (aK x) (r * d) hden (by rw [haK]; exact hint x)
 obtain ⟨ξK, hξK1, -⟩ := hroot ξ hξn
 have hξKp : IsPrimitiveRoot ξK m := by
   rw [<- hξK1] at hξ; exact (IsPrimitiveRoot.map_iff_of_injective hφ0).mp hξ
 have hezK : ∀ c : ZMod m, φ0 (ez ξK c) = ez ξ c := fun c => by simp only [ez, map_pow, hξK1]
 obtain ⟨x₀, hx₀, -⟩ := LemmaK.Qe4 (α := Fin d -> ZMod m) aK hintZ (by
   intro φ ψ
   have hξC : IsPrimitiveRoot (φ ξK) m := hξKp.map_of_injective φ.injective
   have h1C : (φ ξK) ^ m = 1 := hξC.pow_eq_one
   have dot_add : ∀ (b x y : Fin d -> ZMod m), dot b (x + y) = dot b x + dot b y := by
     intro b x y; simp [dot, mul_add, Finset.sum_add_distrib]
   let std : (Fin d -> ZMod m) -> AddChar (Fin d -> ZMod m) ℂ := fun b =>
     { toFun := fun x => ez (φ ξK) (dot b x)
       map_zero_eq_one' := by simp [dot, Qjr]
       map_add_eq_mul' := fun x y => by rw [dot_add, Qea h1C] }
   have hdot1 : ∀ (b : Fin d -> ZMod m) i, dot b (Pi.single i 1) = b i := by
     intro b i; simp [dot, Pi.single_apply]
   have hinj : Function.Injective std := by
     intro b b' h
     funext i
     have := DFunLike.congr_fun h (Pi.single i 1)
     change ez (φ ξK) (dot b (Pi.single i 1)) = ez (φ ξK) (dot b' (Pi.single i 1)) at this
     rw [hdot1, hdot1] at this
     exact ZMod.val_injective m (hξC.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) this)
   have hbij := (Fintype.bijective_iff_injective_and_card std).mpr ⟨hinj, (AddChar.card_eq).symm⟩
   obtain ⟨b, rfl⟩ := hbij.2 ψ
   have hG : (∑ x, aK x * ez ξK (dot b x)) ^ n = 1 := by
     apply hφ0
     rw [map_pow, map_sum, map_one]
     simp_rw [map_mul, haK, hezK]
     exact hF b
   have hs : ∑ x, φ (aK x) * (std b) x = φ (∑ x, aK x * ez ξK (dot b x)) := by
     rw [map_sum]; simp_rw [map_mul]
     refine Finset.sum_congr rfl fun x _ => ?_
     congr 1; simp only [std, AddChar.coe_mk, ez, map_pow]
   rw [hs]
   exact Complex.norm_eq_one_of_pow_eq_one (by rw [<- map_pow, hG, map_one]) (by positivity))
 exact ⟨x₀, fun x hx => by rw [<- haK, hx₀ x hx, map_zero]⟩
end K1
namespace Chars
open BL TemplateF Template
lemma Qeb : ∃ z : Ω5, IsPrimitiveRoot z 5 := by
 have h : (Polynomial.cyclotomic 5 Ω5).degree ≠ 0 := by
   rw [Polynomial.degree_cyclotomic]; norm_num
 obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ h
 exact ⟨z, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩
def zz : ℕ -> Ω5
 | 0 => 1
 | 1 => Classical.choose Qeb
 | j + 2 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (zz (j + 1)) (by norm_num : 0 < 5))
lemma Qhi (j : ℕ) : zz (j + 1) ^ 5 = zz j := by
 rcases j with _ | j
 . simp only [zz]
   exact (Classical.choose_spec Qeb).pow_eq_one
 . simp only [zz]
   exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (zz (j + 1)) (by norm_num : 0 < 5))
lemma Qbr (j : ℕ) : IsPrimitiveRoot (zz j) (5 ^ j) := by
 induction j with
 | zero => simp [zz]
 | succ j ih =>
   rcases j with _ | j
   . simpa [zz] using Classical.choose_spec Qeb
   . have hp := Qhi (j + 1)
     haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
     rw [IsPrimitiveRoot.iff_orderOf]
     apply orderOf_eq_prime_pow
     . rw [pow_succ', pow_mul, hp]
       exact ih.pow_ne_one_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by norm_num) (by omega))
     . rw [pow_succ', pow_mul, hp]; exact ih.pow_eq_one
lemma Qoe (j : ℕ) : zz j ≠ 0 := (Qbr j).ne_zero (by positivity)
lemma Qis (L t : ℕ) : zz (L + t) ^ (5 ^ t) = zz L := by
 induction t with
 | zero => simp
 | succ t ih => rw [pow_succ', pow_mul, <- add_assoc, Qhi, ih]
def eps (x : ℚ) : Ω5 := by
 classical exact if h : x ∈ Psi then zz (lev x) ^ (Classical.choose (Qdz h)) else 1
lemma Qec {x : ℚ} {L : ℕ} {z : ℤ} (hz : (5 : ℚ) ^ L * x = z) : eps x = zz L ^ z := by
 classical
 have hx : x ∈ Psi := ⟨L, z, hz⟩
 have hspec := Classical.choose_spec (Qdz hx)
 set z0 := Classical.choose (Qdz hx)
 set L0 := lev x
 have hle : L0 ≤ L := by
   have h : ∃ n, Lev n x := hx
   simp only [L0, lev, dif_pos h]
   exact Nat.find_min' h ⟨z, hz⟩
 obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
 have hzz : z = 5 ^ t * z0 := by
   have : ((z : ℚ)) = ((5 ^ t * z0 : ℤ) : ℚ) := by
     rw [<- hz]; push_cast; rw [pow_add, mul_comm ((5 : ℚ) ^ L0), mul_assoc, hspec]
   exact_mod_cast this
 simp only [eps, dif_pos hx]
 rw [hzz, zpow_mul, <- Qis L0 t]
 congr 1
 exact (zpow_natCast _ _).symm.trans (by norm_cast)
lemma Qns {x y : ℚ} (hx : x ∈ Psi) (hy : y ∈ Psi) : eps (x + y) = eps x * eps y := by
 obtain ⟨L, hL⟩ := hx
 obtain ⟨L', hL'⟩ := hy
 obtain ⟨z, hz⟩ := Qi hL (le_max_left L L')
 obtain ⟨w, hw⟩ := Qi hL' (le_max_right L L')
 rw [Qec hz, Qec hw, Qec (z := z + w) (by rw [mul_add, hz, hw]; push_cast; ring),
   zpow_add₀ (Qoe _)]
lemma Qjt (n : ℤ) : eps n = 1 := by
 rw [Qec (L := 0) (z := n) (by simp)]; simp [zz]
lemma Qh3 : eps 0 = 1 := by simpa using Qjt 0
lemma Qc8 {x : ℚ} (hx : x ∈ Psi) (a : ℤ) : (a : ℚ) * x ∈ Psi := by
 obtain ⟨L, z, hz⟩ := hx
 exact ⟨L, a * z, by rw [mul_left_comm, hz]; push_cast; ring⟩
def chi (a : ℤ × ℤ) (p : Pt2) : Ω5 :=
 eps ((a.1 : ℚ) * (p.1 : ℚ)) * eps ((a.2 : ℚ) * (p.2 : ℚ))
lemma Qg5 (a : ℤ × ℤ) (p q : Pt2) : chi a (p + q) = chi a p * chi a q := by
 simp only [chi, Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, mul_add]
 rw [Qns (Qc8 p.1.2 _) (Qc8 q.1.2 _), Qns (Qc8 p.2.2 _) (Qc8 q.2.2 _)]
 ring
lemma Qln (a : ℤ × ℤ) : chi a 0 = 1 := by simp [chi, Qh3]
lemma Qlo (a : ℤ × ℤ) (i : Fin 2) (p : Pt2) : chi a (p + Qb i) = chi a p := by
 rw [Qg5]
 have : chi a (Qb i) = 1 := by
   fin_cases i
   . simp only [chi, Qb]; simp
     rw [show (a.1 : ℚ) = ((a.1 : ℤ) : ℚ) from rfl, Qjt, Qh3]; simp
   . simp only [chi, Qb]; simp
     rw [Qh3, Qjt]; simp
 rw [this, mul_one]
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R
def dl (y : Xs) : Fx := by classical exact fun x => if x = y then 1 else 0
lemma Qgv {o : EF} {x : Xs} {c : Xs →₀ Z5}
   (hc : ∀ f, o f x = c.sum (fun y a => a * f y)) (y : Xs) : c y = o (dl y) x := by
 classical
 rw [hc]
 simp only [dl, mul_ite, mul_one, mul_zero]
 rw [Finsupp.sum, Finset.sum_ite_eq']
 split_ifs with h
 . rfl
 . exact (Finsupp.notMem_support_iff.mp h)
lemma Qof {o : EF} {x : Xs} {c c' : Xs →₀ Z5}
   (hc : ∀ f, o f x = c.sum (fun y a => a * f y)) (hc' : ∀ f, o f x = c'.sum (fun y a => a * f y)) :
   c = c' := by
 ext y; rw [Qgv hc, Qgv hc']
def ext (o : EF) (ho : Qa o) (F : Xs -> Ω5) : Xs -> Ω5 :=
 fun x => (Classical.choose (ho x)).sum (fun y c => (c : Q5) • F y)
lemma Qbd {o : EF} (ho : Qa o) {x : Xs} {c : Xs →₀ Z5}
   (hc : ∀ f, o f x = c.sum (fun y a => a * f y)) (F : Xs -> Ω5) :
   ext o ho F x = c.sum (fun y a => (a : Q5) • F y) := by
 have := Qof (Classical.choose_spec (ho x)).2 hc
 simp only [ext, this]
lemma Qdu {o o' : EF} (ho : Qa o) (ho' : Qa o') (F : Xs -> Ω5) :
   ext (o * o') (Qbi ho ho') F = ext o ho (ext o' ho' F) := by
 classical
 funext x
 obtain ⟨c, -, hc⟩ := ho x
 let c' : Xs -> Xs →₀ Z5 := fun z => Classical.choose (ho' z)
 have hc' : ∀ z f, o' f z = (c' z).sum (fun y a => a * f y) := fun z => (Classical.choose_spec (ho' z)).2
 have hrep : ∀ f, (o * o') f x = (c.sum (fun z a => a • c' z)).sum (fun y a => a * f y) := by
   intro f
   rw [Module.End.mul_apply, hc]
   have e : c.sum (fun z a => a * o' f z) = c.sum (fun z a => a * (c' z).sum (fun y b => b * f y)) :=
     Finsupp.sum_congr (fun z _ => by rw [hc' z f])
   rw [e]
   rw [Finsupp.sum_sum_index (by simp) (by intros; ring)]
   refine Finsupp.sum_congr (fun z _ => ?_)
   rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
   refine Finsupp.sum_congr (fun y _ => ?_)
   ring
 rw [Qbd _ hrep, Qbd ho hc]
 rw [Finsupp.sum_sum_index (by simp) (by intros; rw [PadicInt.coe_add, add_smul])]
 refine Finsupp.sum_congr (fun z _ => ?_)
 simp only [ext]
 rw [Finsupp.sum_smul_index (by simp), Finsupp.smul_sum]
 refine Finsupp.sum_congr (fun y _ => ?_)
 rw [PadicInt.coe_mul, mul_smul]
lemma Qdv {o o' : EF} (ho : Qa o) (ho' : Qa o') (F : Xs -> Ω5) :
   ext (o + o') (Q4 ho ho') F = ext o ho F + ext o' ho' F := by
 classical
 funext x
 obtain ⟨c, -, hc⟩ := ho x
 obtain ⟨c', -, hc'⟩ := ho' x
 have hrep : ∀ f, (o + o') f x = (c + c').sum (fun y a => a * f y) := by
   intro f
   rw [LinearMap.add_apply, Pi.add_apply, hc, hc', Finsupp.sum_add_index' (by simp) (by intros; ring)]
 rw [Pi.add_apply, Qbd _ hrep, Qbd ho hc, Qbd ho' hc',
   Finsupp.sum_add_index' (by simp) (by intros; rw [PadicInt.coe_add, add_smul])]
lemma Qdw {o : EF} (ho : Qa o) (F : Xs -> Ω5) :
   ext (-o) (Qu ho) F = -ext o ho F := by
 classical
 funext x
 obtain ⟨c, -, hc⟩ := ho x
 have hrep : ∀ f, (-o) f x = (-c).sum (fun y a => a * f y) := by
   intro f
   rw [LinearMap.neg_apply, Pi.neg_apply, hc, Finsupp.sum_neg_index (by simp)]
   simp [Finsupp.sum, Finset.sum_neg_distrib]
 rw [Pi.neg_apply, Qbd _ hrep, Qbd ho hc, Finsupp.sum_neg_index (by simp)]
 simp [Finsupp.sum, Finset.sum_neg_distrib, neg_smul]
lemma Qb5 (F : Xs -> Ω5) : ext 1 Qj F = F := by
 funext x
 have hrep : ∀ f, (1 : EF) f x = (Finsupp.single x 1).sum (fun y a => a * f y) := by
   intro f; rw [Finsupp.sum_single_index (by simp)]; simp
 rw [Qbd _ hrep, Finsupp.sum_single_index (by simp)]; simp
lemma Qf2 (F : Xs -> Ω5) : ext 0 Qbm F = 0 := by
 funext x
 have hrep : ∀ f, (0 : EF) f x = (0 : Xs →₀ Z5).sum (fun y a => a * f y) := by
   intro f; simp
 rw [Qbd _ hrep]; simp
lemma Qju (a : Pt2) (F : Xs -> Ω5) : ext (sig a) (Qb8 a) F = fun x => F (x.1 - a, x.2) := by
 funext x
 have hrep : ∀ f, sig a f x = (Finsupp.single (x.1 - a, x.2) 1).sum (fun y c => c * f y) := by
   intro f; rw [Finsupp.sum_single_index (by simp)]; simp [sig]
 rw [Qbd _ hrep, Finsupp.sum_single_index (by simp)]; simp
lemma Qed {c : Z5} (hc : c ∈ Coef.Lam) (F : Xs -> Ω5) :
   ext (scal c) (Q1 hc) F = (c : Q5) • F := by
 funext x
 have hrep : ∀ f, scal c f x = (Finsupp.single x c).sum (fun y a => a * f y) := by
   intro f; rw [Finsupp.sum_single_index (by simp)]; simp [scal]
 rw [Qbd _ hrep, Finsupp.sum_single_index (by simp)]; rfl
lemma Qkb (t : ℕ) {d : EF} (hd : Qa d) (F : Xs -> Ω5) :
   ext (Qd t d) (Qcd t hd) F = fun x =>
     if x.2 t = 0 then ext d hd F (x.1, x.2 - es t) else F (x.1, x.2 - es t) := by
 funext x
 by_cases h : x.2 t = 0
 . obtain ⟨c, -, hc⟩ := hd (x.1, x.2 - es t)
   have hrep : ∀ f, Qd t d f x = c.sum (fun y a => a * f y) := by
     intro f; simp only [Qd, LinearMap.coe_mk, AddHom.coe_mk, if_pos h, hc]
   rw [Qbd _ hrep, if_pos h, Qbd hd hc]
 . have hrep : ∀ f, Qd t d f x = (Finsupp.single (x.1, x.2 - es t) 1).sum (fun y a => a * f y) := by
     intro f; rw [Finsupp.sum_single_index (by simp)]; simp [Qd, h]
   rw [Qbd _ hrep, Finsupp.sum_single_index (by simp), if_neg h]; simp
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R
lemma Qee {o : EF} (ho : Qa o) (c : Ω5) (G : Xs -> Ω5) :
   ext o ho (c • G) = c • ext o ho G := by
 funext x
 simp only [ext, Pi.smul_apply, Finsupp.smul_sum]
 refine Finsupp.sum_congr (fun y _ => ?_)
 rw [smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def]; ring
lemma Qkc {o o' : EF} (h : o = o') (ho : Qa o) (ho' : Qa o') (G : Xs -> Ω5) :
   ext o ho G = ext o' ho' G := by subst h; rfl
def Qto (G : Xs -> Ω5) : Subring (EF) where
 carrier := {o | ∃ ho : Qa o, ∃ l : Ω5, ext o ho G = l • G}
 one_mem' := ⟨Qj, 1, by rw [Qb5, one_smul]⟩
 zero_mem' := ⟨Qbm, 0, by rw [Qf2, zero_smul]⟩
 add_mem' := by
   rintro a b ⟨ha, l, hl⟩ ⟨hb, l', hl'⟩
   exact ⟨Q4 ha hb, l + l', by rw [Qdv ha hb, hl, hl', add_smul]⟩
 neg_mem' := by
   rintro a ⟨ha, l, hl⟩
   exact ⟨Qu ha, -l, by rw [Qdw ha, hl, neg_smul]⟩
 mul_mem' := by
   rintro a b ⟨ha, l, hl⟩ ⟨hb, l', hl'⟩
   exact ⟨Qbi ha hb, l * l', by rw [Qdu ha hb, hl', Qee, hl, smul_smul, mul_comm]⟩
def Fe (a : ℤ × ℤ) (θ : ℕ -> Ω5) (N : ℕ) : Xs -> Ω5 :=
 fun x => chi a x.1 * ∏ t ∈ Finset.range N, (θ t)⁻¹ ^ (x.2 t).val
lemma Qmy (c : ZMod 5) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
 revert c; decide
lemma Qmz (c : ZMod 5) : (c - 1).val = if c = 0 then 4 else c.val - 1 := by
 rcases Qmy c with rfl | rfl | rfl | rfl | rfl <;> decide
lemma Qf3 (a : ℤ × ℤ) (θ : ℕ -> Ω5) {N t : ℕ} (ht : t < N) (hθ : θ t ≠ 0) (p : Pt2) (j : Jx) :
   Fe a θ N (p, j - es t) = (if j t = 0 then (θ t)⁻¹ ^ 4 else θ t) * Fe a θ N (p, j) := by
 simp only [Fe]
 have hmem : t ∈ Finset.range N := Finset.mem_range.mpr ht
 rw [<- Finset.mul_prod_erase _ _ hmem, <- Finset.mul_prod_erase _ _ hmem]
 have hrest : ∏ s ∈ (Finset.range N).erase t, (θ s)⁻¹ ^ ((j - es t) s).val
     = ∏ s ∈ (Finset.range N).erase t, (θ s)⁻¹ ^ (j s).val := by
   refine Finset.prod_congr rfl fun s hs => ?_
   rw [Qgr _ (Finset.ne_of_mem_erase hs)]
 rw [hrest, Qe2, Qmz]
 split_ifs with h0
 . rw [h0]; simp; ring
 . have hv : (j t).val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero _).mp h)
   obtain ⟨v, hv'⟩ : ∃ v, (j t).val = v + 1 := ⟨(j t).val - 1, by omega⟩
   rw [hv', Nat.add_sub_cancel, pow_succ]
   field_simp
lemma Qjv (a : ℤ × ℤ) {l : Pt2} (hl : l ∈ Gen.Lat) (p : Pt2) : chi a (p + l) = chi a p := by
 induction hl using AddSubgroup.closure_induction generalizing p with
 | mem l hl =>
   rcases hl with rfl | rfl
   . exact Qlo a 0 p
   . exact Qlo a 1 p
 | zero => simp
 | add l l' _ _ ih ih' => rw [<- add_assoc, ih', ih]
 | neg l _ ih => have := ih (p + -l); rw [neg_add_cancel_right] at this; exact this.symm
def Qit (q : Quotient sX) : Fx := by
 classical exact fun x => if Quotient.mk sX x = q then 1 else 0
lemma Qog (q : Quotient sX) : Inv sX (Qit q) := by
 intro x y h
 have := Quotient.sound h
 simp only [Qit]; rw [this]
lemma Qgc {o : EF} (ho : Qa o) (hk : ∀ f, Inv sX f -> o f = 0)
   {G : Xs -> Ω5} (hG : ∀ x y, sX x y -> G x = G y) : ext o ho G = 0 := by
 classical
 funext x
 obtain ⟨c, -, hc⟩ := ho x
 rw [Qbd ho hc, Pi.zero_apply, Finsupp.sum]
 rw [<- Finset.sum_fiberwise_of_maps_to (g := Quotient.mk sX) (t := c.support.image (Quotient.mk sX))
   (fun y hy => Finset.mem_image_of_mem _ hy)]
 refine Finset.sum_eq_zero fun q _ => ?_
 have hconst : ∀ y ∈ c.support.filter (fun y => Quotient.mk sX y = q), G y = G q.out := by
   intro y hy
   apply hG
   have := (Finset.mem_filter.mp hy).2
   rw [<- this]; exact Quotient.exact (Quotient.out_eq _).symm
 rw [Finset.sum_congr rfl fun y hy => by rw [hconst y hy]]
 rw [<- Finset.sum_smul]
 have hsum : ∑ y ∈ c.support.filter (fun y => Quotient.mk sX y = q), c y = 0 := by
   have h0 := hc (Qit q)
   rw [hk _ (Qog q), Pi.zero_apply] at h0
   rw [h0, Finsupp.sum, Finset.sum_filter]
   refine Finset.sum_congr rfl fun y _ => ?_
   simp only [Qit]; split_ifs <;> simp
 have : ∑ y ∈ c.support.filter (fun y => Quotient.mk sX y = q), ((c y : Z5) : Q5)
     = ((∑ y ∈ c.support.filter (fun y => Quotient.mk sX y = q), c y : Z5) : Q5) := by
   rw [PadicInt.coe_sum]
 rw [this, hsum, PadicInt.coe_zero, zero_smul]
lemma Qcv (a : ℤ × ℤ) (θ : ℕ -> Ω5) (N : ℕ) : ∀ x y, sX x y -> Fe a θ N x = Fe a θ N y := by
 rintro ⟨p, j⟩ ⟨p', j'⟩ ⟨h1, h2⟩
 simp only at h1 h2; subst h1
 simp only [Fe]
 congr 1
 have := Qjv a h2 p'
 rwa [add_sub_cancel] at this
lemma Qw {o o' : EF} (ho : Qa o) (ho' : Qa o')
   (h : ∀ f, Inv sX f -> o f = o' f) {G : Xs -> Ω5} (hG : ∀ x y, sX x y -> G x = G y) :
   ext o ho G = ext o' ho' G := by
 have hk : ∀ f, Inv sX f -> (o + -o') f = 0 := fun f hf => by
   simp only [LinearMap.add_apply, LinearMap.neg_apply, h f hf, add_neg_cancel]
 have h0 := Qgc (Q4 ho (Qu ho')) hk hG
 rw [Qdv ho (Qu ho'), Qdw ho'] at h0
 exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h0)
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
def Good (a : ℤ × ℤ) (θ : ℕ -> Ω5) (N : ℕ) : Prop :=
 (∀ t < N, θ t ≠ 0) ∧ ∀ t < N, ∃ ho : Qa (d t), ext (d t) ho (Fe a θ N) = (θ t) ^ 5 • Fe a θ N
include hd in
lemma eig {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) : Ot d N ≤ Qto (Fe a θ N) := by
 apply Subring.closure_le.mpr
 rintro o ((⟨c, hc, rfl⟩ | ⟨b, rfl⟩) | ⟨t, ht, rfl⟩)
 . exact ⟨Q1 hc, algebraMap Q5 Ω5 (c : Q5), by rw [Qed hc, algebraMap_smul]⟩
 . refine ⟨Qb8 b, chi a (-b), ?_⟩
   rw [Qju]; funext x
   simp only [Fe, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, Qg5]; ring
 . refine Qbp d fun _ => ?_
   obtain ⟨ho, hev⟩ := hg.2 t ht
   refine ⟨Qcd t ho, θ t, ?_⟩
   rw [Qkb t ho]; funext x
   simp only [Pi.smul_apply, smul_eq_mul]
   split_ifs with h0
   . rw [hev, Pi.smul_apply, smul_eq_mul, Qf3 a θ ht (hg.1 t ht), if_pos h0]
     have := hg.1 t ht; field_simp
   . rw [Qf3 a θ ht (hg.1 t ht), if_neg h0]
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R
lemma Qsc {N : ℕ} {o : EF} (hloc : Loc N o) (x y : Xs) (h : o (dl y) x ≠ 0) :
   x.2 N = y.2 N := by
 classical
 by_contra hne
 apply h
 set φ : ZMod 5 -> Z5 := fun z => if z = y.2 N then 1 else 0
 have h1 : mulC N φ (dl y) = dl y := by
   funext z; simp only [mulC, LinearMap.coe_mk, AddHom.coe_mk, dl, φ]
   split_ifs with h1 h2 <;> simp_all
 have h2 := LinearMap.congr_fun (hloc.2 φ) (dl y)
 simp only [Module.End.mul_apply, h1] at h2
 have h3 := congrFun h2 x
 simp only [mulC, LinearMap.coe_mk, AddHom.coe_mk, φ, if_neg hne, zero_mul] at h3
 exact h3
lemma Qe5 {N : ℕ} {o : EF} (hloc : Loc N o) (ho : Qa o) (G : Xs -> Ω5)
   (g : ZMod 5 -> Ω5) : ext o ho (fun x => G x * g (x.2 N)) = fun x => ext o ho G x * g (x.2 N) := by
 funext x
 simp only [ext, Finsupp.sum_mul]
 refine Finsupp.sum_congr (fun y hy => ?_)
 have hc := Qgv (Classical.choose_spec (ho x)).2 y
 have hne : o (dl y) x ≠ 0 := by rw [<- hc]; exact Finsupp.mem_support_iff.mp hy
 rw [Qsc hloc x y hne, smul_mul_assoc]
lemma Qjw (a : ℤ × ℤ) (θ : ℕ -> Ω5) (N : ℕ) (ω : Ω5) :
   Fe a (Function.update θ N ω) (N + 1) = fun x => Fe a θ N x * (ω⁻¹) ^ (x.2 N).val := by
 funext x
 simp only [Fe, Finset.prod_range_succ, Function.update_self, mul_assoc]
 congr 2
 refine Finset.prod_congr rfl fun t ht => ?_
 rw [Function.update_of_ne (by simp at ht; omega)]
lemma Qiu (a : ℤ × ℤ) (θ : ℕ -> Ω5) (N : ℕ) (hθ : ∀ t < N, θ t ≠ 0) : Fe a θ N ≠ 0 := by
 intro h
 have := congrFun h ((0 : Pt2), (0 : Jx))
 simp only [Fe, Qln, Finsupp.coe_zero, Pi.zero_apply, ZMod.val_zero, pow_zero,
   Finset.prod_const_one, mul_one] at this
 exact one_ne_zero this
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qck {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) {l ω : Ω5}
   (hl : ∃ ho : Qa (d N), ext (d N) ho (Fe a θ N) = l • Fe a θ N) (hω : ω ^ 5 = l) (hω0 : ω ≠ 0) :
   Good (d := d) a (Function.update θ N ω) (N + 1) := by
 refine ⟨fun t ht => ?_, fun t ht => ?_⟩
 . rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
   . rw [Function.update_of_ne (by omega)]; exact hg.1 t h
   . rw [Function.update_self]; exact hω0
 . have hloc : Loc N (d t) := Qd6 hd t N (by omega) (hd t)
   rw [Qjw]
   rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
   . obtain ⟨ho, hev⟩ := hg.2 t h
     refine ⟨ho, ?_⟩
     rw [Qe5 hloc ho (Fe a θ N) (fun z => (ω⁻¹) ^ z.val), hev, Function.update_of_ne (by omega)]
     funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
   . obtain ⟨ho, hev⟩ := hl
     refine ⟨ho, ?_⟩
     rw [Qe5 hloc ho (Fe a θ t) (fun z => (ω⁻¹) ^ z.val), hev, Function.update_self, hω]
     funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma Qby {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) {o : EF}
   (ho : o ∈ Ot d N) : ∃ hf : Qa o, ∃ l : Ω5, ext o hf (Fe a θ N) = l • Fe a θ N :=
 eig hd hg ho
lemma Qm0 (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f) (a : ℤ × ℤ) :
   ∀ N, ∃ θ : ℕ -> Ω5, Good (d := d) a θ N := by
 intro N
 induction N with
 | zero => exact ⟨fun _ => 1, fun t ht => absurd ht (Nat.not_lt_zero t), fun t ht => absurd ht (Nat.not_lt_zero t)⟩
 | succ N ih =>
   obtain ⟨θ, hg⟩ := ih
   obtain ⟨hf, l, hl⟩ := Qby hd hg (hd N)
   obtain ⟨e, he, hed⟩ := hdu N
   obtain ⟨hfe, μ, hμ⟩ := Qby hd hg he
   have hμl : μ * l = 1 := by
     have h1 := Qdu hfe hf (Fe a θ N)
     rw [hl, Qee, hμ, smul_smul] at h1
     rw [Qw _ Qj (fun f hf => by rw [hed f hf]; rfl) (Qcv a θ N), Qb5] at h1
     by_contra hne
     apply Qiu a θ N hg.1
     have : (μ * l - 1) • Fe a θ N = 0 := by rw [sub_smul, one_smul, mul_comm, <- h1, sub_self]
     exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
   have hl0 : l ≠ 0 := right_ne_zero_of_mul_eq_one hμl
   obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq l (by norm_num : 0 < 5)
   have hω0 : ω ≠ 0 := by rintro rfl; apply hl0; rw [<- hω]; norm_num
   exact ⟨_, Qck hd hg ⟨hf, hl⟩ hω hω0⟩
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R
variable (d : ℕ -> EF)
def Qef (N : ℕ) : AddSubgroup (EF) where
 carrier := {o | ∃ A : ℕ -> EF, (∀ i, A i ∈ Ot d N) ∧
   o = ∑ i ∈ Finset.range 5, A i * Tsh d N ^ i}
 zero_mem' := ⟨fun _ => 0, fun _ => (Ot d N).zero_mem, by simp⟩
 add_mem' := by
   rintro a b ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
   exact ⟨fun i => A i + B i, fun i => (Ot d N).add_mem (hA i) (hB i), by
     rw [<- Finset.sum_add_distrib]; simp only [add_mul]⟩
 neg_mem' := by
   rintro a ⟨A, hA, rfl⟩
   refine ⟨fun i => -A i, fun i => (Ot d N).neg_mem (hA i), ?_⟩
   rw [<- Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun i _ => ?_
   ext f; simp
variable {d} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qhj (N : ℕ) : ∀ o ∈ Ot d (N + 1), o ∈ Qef d N := by
 let LM : Subring (EF) :=
   { carrier := {m | ∀ x ∈ Qef d N, m * x ∈ Qef d N}
     mul_mem' := fun ha hb x hx => by rw [mul_assoc]; exact ha _ (hb x hx)
     one_mem' := fun x hx => by rwa [one_mul]
     add_mem' := fun ha hb x hx => by rw [add_mul]; exact (Qef d N).add_mem (ha x hx) (hb x hx)
     zero_mem' := fun x _ => by rw [zero_mul]; exact (Qef d N).zero_mem
     neg_mem' := fun {m} ha x hx => by
       have e : -m * x = -(m * x) := by ext f; simp
       rw [e]; exact (Qef d N).neg_mem (ha x hx) }
 have hTcomm : ∀ m ∈ Os d, Tsh d N * m = m * Tsh d N := fun m hm => Qn hd _ (Qbf hd N) _ hm
 have hgen : ∀ m ∈ Ot d N, m ∈ LM := by
   intro m hm x ⟨A, hA, hx⟩
   refine ⟨fun i => m * A i, fun i => (Ot d N).mul_mem hm (hA i), ?_⟩
   rw [hx, Finset.mul_sum]; simp only [mul_assoc]
 have hT : Tsh d N ∈ LM := by
   intro x ⟨A, hA, hx⟩
   have hT5 : Tsh d N ^ 5 = d N := Qfz hd N
   refine ⟨fun i => if i = 0 then A 4 * d N else A (i - 1), fun i => ?_, ?_⟩
   . show (if i = 0 then A 4 * d N else A (i - 1)) ∈ Ot d N
     split_ifs
     . exact (Ot d N).mul_mem (hA 4) (hd N)
     . exact hA _
   . rw [hx, Finset.mul_sum]
     have hc : ∀ i, Tsh d N * (A i * Tsh d N ^ i) = A i * Tsh d N ^ (i + 1) := by
       intro i
       rw [<- mul_assoc, hTcomm _ (Qm d N (hA i)), mul_assoc, <- pow_succ']
     simp only [hc, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
     simp only [if_true, show (1 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 0 by norm_num,
       show (3 : ℕ) ≠ 0 by norm_num, show (4 : ℕ) ≠ 0 by norm_num, if_false]
     rw [pow_zero, mul_one, <- hT5]
     norm_num
     abel
 have hle : Ot d (N + 1) ≤ LM := by
   apply Subring.closure_le.mpr
   rintro o ((⟨c, hc, rfl⟩ | ⟨b, rfl⟩) | ⟨t, ht, rfl⟩)
   . exact hgen _ (Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩)))
   . exact hgen _ (Qio hd N b)
   . rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
     . exact hgen _ (Qd7 hd h)
     . exact hT
 intro o ho
 have h1 : (1 : EF) ∈ Qef d N :=
   ⟨fun i => if i = 0 then 1 else 0, fun i => by
     show (if i = 0 then (1 : EF) else 0) ∈ Ot d N
     split_ifs; exact (Ot d N).one_mem; exact (Ot d N).zero_mem,
     by simp [Finset.sum_range_succ]⟩
 have := hle ho 1 h1
 rwa [mul_one] at this
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R
def EV (o : EF) (G : Xs -> Ω5) (l : Ω5) : Prop := ∃ ho : Qa o, ext o ho G = l • G
lemma Qb9 {o o' : EF} {G : Xs -> Ω5} {l l' : Ω5} (h : EV o G l) (h' : EV o' G l') :
   EV (o * o') G (l * l') := by
 obtain ⟨ho, hl⟩ := h; obtain ⟨ho', hl'⟩ := h'
 exact ⟨Qbi ho ho', by rw [Qdu ho ho', hl', Qee, hl, smul_smul, mul_comm]⟩
lemma Qpn {o o' : EF} {G : Xs -> Ω5} {l l' : Ω5} (h : EV o G l) (h' : EV o' G l') :
   EV (o + o') G (l + l') := by
 obtain ⟨ho, hl⟩ := h; obtain ⟨ho', hl'⟩ := h'
 exact ⟨Q4 ho ho', by rw [Qdv ho ho', hl, hl', add_smul]⟩
lemma Qgw (G : Xs -> Ω5) : EV 1 G 1 := ⟨Qj, by rw [Qb5, one_smul]⟩
lemma Qsd (G : Xs -> Ω5) : EV 0 G 0 := ⟨Qbm, by rw [Qf2, zero_smul]⟩
lemma Qgx {o : EF} {G : Xs -> Ω5} {l : Ω5} (h : EV o G l) (k : ℕ) : EV (o ^ k) G (l ^ k) := by
 induction k with
 | zero => simpa using Qgw G
 | succ k ih => rw [pow_succ, pow_succ]; exact Qb9 ih h
lemma Qiv {ι : Type*} (s : Finset ι) {o : ι -> EF} {G : Xs -> Ω5} {l : ι -> Ω5}
   (h : ∀ i ∈ s, EV (o i) G (l i)) : EV (∑ i ∈ s, o i) G (∑ i ∈ s, l i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using Qsd G
 | insert a s ha ih =>
   rw [Finset.sum_insert ha, Finset.sum_insert ha]
   exact Qpn (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma Qx {o : EF} {G : Xs -> Ω5} {l l' : Ω5} (hG : G ≠ 0) (h : EV o G l)
   (h' : EV o G l') : l = l' := by
 obtain ⟨ho, hl⟩ := h; obtain ⟨ho', hl'⟩ := h'
 have e : l • G = l' • G := by rw [<- hl, <- hl']
 have : (l - l') • G = 0 := by rw [sub_smul, e, sub_self]
 exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hG)
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma EV_T {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N t : ℕ} (hg : Good (d := d) a θ N) (ht : t < N) (ht1 : d t ≠ 1) :
   EV (Tsh d t) (Fe a θ N) (θ t) := by
 obtain ⟨ho, hev⟩ := hg.2 t ht
 rw [Tsh, Qbc d ht1]
 refine ⟨Qcd t ho, ?_⟩
 rw [Qkb t ho]; funext x
 simp only [Pi.smul_apply, smul_eq_mul]
 split_ifs with h0
 . rw [hev, Pi.smul_apply, smul_eq_mul, Qf3 a θ ht (hg.1 t ht), if_pos h0]
   have := hg.1 t ht; field_simp
 . rw [Qf3 a θ ht (hg.1 t ht), if_neg h0]
lemma Qnt {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} {m : EF} (hm : m ∈ Ot d N) {μ : Ω5}
   (h : EV m (Fe a θ N) μ) (ω : Ω5) : EV m (Fe a (Function.update θ N ω) (N + 1)) μ := by
 obtain ⟨ho, hl⟩ := h
 refine ⟨ho, ?_⟩
 rw [Qjw, Qe5 (Qd6 hd N N le_rfl hm) ho (Fe a θ N) (fun z => (ω⁻¹) ^ z.val), hl]
 funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
def Faith (N : ℕ) : Prop :=
 ∀ o ∈ Ot d N, (∀ a θ, Good (d := d) a θ N -> EV o (Fe a θ N) 0) -> ∀ f, Inv sX f -> o f = 0
lemma Qk {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) : Fe a θ N ≠ 0 :=
 Qiu a θ N hg.1
lemma Qf4 {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) {o e : EF}
   (he : e ∈ Ot d N) (heo : ∀ f, Inv sX f -> (e * o) f = f) {l : Ω5} (hl : EV o (Fe a θ N) l) : l ≠ 0 := by
 obtain ⟨hfe, μ, hμ⟩ := eig hd hg he
 have h1 := Qb9 ⟨hfe, hμ⟩ hl
 have h1' : EV 1 (Fe a θ N) (μ * l) := by
   obtain ⟨hf1, h1e⟩ := h1
   refine ⟨Qj, ?_⟩
   rw [<- Qw hf1 Qj (fun f hf => by rw [heo f hf]; rfl) (Qcv a θ N), h1e]
 have := Qx (Qk hd hg) h1' (Qgw _)
 exact right_ne_zero_of_mul_eq_one this
lemma Qoh (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f) {N : ℕ} (hF : Faith (d := d) N) :
   Faith (d := d) (N + 1) := by
 intro o ho hzero f hf
 by_cases hN1 : d N = 1
 . have hoN : o ∈ Ot d N := Qgt hd hN1 ho
   refine hF o hoN (fun a θ hg => ?_) f hf
   have hl1 : ∃ ho : Qa (d N), ext (d N) ho (Fe a θ N) = (1 : Ω5) • Fe a θ N := by
     obtain ⟨hfN, -, -⟩ := eig hd hg (hd N)
     exact ⟨hfN, by rw [Qkc hN1 hfN Qj, Qb5, one_smul]⟩
   have hg' := Qck hd hg hl1 (one_pow 5) one_ne_zero
   have h := hzero a _ hg'
   have e : Fe a (Function.update θ N 1) (N + 1) = Fe a θ N := by
     rw [Qjw]; funext x; simp
   rwa [e] at h
 obtain ⟨A, hA, rfl⟩ := Qhj hd N o ho
 have hAz : ∀ i < 5, ∀ a θ, Good (d := d) a θ N -> EV (A i) (Fe a θ N) 0 := by
   intro i hi5 a θ hg
   obtain ⟨hfN, lN, hlN⟩ := eig hd hg (hd N)
   obtain ⟨e, he, hed⟩ := hdu N
   have hlN0 : lN ≠ 0 := Qf4 hd hg (Qq d (le_refl N) he) hed ⟨hfN, hlN⟩
   obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq lN (by norm_num : 0 < 5)
   have hω0 : ω ≠ 0 := by rintro rfl; apply hlN0; rw [<- hω]; norm_num
   have hμ : ∀ i, ∃ μ, EV (A i) (Fe a θ N) μ := fun i => by
     obtain ⟨hf', μ, h'⟩ := eig hd hg (hA i); exact ⟨μ, hf', h'⟩
   choose μ hμ using hμ
   set ζ := zz 1
   have hζ : IsPrimitiveRoot ζ 5 := by simpa using Qbr 1
   have hsum0 : ∀ c : ZMod 5, ∑ k ∈ Finset.range 5, μ k * ω ^ k * K1.ez ζ (c * (k : ZMod 5)) = 0 := by
     intro c
     set ω' := ω * ζ ^ c.val
     have hζc : (ζ ^ c.val) ^ 5 = 1 := by rw [<- pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
     have hω' : ω' ^ 5 = lN := by simp only [ω', mul_pow, hζc, mul_one, hω]
     have hω'0 : ω' ≠ 0 := mul_ne_zero hω0 (pow_ne_zero _ (hζ.ne_zero (by norm_num)))
     have hg' := Qck hd hg ⟨hfN, hlN⟩ hω' hω'0
     have hEV : EV (∑ i ∈ Finset.range 5, A i * Tsh d N ^ i) (Fe a (Function.update θ N ω') (N + 1))
         (∑ k ∈ Finset.range 5, μ k * ω' ^ k) := by
       refine Qiv _ fun k _ => Qb9 (Qnt hd (hA k) (hμ k) ω') ?_
       have hT := EV_T hd hg' (Nat.lt_succ_self N) hN1
       rw [Function.update_self] at hT
       exact Qgx hT k
     have := Qx (Qk hd hg') hEV (hzero a _ hg')
     rw [<- this]
     refine Finset.sum_congr rfl fun k hk => ?_
     simp only [ω', mul_pow, K1.ez]
     rw [ZMod.val_mul, <- pow_mul, <- pow_eq_pow_mod _ hζ.pow_eq_one]
     have hk5 : (k : ZMod 5).val = k := ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
     rw [hk5]; ring
   have hk : μ i * ω ^ i = 0 := by
       have h5 : (5 : Ω5) * (μ i * ω ^ i) = 0 := by
         have e : ∑ c : ZMod 5, K1.ez ζ (-(c * (i : ZMod 5))) *
             (∑ k ∈ Finset.range 5, μ k * ω ^ k * K1.ez ζ (c * (k : ZMod 5))) = 0 := by
           simp [hsum0]
         rw [<- e]
         simp only [Finset.mul_sum]
         rw [Finset.sum_comm]
         have e2 : ∀ k ∈ Finset.range 5, ∑ c : ZMod 5, K1.ez ζ (-(c * (i : ZMod 5))) *
             (μ k * ω ^ k * K1.ez ζ (c * (k : ZMod 5)))
             = μ k * ω ^ k * ∑ c : ZMod 5, K1.ez ζ (c * ((k : ZMod 5) - (i : ZMod 5))) := by
           intro k _
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun c _ => ?_
           rw [mul_sub, sub_eq_add_neg, K1.Qea hζ.pow_eq_one]; ring
         rw [Finset.sum_congr rfl e2]
         simp_rw [K1.Qlm hζ]
         rw [Finset.sum_eq_single i]
         . simp; ring
         . intro k hk hki
           rw [if_neg]; · ring
           intro h
           apply hki
           have := sub_eq_zero.mp h
           have hk5 := Finset.mem_range.mp hk
           have := congrArg ZMod.val this
           rwa [ZMod.val_natCast_of_lt hk5, ZMod.val_natCast_of_lt hi5] at this
         . intro h; exact absurd (Finset.mem_range.mpr hi5) h
       exact (mul_eq_zero.mp h5).resolve_left (by norm_num)
   have hμ0 : μ i = 0 := (mul_eq_zero.mp hk).resolve_right (pow_ne_zero _ hω0)
   rw [<- hμ0]; exact hμ i
 rw [LinearMap.sum_apply]
 refine Finset.sum_eq_zero fun i hi => ?_
 rw [Module.End.mul_apply]
 have hTi : Tsh d N ^ i ∈ Os d := (Os d).pow_mem (Qbf hd N) i
 exact hF (A i) (hA i) (hAz i (Finset.mem_range.mp hi)) _ (Qfi hd _ hTi f hf)
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R Template
def ptK (K : ℕ) (x : Fin 2 -> ZMod (5 ^ K)) : Pt2 :=
 (⟨((x 0).val : ℚ) / 5 ^ K, ⟨K, (x 0).val, by field_simp; push_cast; ring⟩⟩,
  ⟨((x 1).val : ℚ) / 5 ^ K, ⟨K, (x 1).val, by field_simp; push_cast; ring⟩⟩)
def cls (K : ℕ) (g : Pt2) : Fin 2 -> ZMod (5 ^ K) := by
 classical exact fun i => if h : Lev K (coord i g) then ((Classical.choose h : ℤ) : ZMod (5 ^ K)) else 0
lemma Qq3 {K : ℕ} {g : Pt2} (hg : ∀ i, Lev K (coord i g)) (i : Fin 2) :
   ∃ z : ℤ, (5 : ℚ) ^ K * coord i g = z ∧ cls K g i = (z : ZMod (5 ^ K)) := by
 refine ⟨Classical.choose (hg i), Classical.choose_spec (hg i), ?_⟩
 simp only [cls, dif_pos (hg i)]
lemma Qc9 {K : ℕ} {g : Pt2} (hg : ∀ i, Lev K (coord i g)) : g - ptK K (cls K g) ∈ Gen.Lat := by
 rw [Q6]
 intro i
 obtain ⟨z, hz, hc⟩ := Qq3 hg i
 have hval : (((cls K g i).val : ℤ) : ℤ) = z % (5 ^ K : ℕ) := by
   rw [hc, ZMod.val_intCast]
 have hcoord : coord i (ptK K (cls K g)) = ((cls K g i).val : ℚ) / 5 ^ K := by
   fin_cases i <;> simp [coord, ptK]
 have hcv : ((cls K g i).val : ℚ) = ((z % (5 ^ K : ℕ) : ℤ) : ℚ) := by exact_mod_cast hval
 have hq : z % (5 ^ K : ℕ) = z - (5 ^ K : ℕ) * (z / (5 ^ K : ℕ)) := Int.emod_def _ _
 refine ⟨z / (5 ^ K : ℕ), ?_⟩
 have h5 : (5 : ℚ) ^ K ≠ 0 := by positivity
 rw [Qz, hcoord, hcv, hq]
 push_cast
 field_simp
 linear_combination hz
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R Template
def bvec {K : ℕ} (b : Fin 2 -> ZMod (5 ^ K)) : ℤ × ℤ := (((b 0).val : ℤ), ((b 1).val : ℤ))
lemma Qnu (K : ℕ) (b x : Fin 2 -> ZMod (5 ^ K)) :
   chi (bvec b) (ptK K x) = K1.ez (zz K) (K1.dot b x) := by
 simp only [chi, bvec, ptK]
 have h1 : (5 : ℚ) ^ K * (((b 0).val : ℤ) * (((x 0).val : ℚ) / 5 ^ K)) = (((b 0).val * (x 0).val : ℕ) : ℤ) := by
   field_simp; push_cast; ring
 have h2 : (5 : ℚ) ^ K * (((b 1).val : ℤ) * (((x 1).val : ℚ) / 5 ^ K)) = (((b 1).val * (x 1).val : ℕ) : ℤ) := by
   field_simp; push_cast; ring
 rw [Qec h1, Qec h2, zpow_natCast, zpow_natCast, <- pow_add]
 simp only [K1.ez, K1.dot, Fin.sum_univ_two]
 rw [ZMod.val_add, ZMod.val_mul, ZMod.val_mul]
 rw [pow_eq_pow_mod ((b 0).val * (x 0).val + (b 1).val * (x 1).val) (Qbr K).pow_eq_one]
 congr 1
 rw [Nat.add_mod]
lemma Qtp (a : ℤ × ℤ) (θ : ℕ -> Ω5) (g : Pt2) : EV (sig g) (Fe a θ 0) (chi a (-g)) := by
 refine ⟨Qb8 g, ?_⟩
 rw [Qju]; funext x
 simp only [Fe, Finset.range_zero, Finset.prod_empty, mul_one, Pi.smul_apply, smul_eq_mul,
   sub_eq_add_neg, Qg5]; ring
lemma Qnv {c : Z5} (hc : c ∈ Coef.Lam) (G : Xs -> Ω5) :
   EV (scal c) G (algebraMap Q5 Ω5 (c : Q5)) :=
 ⟨Q1 hc, by rw [Qed hc, algebraMap_smul]⟩
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qlp {o : EF} (ho : o ∈ Ot d 0) :
   ∃ K, ∃ A : (Fin 2 -> ZMod (5 ^ K)) -> Z5, (∀ x, A x ∈ Coef.Lam) ∧
     (∀ f, Inv sX f -> o f = ∑ x, A x • sig (ptK K x) f) ∧
     ∀ (θ : ℕ -> Ω5) (b : Fin 2 -> ZMod (5 ^ K)),
       EV o (Fe (-bvec b) θ 0) (∑ x, algebraMap Q5 Ω5 (A x : Q5) * K1.ez (zz K) (K1.dot b x)) := by
 classical
 have hM : o ∈ Mspan d 0 := by
   have := Qhz hd 0 0 le_rfl ho 1 (Qdk hd 0); rwa [mul_one] at this
 obtain ⟨F, hFΛ, -, rfl⟩ := Qdl d hM
 obtain ⟨K, hK⟩ := Qct (F.support.image Prod.fst)
 have hlev : ∀ k ∈ F.support, ∀ i, Lev K (coord i k.1) := fun k hk => hK _ (Finset.mem_image_of_mem _ hk)
 refine ⟨K, fun x => ∑ k ∈ F.support.filter (fun k => cls K k.1 = x), F k, fun x => ?_, fun f hf => ?_,
   fun θ b => ?_⟩
 . exact Coef.Lam.sum_mem fun k _ => hFΛ k
 . rw [Finsupp.sum, LinearMap.sum_apply]
   have e1 : ∀ k ∈ F.support, (scal (F k) * mono d 0 k) f = F k • sig (ptK K (cls K k.1)) f := by
     intro k hk
     simp only [Module.End.mul_apply, scal, mono, tm, Module.End.one_apply, LinearMap.smul_apply]
     congr 1
     exact Qdm (Qc9 (hlev k hk)) hf
   rw [Finset.sum_congr rfl e1]
   simp only [Finset.sum_smul]
   rw [<- Finset.sum_fiberwise F.support (fun k => cls K k.1)]
   refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k hk => ?_
   rw [(Finset.mem_filter.mp hk).2]
 . rw [Finsupp.sum]
   have hEV : ∀ k ∈ F.support, EV (scal (F k) * mono d 0 k) (Fe (-bvec b) θ 0)
       (algebraMap Q5 Ω5 (F k : Q5) * K1.ez (zz K) (K1.dot b (cls K k.1))) := by
     intro k hk
     refine Qb9 (Qnv (hFΛ k) _) ?_
     have hs := Qtp (-bvec b) θ k.1
     simp only [mono, tm, mul_one]
     convert hs using 1
     have hl : -k.1 = -ptK K (cls K k.1) + -(k.1 - ptK K (cls K k.1)) := by abel
     rw [hl, Qjv _ (Gen.Lat.neg_mem (Qc9 (hlev k hk))), <- Qnu]
     simp only [chi, bvec, Prod.fst_neg, Prod.snd_neg, Prod.fst, Prod.snd]
     push_cast; ring_nf
   have := Qiv F.support hEV
   convert this using 1
   rw [<- Finset.sum_fiberwise F.support (fun k => cls K k.1)]
   refine Finset.sum_congr rfl fun x _ => ?_
   simp only [PadicInt.coe_sum, map_sum, Finset.sum_mul]
   refine Finset.sum_congr rfl fun k hk => ?_
   rw [(Finset.mem_filter.mp hk).2]
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R Template
lemma Qlq {K : ℕ} (A : (Fin 2 -> ZMod (5 ^ K)) -> Ω5)
   (h : ∀ b, ∑ x, A x * K1.ez (zz K) (K1.dot b x) = 0) : ∀ x, A x = 0 := by
 classical
 haveI : NeZero (5 ^ K) := ⟨by positivity⟩
 intro x0
 have hξ := Qbr K
 have h1 : (zz K) ^ (5 ^ K) = 1 := hξ.pow_eq_one
 have key : ∑ b : Fin 2 -> ZMod (5 ^ K), K1.ez (zz K) (-(K1.dot b x0)) * ∑ x, A x * K1.ez (zz K) (K1.dot b x)
     = ((5 ^ K : ℕ) : Ω5) ^ 2 * A x0 := by
   simp only [Finset.mul_sum]
   rw [Finset.sum_comm]
   have e : ∀ x, ∑ b : Fin 2 -> ZMod (5 ^ K), K1.ez (zz K) (-(K1.dot b x0)) * (A x * K1.ez (zz K) (K1.dot b x))
       = A x * ∑ b, K1.ez (zz K) (K1.dot b (x - x0)) := by
     intro x; rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun b _ => ?_
     rw [<- K1.Qjs, sub_eq_add_neg, K1.Qea h1]; ring
   simp_rw [e, K1.Qf1 hξ, sub_eq_zero]
   simp [mul_comm]
 simp only [h, mul_zero, Finset.sum_const_zero] at key
 have h5 : ((5 ^ K : ℕ) : Ω5) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show (5 ^ K : ℕ) ≠ 0 by positivity))
 exact ((mul_eq_zero.mp key.symm).resolve_left h5)
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma good_zero (a : ℤ × ℤ) (θ : ℕ -> Ω5) : Good (d := d) a θ 0 :=
 ⟨fun t ht => absurd ht (Nat.not_lt_zero t), fun t ht => absurd ht (Nat.not_lt_zero t)⟩
lemma Qoi : Faith (d := d) 0 := by
 intro o ho hz f hf
 obtain ⟨K, A, -, hrep, hev⟩ := Qlp hd ho
 have hA : ∀ x, algebraMap Q5 Ω5 (A x : Q5) = 0 := by
   apply Qlq
   intro b
   exact Qx (Qk hd (good_zero hd (-bvec b) (fun _ => 1))) (hev (fun _ => 1) b)
     (hz _ _ (good_zero hd _ _))
 have hA0 : ∀ x, A x = 0 := fun x => by
   have := hA x
   rw [map_eq_zero_iff _ (algebraMap Q5 Ω5).injective] at this
   exact Subtype.ext (by simpa using this)
 rw [hrep f hf]
 simp [hA0]
lemma faith (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f) : ∀ N, Faith (d := d) N := by
 intro N
 induction N with
 | zero => exact Qoi hd
 | succ N ih => exact Qoh hd hdu ih
end Chars
namespace Small
open BL
def Sm (x : Ω5) : Prop := IsIntegral Z5 x ∧ ∃ n : ℕ, 0 < n ∧ IsIntegral Z5 (x ^ n * (5 : Ω5)⁻¹)
lemma int_nat (k : ℕ) : IsIntegral Z5 ((k : ℕ) : Ω5) := by
 have := isIntegral_algebraMap (R := Z5) (A := Ω5) (x := (k : Z5)); simpa using this
lemma Qbz (c : Z5) : IsIntegral Z5 (algebraMap Q5 Ω5 (c : Q5)) := by
 have := isIntegral_algebraMap (R := Z5) (A := Ω5) (x := c)
 rwa [IsScalarTower.algebraMap_apply Z5 Q5 Ω5] at this
lemma Qb6 {x y : Ω5} (hx : Sm x) (hy : IsIntegral Z5 y) : Sm (x * y) := by
 obtain ⟨hxi, n, hn, hxn⟩ := hx
 refine ⟨hxi.mul hy, n, hn, ?_⟩
 rw [mul_pow, mul_comm (x ^ n), mul_assoc]; exact (hy.pow n).mul hxn
lemma Qpo {x : Ω5} (hxi : IsIntegral Z5 x) {k : ℕ} (hk : 0 < k) (h : Sm (x ^ k)) : Sm x := by
 obtain ⟨-, n, hn, hxn⟩ := h
 exact ⟨hxi, k * n, Nat.mul_pos hk hn, by rwa [pow_mul]⟩
lemma Qiw {x : Ω5} (hx : Sm x) : Sm (-x) := by
 have := Qb6 hx (isIntegral_one.neg : IsIntegral Z5 (-1 : Ω5)); simpa using this
lemma Qgy {x y : Ω5} (hx : Sm x) (hy : Sm y) : Sm (x + y) := by
 obtain ⟨hxi, n, hn, hxn⟩ := hx
 obtain ⟨hyi, m, hm, hym⟩ := hy
 refine ⟨hxi.add hyi, n + m, by omega, ?_⟩
 rw [add_pow, Finset.sum_mul]
 refine IsIntegral.sum _ fun i hi => ?_
 have hi' : i ≤ n + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
 by_cases hin : n ≤ i
 . have e : x ^ i * y ^ (n + m - i) * ((n + m).choose i : Ω5) * (5 : Ω5)⁻¹
       = (x ^ n * (5 : Ω5)⁻¹) * (x ^ (i - n) * y ^ (n + m - i) * ((n + m).choose i : Ω5)) := by
     rw [show x ^ i = x ^ n * x ^ (i - n) by rw [<- pow_add]; congr 1; omega]; ring
   rw [e]
   exact hxn.mul (((hxi.pow _).mul (hyi.pow _)).mul (int_nat _))
 . have e : x ^ i * y ^ (n + m - i) * ((n + m).choose i : Ω5) * (5 : Ω5)⁻¹
       = (y ^ m * (5 : Ω5)⁻¹) * (x ^ i * y ^ (n - i) * ((n + m).choose i : Ω5)) := by
     rw [show y ^ (n + m - i) = y ^ m * y ^ (n - i) by rw [<- pow_add]; congr 1; omega]; ring
   rw [e]
   exact hym.mul (((hxi.pow _).mul (hyi.pow _)).mul (int_nat _))
lemma Qtq {x y : Ω5} (hx : Sm x) (hy : Sm y) : Sm (x - y) := by
 rw [sub_eq_add_neg]; exact Qgy hx (Qiw hy)
lemma Qq4 : IsIntegral Z5 (5 : Ω5) := by simpa using int_nat 5
lemma Qhk {z : Ω5} (hz : IsIntegral Z5 z) : Sm (5 * z) := by
 refine ⟨Qq4.mul hz, 1, one_pos, ?_⟩
 rw [pow_one, mul_comm, <- mul_assoc, inv_mul_cancel₀ (by norm_num : (5 : Ω5) ≠ 0), one_mul]; exact hz
def Cong (x y : Ω5) : Prop := Sm (x - y)
lemma Qkd {θ : Ω5} (hθ : IsIntegral Z5 θ) (h : Cong (θ ^ 5) 1) : Cong θ 1 := by
 apply Qpo (hθ.sub isIntegral_one) (by norm_num : 0 < 5)
 have e : (θ - 1) ^ 5 = (θ ^ 5 - 1) - 5 * (θ ^ 4 - 2 * θ ^ 3 + 2 * θ ^ 2 - θ) := by ring
 rw [e]
 refine Qtq h (Qhk ?_)
 have h2 : IsIntegral Z5 (2 : Ω5) := by simpa using int_nat 2
 exact (((hθ.pow 4).sub (h2.mul (hθ.pow 3))).add (h2.mul (hθ.pow 2))).sub hθ
lemma cong_pow {x : Ω5} (hx : IsIntegral Z5 x) (h : Cong x 1) (k : ℕ) : Cong (x ^ k) 1 := by
 rcases Nat.eq_zero_or_pos k with rfl | hk
 . simp only [Cong, pow_zero, sub_self]
   exact ⟨isIntegral_zero, 1, one_pos, by simp [isIntegral_zero]⟩
 . have e : x ^ k - 1 = (x - 1) * ∑ i ∈ Finset.range k, x ^ i := by
     rw [mul_comm, geom_sum_mul]
   unfold Cong; rw [e]
   exact Qb6 h (IsIntegral.sum _ fun i _ => hx.pow i)
lemma Qeg (c : Z5) : Sm (algebraMap Q5 Ω5 (c : Q5)) ↔ ‖c‖ < 1 := by
 constructor
 . rintro ⟨-, n, hn, h⟩
   have e : (algebraMap Q5 Ω5 (c : Q5)) ^ n * (5 : Ω5)⁻¹ = algebraMap Q5 Ω5 ((c : Q5) ^ n / 5) := by
     rw [map_div₀, map_pow, div_eq_mul_inv, map_ofNat]
   rw [e] at h
   have hle := Qd9 h
   rw [norm_div, norm_pow] at hle
   have h5 : ‖(5 : Q5)‖ = (5 : ℝ)⁻¹ := by
     have := Padic.norm_p (p := 5); simpa using this
   rw [h5, div_inv_eq_mul] at hle
   have hc : ‖(c : Q5)‖ = ‖c‖ := rfl
   rw [hc] at hle
   by_contra hge
   push Not at hge
   have : (1 : ℝ) ≤ ‖c‖ ^ n := one_le_pow₀ hge
   nlinarith
 . intro h
   obtain ⟨c', hc'⟩ : (5 : Z5) ∣ c := by
     have := (PadicInt.norm_lt_one_iff_dvd c).mp h; exact_mod_cast this
   have e : algebraMap Q5 Ω5 (c : Q5) = 5 * algebraMap Q5 Ω5 (c' : Q5) := by
     rw [hc', PadicInt.coe_mul, map_mul]; congr 1
   rw [e]; exact Qhk (Qbz c')
lemma Qix {m : ℕ} (hm : ¬ 5 ∣ m) : ¬ Sm (m : Ω5) := by
 intro h
 have e : ((m : ℕ) : Ω5) = algebraMap Q5 Ω5 (((m : Z5)) : Q5) := by simp
 rw [e, Qeg] at h
 have : ‖(m : Z5)‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
   ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm)
 linarith
lemma Qgd {l : Ω5} {n : ℕ} (hn : 0 < n) (hl : l ^ n = 1) (hc : Cong l 1) :
   ∃ s : ℕ, l ^ (5 ^ s) = 1 := by
 obtain ⟨s, m, hm5, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 5 (by norm_num)
 refine ⟨s, ?_⟩
 set w := l ^ (5 ^ s)
 have hli : IsIntegral Z5 l := IsIntegral.of_pow hn (by rw [hl]; exact isIntegral_one)
 have hw : w ^ m = 1 := by rw [<- pow_mul, <- hnm, hl]
 have hwc : Cong w 1 := cong_pow hli hc _
 by_contra hw1
 have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm5)
 have hsum : ∑ i ∈ Finset.range m, w ^ i = 0 := by
   rw [geom_sum_eq hw1, hw, sub_self, zero_div]
 have hwi : IsIntegral Z5 w := hli.pow _
 have hS : Sm (∑ i ∈ Finset.range m, (w ^ i - 1)) := by
   have : ∀ s : Finset ℕ, Sm (∑ i ∈ s, (w ^ i - 1)) := by
     intro s
     induction s using Finset.induction_on with
     | empty => simp only [Finset.sum_empty]; exact ⟨isIntegral_zero, 1, one_pos, by simp [isIntegral_zero]⟩
     | insert a s ha ih => rw [Finset.sum_insert ha]; exact Qgy (cong_pow hwi hwc a) ih
   exact this _
 rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub] at hS
 exact Qix hm5 (by simpa using Qiw hS)
end Small
namespace Chars
open BL TemplateF FinalX CC S2R Small
lemma Qse : Sm 0 := ⟨isIntegral_zero, 1, one_pos, by simp [isIntegral_zero]⟩
lemma Qeu (x : Ω5) : Cong x x := by unfold Cong; rw [sub_self]; exact Qse
lemma Qlr : ∀ (s : ℕ) (w : Ω5), w ^ (5 ^ s) = 1 -> IsIntegral Z5 w ∧ Cong w 1 := by
 intro s
 induction s with
 | zero => intro w hw; simp at hw; subst hw; exact ⟨isIntegral_one, Qeu 1⟩
 | succ s ih =>
   intro w hw
   have hwi : IsIntegral Z5 w := IsIntegral.of_pow (by positivity : 0 < 5 ^ (s + 1)) (by rw [hw]; exact isIntegral_one)
   have h5 := ih (w ^ 5) (by rw [<- pow_mul, <- pow_succ']; exact hw)
   exact ⟨hwi, Qkd hwi h5.2⟩
lemma Qls (x : ℚ) : ∃ s, (eps x) ^ (5 ^ s) = 1 := by
 by_cases hx : x ∈ Psi
 . obtain ⟨L, z, hz⟩ := hx
   refine ⟨L, ?_⟩
   rw [Qec hz, <- zpow_natCast, <- zpow_mul, mul_comm, zpow_mul, zpow_natCast, (Qbr L).pow_eq_one, one_zpow]
 . refine ⟨0, ?_⟩; simp [eps, hx]
lemma Qh4 (a : ℤ × ℤ) (g : Pt2) : ∃ s, (chi a g) ^ (5 ^ s) = 1 := by
 obtain ⟨s, hs⟩ := Qls ((a.1 : ℚ) * (g.1 : ℚ))
 obtain ⟨s', hs'⟩ := Qls ((a.2 : ℚ) * (g.2 : ℚ))
 refine ⟨s + s', ?_⟩
 simp only [chi, mul_pow]
 rw [pow_add, pow_mul, hs, one_pow, one_mul, mul_comm (5 ^ s), pow_mul, hs', one_pow]
lemma Qjx (a : ℤ × ℤ) (θ : ℕ -> Ω5) (N : ℕ) (g : Pt2) : EV (sig g) (Fe a θ N) (chi a (-g)) := by
 refine ⟨Qb8 g, ?_⟩
 rw [Qju]; funext x
 simp only [Fe, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, Qg5]; ring
def Qsf (G : Xs -> Ω5) : Subring (EF) where
 carrier := {o | ∃ ho : Qa o, ∃ (l : Ω5) (q : Z5), ext o ho G = l • G ∧
   o (fun _ => 1) = q • (fun _ => 1) ∧ IsIntegral Z5 l ∧ Cong l (algebraMap Q5 Ω5 (q : Q5))}
 one_mem' := ⟨Qj, 1, 1, by rw [Qb5, one_smul], by simp, isIntegral_one, by simp [Qeu]⟩
 zero_mem' := ⟨Qbm, 0, 0, by rw [Qf2, zero_smul], by simp, isIntegral_zero, by simp [Qeu]⟩
 add_mem' := by
   rintro a b ⟨ha, l, q, hl, hq, hli, hlc⟩ ⟨hb, l', q', hl', hq', hli', hlc'⟩
   refine ⟨Q4 ha hb, l + l', q + q', by rw [Qdv ha hb, hl, hl', add_smul],
     by rw [LinearMap.add_apply, hq, hq', add_smul], hli.add hli', ?_⟩
   unfold Cong at *
   have e : l + l' - algebraMap Q5 Ω5 ((q + q' : Z5) : Q5)
       = (l - algebraMap Q5 Ω5 (q : Q5)) + (l' - algebraMap Q5 Ω5 (q' : Q5)) := by
     rw [PadicInt.coe_add, map_add]; ring
   rw [e]; exact Qgy hlc hlc'
 neg_mem' := by
   rintro a ⟨ha, l, q, hl, hq, hli, hlc⟩
   refine ⟨Qu ha, -l, -q, by rw [Qdw ha, hl, neg_smul],
     by rw [LinearMap.neg_apply, hq, neg_smul], hli.neg, ?_⟩
   unfold Cong at *
   have e : -l - algebraMap Q5 Ω5 ((-q : Z5) : Q5) = -(l - algebraMap Q5 Ω5 (q : Q5)) := by
     rw [PadicInt.coe_neg, map_neg]; ring
   rw [e]; exact Qiw hlc
 mul_mem' := by
   rintro a b ⟨ha, l, q, hl, hq, hli, hlc⟩ ⟨hb, l', q', hl', hq', hli', hlc'⟩
   refine ⟨Qbi ha hb, l * l', q * q', by rw [Qdu ha hb, hl', Qee, hl, smul_smul, mul_comm],
     by rw [Module.End.mul_apply, hq', map_smul, hq, smul_smul, mul_comm], hli.mul hli', ?_⟩
   unfold Cong at *
   have e : l * l' - algebraMap Q5 Ω5 ((q * q' : Z5) : Q5)
       = (l' - algebraMap Q5 Ω5 (q' : Q5)) * l
         + (l - algebraMap Q5 Ω5 (q : Q5)) * algebraMap Q5 Ω5 (q' : Q5) := by
     rw [PadicInt.coe_mul, map_mul]; ring
   rw [e]; exact Qgy (Qb6 hlc' hli) (Qb6 hlc (Qbz q'))
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
include hd hd1
lemma Qdx {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) :
   ∀ t ≤ N, Ot d t ≤ Qsf (Fe a θ N) := by
 intro t
 induction t using Nat.strong_induction_on with
 | _ t ih =>
   intro htN
   apply Subring.closure_le.mpr
   rintro o ((⟨c, hc, rfl⟩ | ⟨b, rfl⟩) | ⟨s, hs, rfl⟩)
   . refine ⟨Q1 hc, algebraMap Q5 Ω5 (c : Q5), c, by rw [Qed hc, algebraMap_smul],
       by ext x; simp [scal], Qbz c, Qeu _⟩
   . obtain ⟨s, hs⟩ := Qh4 a (-b)
     obtain ⟨hli, hlc⟩ := Qlr s _ hs
     obtain ⟨hf, hev⟩ := Qjx a θ N b
     exact ⟨hf, chi a (-b), 1, hev, by ext x; simp [sig], hli, by simpa using hlc⟩
   ·
     refine Qbp d fun hs1 => ?_
     obtain ⟨hf, l, q, hl, hq, hli, hlc⟩ := ih s hs (by omega) (hd s)
     have hq1 : q = 1 := by
       have := congrFun (hq.symm.trans (hd1 s)) ((0 : Pt2), (0 : Jx)); simpa using this
     subst hq1
     have hθ5 : θ s ^ 5 = l := by
       obtain ⟨ho, hev⟩ := hg.2 s (by omega)
       exact Qx (Qk hd hg) ⟨ho, hev⟩ ⟨hf, hl⟩
     have hθi : IsIntegral Z5 (θ s) := IsIntegral.of_pow (by norm_num : 0 < 5) (by rw [hθ5]; exact hli)
     have hθc : Cong (θ s) 1 := Qkd hθi (by rw [hθ5]; simpa using hlc)
     have hEVT : EV (Qd s (d s)) (Fe a θ N) (θ s) := by
       have := EV_T hd hg (show s < N by omega) hs1
       rwa [Tsh, Qbc d hs1] at this
     obtain ⟨hfT, hevT⟩ := hEVT
     refine ⟨hfT, θ s, 1, hevT, ?_, hθi, by simpa using hθc⟩
     rw [one_smul]; exact Q8 s (hd1 s)
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R Small
lemma Qiy {u : EF} {n : ℕ} (hu : ∀ f, Inv sX f -> (u ^ n) f = f)
   (hfin : Qa ⇑(u ^ n - (1 : EF))) {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} {l : Ω5} (hl : EV u (Fe a θ N) l)
   (hne : Fe a θ N ≠ 0) : l ^ n = 1 := by
 have h1 : EV (u ^ n - 1) (Fe a θ N) (l ^ n - 1) := by
   rw [sub_eq_add_neg, sub_eq_add_neg]
   refine Qpn (Qgx hl n) ?_
   have := Qgw (Fe a θ N)
   obtain ⟨ho, hev⟩ := this
   exact ⟨Qu ho, by rw [Qdw ho, hev, neg_smul]⟩
 have h2 : EV (u ^ n - 1) (Fe a θ N) 0 :=
   ⟨hfin, by rw [Qgc hfin (fun f hf => by rw [LinearMap.sub_apply, hu f hf, Module.End.one_apply,
     sub_self]) (Qcv a θ N), zero_smul]⟩
 exact sub_eq_zero.mp (Qx hne h1 h2)
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R Small
lemma Qf5 {q q' : Z5} (h : q • (fun _ => (1 : Z5) : Fx) = q' • fun _ => 1) : q = q' := by
 have := congrFun h ((0 : Pt2), (0 : Jx)); simpa using this
lemma Qoj : ¬ Sm (1 : Ω5) := by simpa using Qix (m := 1) (by norm_num)
lemma Qlt {x : Ω5} {k : ℕ} (hk : 0 < k) (h : Sm x) : Sm (x ^ k) := by
 obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
 rw [pow_succ']; exact Qb6 h (h.1.pow j)
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
 (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f)
include hd hd1 hdu
lemma Qnw {N : ℕ} (hN1 : d N ≠ 1) {A : ℕ -> EF} (hA : ∀ i, A i ∈ Ot d N) {q : ℕ -> Z5}
   (hq : ∀ i, A i (fun _ => 1) = q i • fun _ => 1)
   (hu1 : (∑ i ∈ Finset.range 5, A i * Tsh d N ^ i) (fun _ => 1) = fun _ => 1)
   {n : ℕ} (hn : 0 < n) (hun : ∀ f, Inv sX f -> ((∑ i ∈ Finset.range 5, A i * Tsh d N ^ i) ^ n) f = f)
   {a : ℤ × ℤ} {θ : ℕ -> Ω5} (hg : Good (d := d) a θ N) :
   ∃ k < 5, ‖q k‖ = 1 ∧ ∀ i < 5, i ≠ k -> EV (A i) (Fe a θ N) 0 ∧ ‖q i‖ < 1 := by
 classical
 set u := ∑ i ∈ Finset.range 5, A i * Tsh d N ^ i with hudef
 have huO : u ∈ Ot d (N + 1) := (Ot d (N + 1)).sum_mem fun i _ =>
   (Ot d (N + 1)).mul_mem (Qq d (Nat.le_succ N) (hA i)) ((Ot d (N + 1)).pow_mem
     (Qd7 hd (Nat.lt_succ_self N)) i)
 have hμ : ∀ i, ∃ μ, EV (A i) (Fe a θ N) μ := fun i => by
   obtain ⟨hf', μ, h'⟩ := eig hd hg (hA i); exact ⟨μ, hf', h'⟩
 choose μ hμ using hμ
 have hμcong : ∀ i, IsIntegral Z5 (μ i) ∧ Cong (μ i) (algebraMap Q5 Ω5 (q i : Q5)) := by
   intro i
   obtain ⟨hf, l, q', hl, hq', hli, hlc⟩ := Qdx hd hd1 hg N le_rfl (hA i)
   have e1 : l = μ i := Qx (Qk hd hg) ⟨hf, hl⟩ (hμ i)
   have e2 : q' = q i := Qf5 (hq'.symm.trans (hq i))
   subst e1 e2; exact ⟨hli, hlc⟩
 obtain ⟨hfN, lN, hlN⟩ := eig hd hg (hd N)
 obtain ⟨e, he, hed⟩ := hdu N
 have hlN0 : lN ≠ 0 := Qf4 hd hg (Qq d (le_refl N) he) hed ⟨hfN, hlN⟩
 obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq lN (by norm_num : 0 < 5)
 have hω0 : ω ≠ 0 := by rintro rfl; apply hlN0; rw [<- hω]; norm_num
 have hlNi : IsIntegral Z5 lN := by
   obtain ⟨hf, l, q', hl, hq', hli, -⟩ := Qdx hd hd1 hg N le_rfl (hd N)
   rwa [Qx (Qk hd hg) ⟨hfN, hlN⟩ ⟨hf, hl⟩]
 have hωi : IsIntegral Z5 ω := IsIntegral.of_pow (by norm_num : 0 < 5) (by rw [hω]; exact hlNi)
 set ζ := zz 1
 have hζ : IsPrimitiveRoot ζ 5 := by simpa using Qbr 1
 set L : ZMod 5 -> Ω5 := fun c => ∑ i ∈ Finset.range 5, μ i * (ω * ζ ^ c.val) ^ i
 have hgc : ∀ c : ZMod 5, Good (d := d) a (Function.update θ N (ω * ζ ^ c.val)) (N + 1) := by
   intro c
   have hζc : (ζ ^ c.val) ^ 5 = 1 := by rw [<- pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
   exact Qck hd hg ⟨hfN, hlN⟩ (by simp only [mul_pow, hζc, mul_one, hω])
     (mul_ne_zero hω0 (pow_ne_zero _ (hζ.ne_zero (by norm_num))))
 have hEVc : ∀ c : ZMod 5, EV u (Fe a (Function.update θ N (ω * ζ ^ c.val)) (N + 1)) (L c) := by
   intro c
   refine Qiv _ fun k _ => Qb9 (Qnt hd (hA k) (hμ k) _) ?_
   have hT := EV_T hd (hgc c) (Nat.lt_succ_self N) hN1
   rw [Function.update_self] at hT
   exact Qgx hT k
 have hfin : Qa ⇑(u ^ n - (1 : EF)) :=
   Qdd hd _ ((Os d).sub_mem ((Os d).pow_mem (Qm d _ huO) n) (Os d).one_mem)
 have hLn : ∀ c, L c ^ n = 1 := fun c =>
   Qiy hun hfin (hEVc c) (Qk hd (hgc c))
 have hLc : ∀ c, Cong (L c) 1 := by
   intro c
   obtain ⟨hf, l, q', hl, hq', -, hlc⟩ := Qdx hd hd1 (hgc c) (N + 1) le_rfl huO
   have e1 : l = L c := Qx (Qk hd (hgc c)) ⟨hf, hl⟩ (hEVc c)
   have e2 : q' = 1 := Qf5 (hq'.symm.trans (by rw [hu1, one_smul]))
   subst e1 e2; simpa using hlc
 have hroot : ∀ c, ∃ s, L c ^ (5 ^ s) = 1 := fun c => Qgd hn (hLn c) (hLc c)
 choose s hs using hroot
 set S := Finset.univ.sup s
 have hLS : ∀ c, L c ^ (5 ^ (S + 1)) = 1 := by
   intro c
   have hsc : s c ≤ S + 1 := le_trans (Finset.le_sup (Finset.mem_univ c)) (Nat.le_succ S)
   obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hsc
   rw [ht, pow_add, pow_mul, hs c, one_pow]
 set aK : (Fin 1 -> ZMod 5) -> Ω5 := fun x => μ (x 0).val * ω ^ (x 0).val
 have hsumK : ∀ b : Fin 1 -> ZMod 5, ∑ x, aK x * K1.ez ζ (K1.dot b x) = L (b 0) := by
   intro b
   rw [<- (Equiv.funUnique (Fin 1) (ZMod 5)).symm.sum_comp]
   set g : ℕ -> Ω5 := fun i => μ i * ω ^ i * ζ ^ ((b 0).val * i)
   have hterm : ∀ c : ZMod 5, aK ((Equiv.funUnique (Fin 1) (ZMod 5)).symm c) *
       K1.ez ζ (K1.dot b ((Equiv.funUnique (Fin 1) (ZMod 5)).symm c)) = g c.val := by
     intro c
     have hc0 : (Equiv.funUnique (Fin 1) (ZMod 5)).symm c 0 = c := by
       have := (Equiv.funUnique (Fin 1) (ZMod 5)).apply_symm_apply c
       rw [Equiv.funUnique_apply] at this
       exact this
     simp only [aK, g, K1.dot, K1.ez, Fin.sum_univ_one, hc0, ZMod.val_mul]
     rw [<- pow_eq_pow_mod _ hζ.pow_eq_one]
   rw [Finset.sum_congr rfl (fun c _ => hterm c), K1.Qnr g]
   refine Finset.sum_congr rfl fun i _ => ?_
   simp only [g, mul_pow, <- pow_mul]; ring
 have hint : ∀ x, IsIntegral Z5 (aK x) := fun x => (hμcong _).1.mul (hωi.pow _)
 obtain ⟨x0, hx0⟩ := K1.Qir (k := S) (d := 1) (m := 5) (dvd_pow_self 5 (by omega)) 1 (by norm_num)
   ζ hζ aK hint (fun b => by rw [hsumK]; exact hLS (b 0))
 set k := (x0 0).val
 have hk5 : k < 5 := ZMod.val_lt _
 have hzero : ∀ i < 5, i ≠ k -> μ i = 0 := by
   intro i hi hik
   have hx : (fun _ => (i : ZMod 5)) ≠ x0 := by
     intro h; apply hik
     have := congrFun h 0
     simp only [k, <- this, ZMod.val_natCast_of_lt hi]
   have := hx0 _ hx
   simp only [aK, ZMod.val_natCast_of_lt hi] at this
   exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hω0)
 have hL0 : L 0 = μ k * ω ^ k := by
   simp only [L, ZMod.val_zero, pow_zero, mul_one]
   rw [Finset.sum_eq_single k (fun i hi hik => by rw [hzero i (Finset.mem_range.mp hi) hik, zero_mul])
     (fun h => absurd (Finset.mem_range.mpr hk5) h)]
 have hμk : ¬ Sm (μ k) := by
   intro h
   have h1 : Sm (L 0) := by rw [hL0]; exact Qb6 h (hωi.pow _)
   have := Qlt (by positivity : 0 < 5 ^ (S + 1)) h1
   rw [hLS 0] at this; exact Qoj this
 refine ⟨k, hk5, ?_, fun i hi hik => ⟨?_, ?_⟩⟩
 . apply le_antisymm (q k).2
   by_contra hlt; push Not at hlt
   apply hμk
   have hsm := (Qeg (q k)).mpr hlt
   have e : μ k = (μ k - algebraMap Q5 Ω5 (q k : Q5)) + algebraMap Q5 Ω5 (q k : Q5) := by ring
   rw [e]; exact Qgy (hμcong k).2 hsm
 . rw [<- hzero i hi hik]; exact hμ i
 . apply (Qeg (q i)).mp
   have := Qiw (hμcong i).2
   rwa [hzero i hi hik, zero_sub, neg_neg] at this
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R Small
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
 (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f)
include hd hd1 hdu
lemma step_mono {N : ℕ} (hN1 : d N ≠ 1) {u : EF} (hu : u ∈ Ot d (N + 1))
   (hu1 : u (fun _ => 1) = fun _ => 1) {n : ℕ} (hn : 0 < n) (hun : ∀ f, Inv sX f -> (u ^ n) f = f) :
   ∃ k < 5, ∃ v ∈ Ot d N, v (fun _ => 1) = (fun _ => 1) ∧ ∀ f, Inv sX f -> u f = (v * Tsh d N ^ k) f := by
 classical
 obtain ⟨A, hA, rfl⟩ := Qhj hd N u hu
 have hq : ∀ i, ∃ q : Z5, A i (fun _ => 1) = q • fun _ => 1 :=
   fun i => Qpf hd hd1 (A i) (Qm d N (hA i))
 choose q hq using hq
 obtain ⟨θ0, hg0⟩ := Qm0 hd hdu (0, 0) N
 obtain ⟨k, hk5, hqk, hothers⟩ := Qnw hd hd1 hdu hN1 hA hq hu1 hn hun hg0
 have hall : ∀ a θ, Good (d := d) a θ N -> ∀ i < 5, i ≠ k -> EV (A i) (Fe a θ N) 0 := by
   intro a θ hg i hi hik
   obtain ⟨k', hk'5, hqk', hoth'⟩ := Qnw hd hd1 hdu hN1 hA hq hu1 hn hun hg
   have hkk : k' = k := by
     by_contra hne
     have := (hothers k' hk'5 hne).2; linarith
   subst hkk
   exact (hoth' i hi hik).1
 have hzero : ∀ i < 5, i ≠ k -> ∀ f, Inv sX f -> A i f = 0 :=
   fun i hi hik => faith hd hdu N (A i) (hA i) (fun a θ hg => hall a θ hg i hi hik)
 have hTinv : ∀ i f, Inv sX f -> Inv sX ((Tsh d N ^ i) f) :=
   fun i f hf => Qfi hd _ ((Os d).pow_mem (Qbf hd N) i) f hf
 have hu_eq : ∀ f, Inv sX f -> (∑ i ∈ Finset.range 5, A i * Tsh d N ^ i) f = (A k * Tsh d N ^ k) f := by
   intro f hf
   rw [LinearMap.sum_apply, Finset.sum_eq_single k]
   . intro i hi hik
     rw [Module.End.mul_apply, hzero i (Finset.mem_range.mp hi) hik _ (hTinv i f hf)]
   . intro h; exact absurd (Finset.mem_range.mpr hk5) h
 have hT1 : ∀ i, (Tsh d N ^ i) (fun _ => 1) = fun _ => 1 := by
   intro i
   induction i with
   | zero => rfl
   | succ i ih => rw [pow_succ, Module.End.mul_apply, Qnq hd1 N, ih]
 refine ⟨k, hk5, A k, hA k, ?_, hu_eq⟩
 have := hu_eq (fun _ => 1) (fun _ _ _ => rfl)
 rw [hu1, Module.End.mul_apply, hT1] at this
 exact this.symm
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R Small
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
abbrev osCR : CommRing (Os d) :=
 { (inferInstance : Ring (Os d)) with mul_comm := fun a b => Subtype.ext (Qn hd _ a.2 _ b.2) }
def EqI (a b : EF) : Prop := ∀ f, Inv sX f -> a f = b f
lemma Qp {a b c : EF} (h1 : EqI a b) (h2 : EqI b c) : EqI a c :=
 fun f hf => (h1 f hf).trans (h2 f hf)
lemma Q7 {a b : EF} (h : a = b) : EqI a b := fun f _ => by rw [h]
include hd in
lemma Qs {a b c : EF} (h : EqI a b) (hc : c ∈ Os d) : EqI (a * c) (b * c) :=
 fun f hf => by simp only [Module.End.mul_apply]; exact h _ (Qfi hd c hc f hf)
lemma Qeh {a b : EF} (h : EqI a b) (c : EF) : EqI (c * a) (c * b) :=
 fun f hf => by simp only [Module.End.mul_apply]; rw [h f hf]
include hd in
lemma Qcl {a b : EF} (ha : a ∈ Os d) (hb : b ∈ Os d) (h : EqI a b) (n : ℕ) :
   EqI (a ^ n) (b ^ n) := by
 induction n with
 | zero => exact Q7 rfl
 | succ n ih =>
   rw [pow_succ, pow_succ]
   exact Qp (Qs hd ih ha) (Qeh h _)
lemma Qc5 (a b : Pt2) : sig a * sig b = sig (a + b) := by
 ext f x; simp only [sig, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 2; abel
lemma Qcg : sig (0 : Pt2) = 1 := by ext f x; simp [sig]
lemma Qg6 (g : Pt2) (j : ℕ) : sig g ^ j = sig (j • g) := by
 induction j with
 | zero => simp [Qcg]
 | succ j ih => rw [pow_succ, ih, Qc5, succ_nsmul]
def HT (N : ℕ) : Prop := ∀ u ∈ Ot d N, u (fun _ => 1) = (fun _ => 1) -> ∀ n, 0 < n →
 EqI (u ^ n) 1 -> ∃ g : Pt2, EqI u (sig g)
def H0 (N : ℕ) : Prop := d N ≠ 1 -> ∀ y ∈ Ot d N, ∀ g : Pt2, ¬ EqI (y ^ 5) (d N * sig g)
variable (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1) (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f)
include hd hd1 hdu
lemma Qsg {N : ℕ} (hH : HT (d := d) N) (h0 : H0 (d := d) N) : HT (d := d) (N + 1) := by
 intro u hu hu1 n hn hun
 by_cases hN1 : d N = 1
 . exact hH u (Qgt hd hN1 hu) hu1 n hn hun
 obtain ⟨k, hk5, v, hv, hv1, hvu⟩ := step_mono hd hd1 hdu hN1 hu hu1 hn hun
 have hO : ∀ {x}, x ∈ Ot d N -> x ∈ Os d := fun hx => Qm d N hx
 have hTO : Tsh d N ∈ Os d := Qbf hd N
 have hT5 : Tsh d N ^ 5 = d N := Qfz hd N
 have huO : u ∈ Os d := Qm d _ hu
 have hvTO : v * Tsh d N ^ k ∈ Os d := (Os d).mul_mem (hO hv) ((Os d).pow_mem hTO k)
 have hvTn : EqI ((v * Tsh d N ^ k) ^ n) 1 :=
   Qp (Qcl hd hvTO huO (fun f hf => (hvu f hf).symm) n) hun
 by_cases hk0 : k = 0
 . subst hk0
   have hvn : EqI (v ^ n) 1 := by simpa using hvTn
   obtain ⟨g, hg⟩ := hH v hv hv1 n hn hvn
   exact ⟨g, Qp (fun f hf => by rw [hvu f hf]; simp) hg⟩
 . exfalso
   letI := osCR hd
   set V : Os d := ⟨v, hO hv⟩
   set T : Os d := ⟨Tsh d N, hTO⟩
   set D : Os d := ⟨d N, hO (hd N)⟩
   have hTD : T ^ 5 = D := Subtype.ext (by simp [T, D, hT5])
   have hw_eq : ((V * T ^ k) ^ (5 * n) : Os d) = (V ^ 5 * D ^ k) ^ n := by
     rw [<- hTD]; ring
   have hwO : v ^ 5 * d N ^ k ∈ Ot d N := (Ot d N).mul_mem ((Ot d N).pow_mem hv 5) ((Ot d N).pow_mem (hd N) k)
   have hwn : EqI ((v ^ 5 * d N ^ k) ^ n) 1 := by
     have e := congrArg Subtype.val hw_eq
     simp only [V, T, D, SubmonoidClass.coe_pow, MulMemClass.coe_mul] at e
     rw [<- e, pow_mul']
     have := Qcl hd ((Os d).pow_mem hvTO n) (Os d).one_mem hvTn 5
     simpa using this
   have hw1 : (v ^ 5 * d N ^ k) (fun _ => 1) = fun _ => 1 := by
     have hpow : ∀ (x : EF), x (fun _ => 1) = (fun _ => 1) -> ∀ m, (x ^ m) (fun _ => 1) = fun _ => 1 := by
       intro x hx m; induction m with
       | zero => rfl
       | succ m ih => rw [pow_succ, Module.End.mul_apply, hx, ih]
     rw [Module.End.mul_apply, hpow _ (hd1 N), hpow _ hv1]
   obtain ⟨g, hg⟩ := hH _ hwO hw1 n hn hwn
   obtain ⟨e, he, hed⟩ := hdu N
   set vinv := v ^ 4 * d N ^ k * sig (-g)
   have hvinvO : vinv ∈ Ot d N := (Ot d N).mul_mem ((Ot d N).mul_mem ((Ot d N).pow_mem hv 4)
     ((Ot d N).pow_mem (hd N) k)) (Qio hd N _)
   have hvv : EqI (v * vinv) 1 := by
     have e1 : v * vinv = (v ^ 5 * d N ^ k) * sig (-g) := by
       have := congrArg Subtype.val (show V * (V ^ 4 * D ^ k * ⟨sig (-g), Ql hd _⟩) =
         (V ^ 5 * D ^ k) * ⟨sig (-g), Ql hd _⟩ by ring)
       simpa [V, D, vinv] using this
     rw [e1]
     refine Qp (Qs hd hg (Ql hd _)) (Q7 ?_)
     rw [Qc5, add_neg_cancel, Qcg]
   obtain ⟨j, m, hjm⟩ : ∃ j m : ℕ, k * j = 1 + 5 * m := by
     interval_cases k
     . exact absurd rfl hk0
     . exact ⟨1, 0, rfl⟩
     . exact ⟨3, 1, rfl⟩
     . exact ⟨2, 1, rfl⟩
     . exact ⟨4, 3, rfl⟩
   set y := vinv ^ j * e ^ m
   have hyO : y ∈ Ot d N := (Ot d N).mul_mem ((Ot d N).pow_mem hvinvO j) ((Ot d N).pow_mem he m)
   apply h0 hN1 y hyO (-(j • g))
   set VI : Os d := ⟨vinv, hO hvinvO⟩
   set Ee : Os d := ⟨e, hO he⟩
   have hid : ((VI ^ j * Ee ^ m) ^ 5 * (V ^ 5 * D ^ k) ^ j : Os d)
       = (V * VI) ^ (5 * j) * ((Ee * D) ^ (5 * m) * D) := by
     have : (V ^ 5 * D ^ k) ^ j = V ^ (5 * j) * D ^ (1 + 5 * m) := by rw [<- hjm]; ring
     rw [this]; ring
   have hidE : (y ^ 5 * (v ^ 5 * d N ^ k) ^ j : EF)
       = (v * vinv) ^ (5 * j) * ((e * d N) ^ (5 * m) * d N) := by
     have := congrArg Subtype.val hid
     simpa [VI, Ee, V, D, y] using this
   have hedp : EqI ((e * d N) ^ (5 * m)) 1 := by
     have := Qcl hd ((Os d).mul_mem (hO he) (hO (hd N))) (Os d).one_mem
       (fun f hf => by rw [hed f hf]; rfl) (5 * m)
     simpa using this
   have hwj : EqI ((v ^ 5 * d N ^ k) ^ j) (sig (j • g)) := by
     rw [<- Qg6]; exact Qcl hd (hO hwO) (Ql hd _) hg j
   have hvvp : EqI ((v * vinv) ^ (5 * j)) 1 := by
     have := Qcl hd ((Os d).mul_mem (hO hv) (hO hvinvO)) (Os d).one_mem hvv (5 * j)
     simpa using this
   have h1 : EqI (y ^ 5 * sig (j • g)) (d N) := by
     have a1 : EqI (y ^ 5 * sig (j • g)) (y ^ 5 * (v ^ 5 * d N ^ k) ^ j) :=
       Qeh (fun f hf => (hwj f hf).symm) _
     refine Qp a1 (Qp (Q7 hidE) ?_)
     have hZ : (e * d N) ^ (5 * m) * d N ∈ Os d :=
       (Os d).mul_mem ((Os d).pow_mem ((Os d).mul_mem (hO he) (hO (hd N))) _) (hO (hd N))
     have b1 := Qs hd hvvp hZ
     have b2 := Qs hd hedp (hO (hd N))
     rw [one_mul] at b1 b2
     exact Qp b1 b2
   have h2 := Qs hd h1 (Ql hd (-(j • g)))
   rw [mul_assoc, Qc5, add_neg_cancel, Qcg, mul_one] at h2
   exact h2
end Chars
namespace Chars
open BL TemplateF FinalX CC S2R Small
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
 (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1) (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f)
include hd hd1
lemma Qsh : HT (d := d) 0 := by
 classical
 intro u hu hu1 n hn hun
 obtain ⟨K, A, hAΛ, hrep, hev⟩ := Qlp hd hu
 haveI : NeZero (5 ^ K) := ⟨by positivity⟩
 have huO : u ∈ Os d := Qm d 0 hu
 have hfin : Qa ⇑(u ^ n - (1 : EF)) :=
   Qdd hd _ ((Os d).sub_mem ((Os d).pow_mem huO n) (Os d).one_mem)
 set L : (Fin 2 -> ZMod (5 ^ K)) -> Ω5 :=
   fun b => ∑ x, algebraMap Q5 Ω5 (A x : Q5) * K1.ez (zz K) (K1.dot b x)
 have hg0 : ∀ b : Fin 2 -> ZMod (5 ^ K), Good (d := d) (-bvec b) (fun _ => 1) 0 := fun b => good_zero hd _ _
 have hLn : ∀ b, L b ^ n = 1 := fun b =>
   Qiy hun hfin (hev _ b) (Qk hd (hg0 b))
 have hLc : ∀ b, Cong (L b) 1 := by
   intro b
   obtain ⟨hf, l, q', hl, hq', -, hlc⟩ := Qdx hd hd1 (hg0 b) 0 le_rfl hu
   have e1 : l = L b := Qx (Qk hd (hg0 b)) ⟨hf, hl⟩ (hev _ b)
   have e2 : q' = 1 := Qf5 (hq'.symm.trans (by rw [hu1, one_smul]))
   subst e1 e2; simpa using hlc
 have hroot : ∀ b, ∃ s, L b ^ (5 ^ s) = 1 := fun b => Qgd hn (hLn b) (hLc b)
 choose s hs using hroot
 set S := Finset.univ.sup s
 have hLS : ∀ b, L b ^ (5 ^ (S + K + 1)) = 1 := by
   intro b
   have hsb : s b ≤ S + K + 1 := by
     have := Finset.le_sup (f := s) (Finset.mem_univ b); omega
   obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hsb
   rw [ht, pow_add, pow_mul, hs b, one_pow]
 obtain ⟨x0, hx0⟩ := K1.Qir (k := S + K) (d := 2) (m := 5 ^ K)
   (pow_dvd_pow 5 (by omega)) K rfl (zz K) (Qbr K)
   (fun x => algebraMap Q5 Ω5 (A x : Q5)) (fun x => Qbz (A x)) hLS
 have hA0 : ∀ x, x ≠ x0 -> A x = 0 := by
   intro x hx
   have := hx0 x hx
   rw [map_eq_zero_iff _ (algebraMap Q5 Ω5).injective] at this
   exact Subtype.ext (by simpa using this)
 have hu_eq : EqI u (A x0 • sig (ptK K x0)) := by
   intro f hf
   rw [hrep f hf, Finset.sum_eq_single x0 (fun x _ hx => by rw [hA0 x hx, zero_smul])
     (fun h => absurd (Finset.mem_univ x0) h)]
   rfl
 have hA1 : A x0 = 1 := by
   have h := hu_eq (fun _ => 1) (fun _ _ _ => rfl)
   rw [hu1] at h
   have := congrFun h ((0 : Pt2), (0 : Jx))
   simp [sig] at this
   exact this.symm
 refine ⟨ptK K x0, ?_⟩
 intro f hf
 rw [hu_eq f hf, hA1, one_smul]
include hdu in
lemma Qtr (h0 : ∀ N, H0 (d := d) N) : ∀ N, HT (d := d) N := by
 intro N
 induction N with
 | zero => exact Qsh hd hd1
 | succ N ih => exact Qsg hd hd1 hdu ih (h0 N)
omit hd1 in
lemma Qev {o : EF} (ho : o ∈ Os d) : ∃ t, o ∈ Ot d t := by
 induction ho using Subring.closure_induction with
 | mem o ho =>
   rcases ho with (h | h) | ⟨s, rfl⟩
   . exact ⟨0, Subring.subset_closure (Or.inl (Or.inl h))⟩
   . exact ⟨0, Subring.subset_closure (Or.inl (Or.inr h))⟩
   . exact ⟨s + 1, Subring.subset_closure (Or.inr ⟨s, Nat.lt_succ_self s, rfl⟩)⟩
 | zero => exact ⟨0, (Ot d 0).zero_mem⟩
 | one => exact ⟨0, (Ot d 0).one_mem⟩
 | add a b _ _ ha hb =>
   obtain ⟨t, ht⟩ := ha; obtain ⟨t', ht'⟩ := hb
   exact ⟨max t t', (Ot d _).add_mem (Qq d (le_max_left _ _) ht) (Qq d (le_max_right _ _) ht')⟩
 | mul a b _ _ ha hb =>
   obtain ⟨t, ht⟩ := ha; obtain ⟨t', ht'⟩ := hb
   exact ⟨max t t', (Ot d _).mul_mem (Qq d (le_max_left _ _) ht) (Qq d (le_max_right _ _) ht')⟩
 | neg a _ ha => obtain ⟨t, ht⟩ := ha; exact ⟨t, (Ot d t).neg_mem ht⟩
include hdu in
lemma H_S2 (h0 : ∀ N, H0 (d := d) N) {u : EF} (hu : u ∈ Os d)
   (hu1 : u (fun _ => 1) = fun _ => 1) {n : ℕ} (hn : 0 < n) (hun : EqI (u ^ n) 1) :
   ∃ g : Pt2, EqI u (sig g) := by
 obtain ⟨t, ht⟩ := Qev hd hu
 exact Qtr hd hd1 hdu h0 t u ht hu1 n hn hun
end Chars
namespace Avg
open Template TemplateF TemplateM FinalX CC S2R Chars
def gsum (ℓ : ℕ) (f : Fn) : Z5 := ∑ x : Fin 2 -> ZMod (5 ^ ℓ), f (ptK ℓ x)
def avgAt (ℓ : ℕ) (f : Fn) : Q5 := ((25 : Q5) ^ ℓ)⁻¹ * (gsum ℓ f : Q5)
lemma Qlu (ℓ : ℕ) (f g : Fn) : gsum ℓ (f + g) = gsum ℓ f + gsum ℓ g := by
 simp [gsum, Finset.sum_add_distrib]
lemma Qq5 (ℓ : ℕ) (f : Fn) : gsum ℓ (-f) = -gsum ℓ f := by
 simp [gsum]
lemma Qlv (ℓ : ℕ) (f g : Fn) : gsum ℓ (f - g) = gsum ℓ f - gsum ℓ g := by
 simp [gsum, Finset.sum_sub_distrib]
lemma Qke (ℓ : ℕ) (c : Z5) (f : Fn) : gsum ℓ (c • f) = c * gsum ℓ f := by
 simp [gsum, Finset.mul_sum]
lemma Qkf (ℓ : ℕ) : Fintype.card (Fin 2 -> ZMod (5 ^ ℓ)) = 25 ^ ℓ := by
 rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, <- pow_mul, mul_comm, pow_mul]; norm_num
lemma Qiz (ℓ : ℕ) (c : Z5) : gsum ℓ (fun _ => c) = 25 ^ ℓ * c := by
 simp only [gsum, Finset.sum_const, Finset.card_univ, Qkf, nsmul_eq_mul]; push_cast; ring
lemma Qgz (ℓ : ℕ) (f g : Fn) : avgAt ℓ (f + g) = avgAt ℓ f + avgAt ℓ g := by
 simp only [avgAt, Qlu, PadicInt.coe_add]; ring
lemma Qpp (ℓ : ℕ) (f g : Fn) : avgAt ℓ (f - g) = avgAt ℓ f - avgAt ℓ g := by
 simp only [avgAt, Qlv, PadicInt.coe_sub]; ring
lemma Qok (ℓ : ℕ) (c : Z5) (f : Fn) : avgAt ℓ (c • f) = (c : Q5) * avgAt ℓ f := by
 simp only [avgAt, Qke, PadicInt.coe_mul]; ring
lemma Qhl (ℓ : ℕ) (c : Z5) : avgAt ℓ (fun _ => c) = c := by
 simp only [avgAt, Qiz, PadicInt.coe_mul, PadicInt.coe_pow]
 have h : ((25 : Z5) : Q5) = 25 := by
   have : ((25 : ℕ) : Z5) = 25 := by norm_num
   rw [<- this, PadicInt.coe_natCast]; norm_num
 rw [h, <- mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
lemma Qbh (ℓ : ℕ) (x : Fin 2 -> ZMod (5 ^ ℓ)) (i : Fin 2) :
   coord i (ptK ℓ x) = ((x i).val : ℚ) / 5 ^ ℓ := by
 fin_cases i <;> simp [coord, ptK]
lemma Qm1 (ℓ : ℕ) (x y : Fin 2 -> ZMod (5 ^ ℓ)) :
   ptK ℓ x - ptK ℓ y - ptK ℓ (x - y) ∈ Gen.Lat := by
 rw [Q6]
 intro i
 have hz : ((((x i).val : ℤ) - (y i).val - ((x - y) i).val : ℤ) : ZMod (5 ^ ℓ)) = 0 := by
   push_cast
   simp only [ZMod.natCast_val, ZMod.cast_id', id, Pi.sub_apply]; ring
 obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
 refine ⟨t, ?_⟩
 rw [Qz, Qz, Qbh, Qbh, Qbh]
 have h5 : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
 field_simp
 have := congrArg (fun z : ℤ => (z : ℚ)) ht
 push_cast at this
 linear_combination this
lemma Qhm (ℓ : ℕ) {f : Fn} (hf : ∀ p l, l ∈ Gen.Lat -> f (p + l) = f p) {a : Pt2}
   (ha : ∀ i, Lev ℓ (coord i a)) : gsum ℓ (Qe a f) = gsum ℓ f := by
 set c := cls ℓ a
 have hpt : ∀ x, Qe a f (ptK ℓ x) = f (ptK ℓ (x - c)) := by
   intro x
   simp only [Qe, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
   have hl : (ptK ℓ x - a) - ptK ℓ (x - c) ∈ Gen.Lat := by
     have h1 := Qm1 ℓ x c
     have h2 := Qc9 ha
     have e : (ptK ℓ x - a) - ptK ℓ (x - c) = (ptK ℓ x - ptK ℓ c - ptK ℓ (x - c)) - (a - ptK ℓ c) := by abel
     rw [e]; exact Gen.Lat.sub_mem h1 h2
   have := hf (ptK ℓ (x - c)) _ hl
   rw [add_sub_cancel] at this
   exact this
 simp only [gsum, hpt]
 exact Fintype.sum_equiv (Equiv.subRight c) _ _ (fun x => rfl)
lemma Qlw (ℓ : ℕ) {f : Fn} (hf : ∀ p l, l ∈ Gen.Lat -> f (p + l) = f p) {a : Pt2}
   (ha : ∀ i, Lev ℓ (coord i a)) : avgAt ℓ (Qe a f) = avgAt ℓ f := by
 simp only [avgAt, Qhm ℓ hf ha]
def Step (ℓ : ℕ) (f : Fn) : Prop :=
 ∀ p q : Pt2, (∀ i, Int.ModEq ((5 : ℤ) ^ ℓ) ⌊(5 : ℚ) ^ ℓ * coord i p⌋ ⌊(5 : ℚ) ^ ℓ * coord i q⌋) -> f p = f q
lemma step_mono {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') {f : Fn} (hf : Step ℓ f) : Step ℓ' f := by
 intro p q hpq
 apply hf
 intro i
 rw [Qbk h, Qbk h]
 have hd := (Int.modEq_iff_dvd.mp (hpq i))
 obtain ⟨t, ht⟩ := hd
 rw [Int.modEq_iff_dvd]
 refine ⟨t, ?_⟩
 have e : ⌊(5 : ℚ) ^ ℓ' * coord i q⌋ = ⌊(5 : ℚ) ^ ℓ' * coord i p⌋ + ((5 ^ (ℓ' - ℓ) : ℕ) : ℤ) * ((5 : ℤ) ^ ℓ * t) := by
   rw [<- sub_eq_iff_eq_add', ht]
   push_cast
   rw [<- mul_assoc, <- pow_add, Nat.sub_add_cancel h]
 rw [e, Int.add_mul_ediv_left _ _ (by positivity)]
 ring
lemma Qlx {ℓ : ℕ} {f g : Fn} (hf : Step ℓ f) (hg : Step ℓ g) : Step ℓ (f + g) := by
 intro p q h; simp only [Pi.add_apply, hf p q h, hg p q h]
lemma Qq6 {ℓ : ℕ} {f : Fn} (hf : Step ℓ f) : Step ℓ (-f) := by
 intro p q h; simp only [Pi.neg_apply, hf p q h]
lemma Qkg {ℓ : ℕ} (c : Z5) {f : Fn} (hf : Step ℓ f) : Step ℓ (c • f) := by
 intro p q h; simp only [Pi.smul_apply, hf p q h]
lemma Qi0 (ℓ : ℕ) (c : Z5) : Step ℓ (fun _ => c) := fun _ _ _ => rfl
lemma Qq7 {ℓ : ℕ} {f : Fn} (hf : Step ℓ f) : ∀ p l, l ∈ Gen.Lat -> f (p + l) = f p := by
 intro p l hl
 apply hf
 intro i
 obtain ⟨n, hn⟩ := Q6.mp hl i
 have e : (5 : ℚ) ^ ℓ * coord i (p + l) = (5 : ℚ) ^ ℓ * coord i p + (((5 : ℤ) ^ ℓ * n : ℤ) : ℚ) := by
   have : coord i (p + l) = coord i p + coord i l := by fin_cases i <;> simp [coord]
   rw [this, hn]; push_cast; ring
 rw [e, Int.floor_add_intCast]
 exact (Int.modEq_iff_dvd.mpr ⟨-n, by ring⟩)
lemma Qpq {ℓ k : ℕ} (x : Fin 2 -> ZMod (5 ^ (ℓ + k))) (i : Fin 2) :
   ⌊(5 : ℚ) ^ ℓ * coord i (ptK (ℓ + k) x)⌋ = (((x i).val / 5 ^ k : ℕ) : ℤ) := by
 rw [Qbh]
 have e : (5 : ℚ) ^ ℓ * (((x i).val : ℚ) / 5 ^ (ℓ + k)) = ((x i).val : ℚ) / ((5 ^ k : ℕ) : ℚ) := by
   have h5 : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
   have h5' : (5 : ℚ) ^ k ≠ 0 := by positivity
   push_cast; rw [pow_add (5 : ℚ)]; field_simp
 rw [e, Int.floor_div_natCast, Int.floor_natCast]
 push_cast; rfl
lemma Qi1 {ℓ : ℕ} (y : Fin 2 -> ZMod (5 ^ ℓ)) (i : Fin 2) :
   ⌊(5 : ℚ) ^ ℓ * coord i (ptK ℓ y)⌋ = ((y i).val : ℤ) := by
 rw [Qbh]
 have h5 : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
 rw [mul_div_cancel₀ _ h5, Int.floor_natCast]
lemma Qkt {R : Type*} [AddCommMonoid R] (G : ℕ -> R) (q : ℕ) (hq : 0 < q) :
   ∀ m, ∑ n ∈ Finset.range (q * m), G (n / q) = q • ∑ n ∈ Finset.range m, G n := by
 intro m
 induction m with
 | zero => simp
 | succ m ih =>
   rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ, smul_add]
   congr 1
   rw [Finset.sum_congr rfl (fun r hr => by
     rw [show (q * m + r) / q = m by
       rw [Nat.add_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (Finset.mem_range.mp hr), zero_add]])]
   simp
lemma Qg0 {R : Type*} [AddCommMonoid R] {M : ℕ} [NeZero M] (G : ℕ -> R) :
   ∑ x : ZMod M, G x.val = ∑ n ∈ Finset.range M, G n := by
 refine Finset.sum_nbij (fun x => x.val) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
   (fun a _ b _ h => ZMod.val_injective M h) ?_ (fun _ _ => rfl)
 intro n hn
 exact ⟨(n : ZMod M), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.mp hn)⟩
lemma Qg1 {R : Type*} [AddCommMonoid R] (ℓ k : ℕ) (G : ℕ -> R) :
   ∑ x : ZMod (5 ^ (ℓ + k)), G (x.val / 5 ^ k) = 5 ^ k • ∑ y : ZMod (5 ^ ℓ), G y.val := by
 rw [Qg0 (fun n => G (n / 5 ^ k)), Qg0 G, pow_add, mul_comm]
 exact Qkt G (5 ^ k) (by positivity) (5 ^ ℓ)
lemma Qi2 {R : Type*} [AddCommMonoid R] {A : Type*} [Fintype A] (H : (Fin 2 -> A) -> R) :
   ∑ x : Fin 2 -> A, H x = ∑ a : A, ∑ b : A, H ![a, b] := by
 rw [<- Finset.sum_product']
 refine Fintype.sum_equiv (piFinTwoEquiv fun _ => A) _ _ (fun x => ?_)
 simp only [piFinTwoEquiv_apply]
 congr 1
 funext i; fin_cases i <;> rfl
lemma Qm2 {ℓ : ℕ} {f : Fn} (hf : Step ℓ f) (k : ℕ) : gsum (ℓ + k) f = 25 ^ k * gsum ℓ f := by
 have hval : ∀ x : Fin 2 -> ZMod (5 ^ (ℓ + k)),
     f (ptK (ℓ + k) x) = f (ptK ℓ ![(((x 0).val / 5 ^ k : ℕ) : ZMod (5 ^ ℓ)), (((x 1).val / 5 ^ k : ℕ) : ZMod (5 ^ ℓ))]) := by
   intro x
   apply hf
   intro i
   rw [Qpq (k := k) x i]
   have hlt : ∀ j : Fin 2, (x j).val / 5 ^ k < 5 ^ ℓ := fun j => by
     rw [Nat.div_lt_iff_lt_mul (by positivity), <- pow_add]; exact ZMod.val_lt _
   have h2 : ⌊(5 : ℚ) ^ ℓ * coord i (ptK ℓ ![(((x 0).val / 5 ^ k : ℕ) : ZMod (5 ^ ℓ)),
       (((x 1).val / 5 ^ k : ℕ) : ZMod (5 ^ ℓ))])⌋ = (((x i).val / 5 ^ k : ℕ) : ℤ) := by
     rw [Qi1]
     fin_cases i
     . simp [ZMod.val_cast_of_lt (hlt 0)]
     . simp [ZMod.val_cast_of_lt (hlt 1)]
   rw [h2]
 simp only [gsum, hval]
 rw [Qi2, Qi2]
 simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
 have inner : ∀ a : ZMod (5 ^ (ℓ + k)), ∑ b : ZMod (5 ^ (ℓ + k)),
     f (ptK ℓ ![(((a.val / 5 ^ k : ℕ)) : ZMod (5 ^ ℓ)), ((b.val / 5 ^ k : ℕ) : ZMod (5 ^ ℓ))])
     = 5 ^ k • ∑ b' : ZMod (5 ^ ℓ), f (ptK ℓ ![(((a.val / 5 ^ k : ℕ)) : ZMod (5 ^ ℓ)), ((b'.val : ℕ) : ZMod (5 ^ ℓ))]) :=
   fun a => Qg1 ℓ k (fun n => f (ptK ℓ ![(((a.val / 5 ^ k : ℕ)) : ZMod (5 ^ ℓ)), ((n : ℕ) : ZMod (5 ^ ℓ))]))
 simp only [inner]
 rw [<- Finset.smul_sum]
 rw [Qg1 ℓ k (fun n => ∑ b' : ZMod (5 ^ ℓ), f (ptK ℓ ![((n : ℕ) : ZMod (5 ^ ℓ)), ((b'.val : ℕ) : ZMod (5 ^ ℓ))]))]
 simp only [ZMod.natCast_val, ZMod.cast_id', id, smul_smul, nsmul_eq_mul]
 push_cast
 rw [<- mul_assoc, <- mul_pow]; norm_num
lemma Qly {ℓ : ℕ} {f : Fn} (hf : Step ℓ f) {ℓ' : ℕ} (h : ℓ ≤ ℓ') : avgAt ℓ' f = avgAt ℓ f := by
 obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
 simp only [avgAt, Qm2 hf k, PadicInt.coe_mul, PadicInt.coe_pow, pow_add, mul_inv]
 have h25 : ((25 : Z5) : Q5) = 25 := by
   have : ((25 : ℕ) : Z5) = 25 := by norm_num
   rw [<- this, PadicInt.coe_natCast]; norm_num
 rw [h25]
 field_simp
lemma Qf6 (a : Pt2) : ∃ k, ∀ i, Lev k (coord i a) := by
 obtain ⟨L, hL⟩ := Qct {a}
 exact ⟨L, hL a (Finset.mem_singleton_self a)⟩
lemma Qi3 {L ℓ : ℕ} (hℓ : ℓ ≤ L) {a : ℚ} (ha : Lev L a) {x y : ℚ}
   (h : Int.ModEq ((5 : ℤ) ^ L) ⌊(5 : ℚ) ^ L * x⌋ ⌊(5 : ℚ) ^ L * y⌋) :
   Int.ModEq ((5 : ℤ) ^ ℓ) ⌊(5 : ℚ) ^ ℓ * (x - a)⌋ ⌊(5 : ℚ) ^ ℓ * (y - a)⌋ := by
 obtain ⟨A, hA⟩ := ha
 have e : ∀ z : ℚ, ⌊(5 : ℚ) ^ ℓ * (z - a)⌋ = (⌊(5 : ℚ) ^ L * z⌋ - A) / (5 ^ (L - ℓ) : ℕ) := by
   intro z
   rw [Qbk hℓ, mul_sub, hA, Int.floor_sub_intCast]
 rw [e, e]
 obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
 rw [Int.modEq_iff_dvd]
 refine ⟨t, ?_⟩
 have e2 : ⌊(5 : ℚ) ^ L * y⌋ - A = (⌊(5 : ℚ) ^ L * x⌋ - A) + ((5 ^ (L - ℓ) : ℕ) : ℤ) * ((5 : ℤ) ^ ℓ * t) := by
   have : ⌊(5 : ℚ) ^ L * y⌋ = ⌊(5 : ℚ) ^ L * x⌋ + (5 : ℤ) ^ L * t := by rw [<- ht]; ring
   rw [this]; push_cast
   rw [<- mul_assoc, <- pow_add, Nat.sub_add_cancel hℓ]; ring
 rw [e2, Int.add_mul_ediv_left _ _ (by positivity)]
 ring
lemma Qlz {ℓ : ℕ} {G : ℤ -> Z5} (hG : ∀ j, G (j + 5 ^ ℓ) = G j) :
   ∀ t j : ℤ, G (j + 5 ^ ℓ * t) = G j := by
 have hnat : ∀ n : ℕ, ∀ j, G (j + 5 ^ ℓ * n) = G j := by
   intro n
   induction n with
   | zero => intro j; simp
   | succ n ih => intro j; push_cast; rw [mul_add, mul_one, <- add_assoc, hG, ih]
 intro t j
 rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
 . exact hnat n j
 . have := hnat n (j + 5 ^ ℓ * -(n : ℤ))
   rw [show j + 5 ^ ℓ * -(n : ℤ) + 5 ^ ℓ * (n : ℤ) = j by ring] at this
   exact this.symm
lemma Qfk {ℓ : ℕ} {G : ℤ -> Z5} (hG : ∀ j, G (j + 5 ^ ℓ) = G j) {A B : ℤ}
   (h : Int.ModEq ((5 : ℤ) ^ ℓ) A B) : G A = G B := by
 obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
 rw [show B = A + 5 ^ ℓ * t by rw [<- ht]; ring, Qlz hG]
lemma Qts {g : Fn} (hg : g ∈ L Coef.Lam) : ∃ ℓ, Step ℓ g := by
 obtain ⟨ℓ, G₁, G₂, h1, h2, hgx⟩ := hg
 refine ⟨ℓ, fun p q hpq => ?_⟩
 rw [hgx, hgx, Qfk h1.1 (hpq 0), Qfk h2.1 (hpq 1)]
lemma Qol {g : Fn} (hg : g ∈ Const) : Step 0 g := by
 obtain ⟨c, -, rfl⟩ := hg; exact Qi0 0 c
lemma Qpr (ℓ : ℕ) (a : Pt2) : ∃ L, Step L (cell ℓ a) := by
 obtain ⟨k, hk⟩ := Qf6 a
 refine ⟨max ℓ k, fun p q hpq => ?_⟩
 have h : ∀ i, Int.ModEq ((5 : ℤ) ^ ℓ) ⌊(5 : ℚ) ^ ℓ * coord i (p - a)⌋ ⌊(5 : ℚ) ^ ℓ * coord i (q - a)⌋ := by
   intro i
   rw [Qz, Qz]
   exact Qi3 (le_max_left _ _) (Qi (hk i) (le_max_right _ _)) (hpq i)
 have hiff : ∀ i, ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * coord i (p - a)⌋) ↔ ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * coord i (q - a)⌋) := by
   intro i
   rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, h i]
 simp only [cell]
 exact if_congr (and_congr (hiff 0) (hiff 1)) rfl rfl
lemma Qei {f : Fn} (hf : f ∈ ZTL) : ∃ ℓ, Step ℓ f := by
 induction hf using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨c, -, z, hz, rfl⟩ := hg
   rcases hz with hz | ⟨ℓ, a, rfl⟩
   . obtain ⟨l, hl, c', hc', rfl⟩ := AddSubgroup.mem_sup.mp hz
     obtain ⟨ℓ, hs⟩ := Qts hl
     exact ⟨ℓ, Qkg c (Qlx hs (step_mono (Nat.zero_le ℓ) (Qol hc')))⟩
   . obtain ⟨L, hL⟩ := Qpr ℓ a
     exact ⟨L, Qkg c hL⟩
 | zero => exact ⟨0, Qi0 0 0⟩
 | add f g _ _ hf hg =>
   obtain ⟨ℓ, h1⟩ := hf; obtain ⟨ℓ', h2⟩ := hg
   exact ⟨max ℓ ℓ', Qlx (step_mono (le_max_left _ _) h1) (step_mono (le_max_right _ _) h2)⟩
 | neg f _ hf => obtain ⟨ℓ, h⟩ := hf; exact ⟨ℓ, Qq6 h⟩
def LQ (μ : Z5) : Prop := ∃ k : ℕ, (3 : Z5) ^ k * μ ∈ Coef.Lam
lemma Qdf {μ : Z5} (h : μ ∈ Coef.Lam) : LQ μ := ⟨0, by simpa using h⟩
lemma Ql0 {a b : Z5} (ha : LQ a) (hb : LQ b) : LQ (a + b) := by
 obtain ⟨k, hk⟩ := ha; obtain ⟨k', hk'⟩ := hb
 refine ⟨k + k', ?_⟩
 have e : (3 : Z5) ^ (k + k') * (a + b) = 3 ^ k' * (3 ^ k * a) + 3 ^ k * (3 ^ k' * b) := by ring
 rw [e]
 exact Coef.Lam.add_mem (Coef.Lam.mul_mem (Coef.Lam.pow_mem (Coef.Qdt 3) _) hk)
   (Coef.Lam.mul_mem (Coef.Lam.pow_mem (Coef.Qdt 3) _) hk')
lemma Qi4 {c μ : Z5} (hc : c ∈ Coef.Lam) (h : LQ μ) : LQ (c * μ) := by
 obtain ⟨k, hk⟩ := h
 exact ⟨k, by rw [mul_left_comm]; exact Coef.Lam.mul_mem hc hk⟩
lemma Qtt {μ : Z5} (h : LQ μ) : LQ (-μ) := by
 have := Qi4 (Coef.Lam.neg_mem Coef.Lam.one_mem) h
 simpa using this
lemma Qtu {c : Z5} (hc : IsRat c) : LQ c := by
 obtain ⟨r, hr⟩ := hc
 set β := r.den.factorization 3
 set b' := r.den / 3 ^ β
 have hden : 3 ^ β * b' = r.den := Nat.ordProj_mul_ordCompl_eq_self r.den 3
 have hb' : ¬ 3 ∣ b' := Nat.not_dvd_ordCompl Nat.prime_three r.den_ne_zero
 refine ⟨β, b', hb', ?_⟩
 have e : ((b' : ℕ) : Q5) * (((3 : Z5) ^ β * c : Z5) : Q5) = ((r.num : ℤ) : Q5) := by
   simp only [PadicInt.coe_mul, PadicInt.coe_pow, hr]
   have h3 : ((3 : Z5) : Q5) = 3 := by
     have : ((3 : ℕ) : Z5) = 3 := by norm_num
     rw [<- this, PadicInt.coe_natCast]; norm_num
   rw [h3, <- mul_assoc, mul_comm ((b' : ℕ) : Q5)]
   have h1 : (3 : Q5) ^ β * ((b' : ℕ) : Q5) = ((r.den : ℕ) : Q5) := by
     rw [<- hden]; push_cast; ring
   rw [h1]
   have h2 : ((r.den : ℚ) * r : ℚ) = (r.num : ℚ) := Rat.den_mul_eq_num r
   have h3' := congrArg (fun t : ℚ => (t : Q5)) h2
   push_cast at h3'
   exact h3'
 rw [e]; exact isIntegral_algebraMap
lemma Qtv {f : Fn} (hf : f ∈ ZTL) (p : Pt2) : LQ (f p) := by
 induction hf using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨c, hc, z, hz, rfl⟩ := hg
   simp only [Pi.smul_apply, smul_eq_mul]
   apply Qi4 hc
   rcases hz with hz | ⟨ℓ, a, rfl⟩
   . obtain ⟨l, hl, c', hc', rfl⟩ := AddSubgroup.mem_sup.mp hz
     obtain ⟨ℓ, G₁, G₂, h1, h2, hgx⟩ := hl
     obtain ⟨c'', hrat, rfl⟩ := hc'
     simp only [Pi.add_apply, hgx]
     exact Ql0 (Qdf (Coef.Lam.add_mem (h1.2 _) (h2.2 _))) (Qtu hrat)
   . rcases Qfx ℓ a p with h | h <;> rw [h]
     . exact Qdf Coef.Lam.zero_mem
     . exact Qdf Coef.Lam.one_mem
 | zero => exact Qdf Coef.Lam.zero_mem
 | add f g _ _ hf hg => exact Ql0 hf hg
 | neg f _ hf => exact Qtt hf
lemma Qnx (ℓ : ℕ) (f : Fn) :
   gsum ℓ f = 25 ^ ℓ * f 0 + ∑ x : Fin 2 -> ZMod (5 ^ ℓ), (f (ptK ℓ x) - f 0) := by
 rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Qkf, nsmul_eq_mul, gsum]
 push_cast; ring
lemma Qhn {f : Fn} (hf : f ∈ ZTL) (ℓ : ℕ) :
   ∑ x : Fin 2 -> ZMod (5 ^ ℓ), (f (ptK ℓ x) - f 0) ∈ Coef.Lam :=
 Coef.Lam.sum_mem fun x _ => Qfy hf _ _
lemma coe25 : ((25 : Z5) : Q5) = 25 := by
 have : ((25 : ℕ) : Z5) = 25 := by norm_num
 rw [<- this, PadicInt.coe_natCast]; norm_num
lemma Qom {f : Fn} (hf : f ∈ ZTL) (ℓ : ℕ) :
   ∃ μ : Z5, LQ μ ∧ ∃ r : ℚ, r ∈ Psi ∧ avgAt ℓ f = (μ : Q5) + (r : Q5) := by
 obtain ⟨n, y, hy, hS⟩ := Coef.exists_int_mod (2 * ℓ) (Qhn hf ℓ)
 refine ⟨f 0 + y, Ql0 (Qtv hf 0) (Qdf hy), (n : ℚ) / 25 ^ ℓ, ⟨2 * ℓ, n, ?_⟩, ?_⟩
 . rw [pow_mul]; norm_num; field_simp
 . have hg : gsum ℓ f = 25 ^ ℓ * f 0 + ((n : Z5) + 25 ^ ℓ * y) := by
     rw [Qnx, hS, pow_mul]; norm_num
   have h25 : (25 : Q5) ^ ℓ ≠ 0 := pow_ne_zero _ (by norm_num)
   simp only [avgAt, hg, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, coe25, PadicInt.coe_natCast]
   push_cast
   field_simp
   ring
lemma Qq8 (ℓ : ℕ) (x : Fin 2 -> ZMod (5 ^ ℓ)) (p : Pt2) :
   cell ℓ (ptK ℓ x) p = if x = (fun i => ((⌊(5 : ℚ) ^ ℓ * coord i p⌋ : ℤ) : ZMod (5 ^ ℓ))) then 1 else 0 := by
 have h5 : (5 : ℚ) ^ ℓ ≠ 0 := by positivity
 have hfl : ∀ i, ⌊(5 : ℚ) ^ ℓ * coord i (p - ptK ℓ x)⌋ = ⌊(5 : ℚ) ^ ℓ * coord i p⌋ - (x i).val := by
   intro i
   rw [Qz, Qbh, mul_sub, mul_div_cancel₀ _ h5]
   exact_mod_cast Int.floor_sub_natCast _ _
 have hiff : ∀ i, ((5 : ℤ) ^ ℓ ∣ ⌊(5 : ℚ) ^ ℓ * coord i (p - ptK ℓ x)⌋) ↔
     x i = ((⌊(5 : ℚ) ^ ℓ * coord i p⌋ : ℤ) : ZMod (5 ^ ℓ)) := by
   intro i
   rw [hfl i, show (5 : ℤ) ^ ℓ = ((5 ^ ℓ : ℕ) : ℤ) by push_cast; rfl, <- ZMod.intCast_zmod_eq_zero_iff_dvd]
   push_cast
   simp only [ZMod.natCast_val, ZMod.cast_id', id]
   rw [sub_eq_zero, eq_comm]
 simp only [cell]
 refine if_congr ?_ rfl rfl
 rw [hiff 0, hiff 1]
 constructor
 . rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
 . rintro h; exact ⟨congrFun h 0, congrFun h 1⟩
lemma Qm3 {ℓ : ℕ} {f : Fn} (hf : Step ℓ f) (p : Pt2) :
   f p = ∑ x : Fin 2 -> ZMod (5 ^ ℓ), f (ptK ℓ x) * cell ℓ (ptK ℓ x) p := by
 classical
 set xp : Fin 2 -> ZMod (5 ^ ℓ) := fun i => ((⌊(5 : ℚ) ^ ℓ * coord i p⌋ : ℤ) : ZMod (5 ^ ℓ))
 simp only [Qq8]
 rw [Finset.sum_eq_single xp (fun x _ hx => by rw [if_neg hx, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
   if_pos rfl, mul_one]
 apply hf
 intro i
 rw [Qi1]
 simp only [xp, ZMod.val_intCast]
 push_cast
 exact (Int.mod_modEq _ _).symm
lemma Qfl {f : Fn} (hf : f ∈ ZTL) {ℓ : ℕ} (hs : Step ℓ f) (h0 : gsum ℓ f = 0) : f ∈ L0 := by
 have hf0 : f 0 ∈ Coef.Lam := by
   have e := Qnx ℓ f
   rw [h0] at e
   have hS := Qhn hf ℓ
   have : (25 : Z5) ^ ℓ * (-f 0) ∈ Coef.Lam := by
     have e2 : (25 : Z5) ^ ℓ * (-f 0) = ∑ x : Fin 2 -> ZMod (5 ^ ℓ), (f (ptK ℓ x) - f 0) := by
       linear_combination e
     rw [e2]; exact hS
   have := Coef.Qhw (y := -f 0) (2 * ℓ) this (by rw [pow_mul]; norm_num)
   simpa using Coef.Lam.neg_mem this
 have hfx : ∀ x, f (ptK ℓ x) ∈ Coef.Lam := fun x => by
   have := Coef.Lam.add_mem (Qfy hf (ptK ℓ x) 0) hf0
   simpa using this
 have hcell0 : ∀ x, f (ptK ℓ x) • cell ℓ 0 ∈ ZTL := fun x => Qfv (hfx x) (Qcs ℓ 0)
 have e : f = ∑ x : Fin 2 -> ZMod (5 ^ ℓ), (Qe (ptK ℓ x) (f (ptK ℓ x) • cell ℓ 0) - f (ptK ℓ x) • cell ℓ 0) := by
   funext p
   rw [Finset.sum_apply]
   simp only [Pi.sub_apply, Qey, Qe1, zero_add, Pi.smul_apply, smul_eq_mul]
   rw [Finset.sum_sub_distrib, <- Finset.sum_mul]
   have : ∑ x : Fin 2 -> ZMod (5 ^ ℓ), f (ptK ℓ x) = 0 := h0
   rw [this, zero_mul, sub_zero]
   exact Qm3 hs p
 rw [e]
 exact AddSubgroup.sum_mem _ fun x _ => Qgq _ (hcell0 x)
lemma Qjy {g : Fn} (hg : g ∈ L0) : ∃ L, ∀ ℓ, L ≤ ℓ -> gsum ℓ g = 0 := by
 induction hg using AddSubgroup.closure_induction with
 | mem g hg =>
   obtain ⟨a, z, hz, rfl⟩ := hg
   obtain ⟨ℓz, hs⟩ := Qei hz
   obtain ⟨k, hk⟩ := Qf6 a
   refine ⟨max ℓz k, fun ℓ hℓ => ?_⟩
   rw [Qlv, Qhm ℓ (Qq7 hs) (fun i => Qi (hk i) (le_of_max_le_right hℓ)), sub_self]
 | zero => exact ⟨0, fun ℓ _ => by simp [gsum]⟩
 | add f g _ _ hf hg =>
   obtain ⟨L, h1⟩ := hf; obtain ⟨L', h2⟩ := hg
   exact ⟨max L L', fun ℓ hℓ => by rw [Qlu, h1 ℓ (le_of_max_le_left hℓ), h2 ℓ (le_of_max_le_right hℓ), add_zero]⟩
 | neg f _ hf => obtain ⟨L, h⟩ := hf; exact ⟨L, fun ℓ hℓ => by rw [Qq5, h ℓ hℓ, neg_zero]⟩
lemma Qm4 {f : Fn} (hf : f ∈ ZTL) (h3 : (3 : Z5) • f ∈ L0) : f ∈ L0 := by
 obtain ⟨L, hL⟩ := Qjy h3
 obtain ⟨ℓ, hs⟩ := Qei hf
 refine Qfl hf (step_mono (le_max_left ℓ L) hs) ?_
 have := hL (max ℓ L) (le_max_right _ _)
 rw [Qke] at this
 exact (mul_eq_zero.mp this).resolve_left (by
   have : ((3 : ℕ) : Z5) ≠ 0 := by exact_mod_cast (show (3 : ℕ) ≠ 0 by norm_num)
   simpa using this)
lemma Qq9 {c : Z5} (h : (fun _ => c : Fn) ∈ L0) : c = 0 := by
 obtain ⟨L, hL⟩ := Qjy h
 have := hL L le_rfl
 rw [Qiz] at this
 exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (by
   have : ((25 : ℕ) : Z5) ≠ 0 := by exact_mod_cast (show (25 : ℕ) ≠ 0 by norm_num)
   simpa using this))
end Avg
namespace YS
open Template TemplateF TemplateM FinalX CC S2R Chars Avg
def xX (i : Fin 2) (m : ℕ) : Fx := pb (J := Jx) (xm i m)
def ellX (i : Fin 2) (m : ℕ) : Fx := (3 : Z5) • xX i (m + 1) - xX i m
def eps (o : EF) : Z5 := o (fun _ => 1) ((0 : Pt2), (0 : Jx))
lemma Qcw {o : EF} {e : Z5} (h : o (fun _ => 1) = e • (fun _ => (1 : Z5))) :
   eps o = e := by
 simp [eps, h]
def YSys (o : EF) (y : Fin 2 -> ℕ -> Fx) : Prop :=
 (∀ i m, y i m ∈ ZB) ∧ ∀ i m, (3 : Z5) • y i (m + 1) - y i m = o (ellX i m) - eps o • ellX i m
lemma pb_ZB {z : Fn} (hz : z ∈ ZTL) : pb (J := Jx) z ∈ ZB := by
 refine ⟨⟨0, fun p j j' _ => rfl⟩, fun j => hz, fun j j' => ?_⟩
 have : slice (pb (J := Jx) z) j - slice (pb (J := Jx) z) j' = 0 := by funext p; simp [S2R.slice, pb]
 rw [this]; exact AddSubgroup.zero_mem _
lemma Qra (z : Fn) (k : Jx) : slice (pb (J := Jx) z) k = z := rfl
lemma Qtw (i : Fin 2) (m : ℕ) : ellX i m = pb (J := Jx) ((3 : Z5) • xm i (m + 1) - xm i m) := by
 simp [ellX, xX, map_sub, map_smul]
lemma ell_L (i : Fin 2) (m : ℕ) : (3 : Z5) • xm i (m + 1) - xm i m ∈ L Coef.Lam := by
 have := (L Coef.Lam).neg_mem (Qk2 Coef.Lam i m 1)
 simpa using this
lemma Qps (i : Fin 2) (m : ℕ) : ellX i m ∈ ZB := by
 rw [Qtw]
 exact pb_ZB (Qcj (AddSubgroup.mem_sup_left (ell_L i m)))
lemma Qpt (i : Fin 2) (m : ℕ) (p : Pt2) (j j' : Jx) : ellX i m (p, j) = ellX i m (p, j') := by
 simp [ellX, xX, pb]
lemma Ql1 (i : Fin 2) (m : ℕ) (a : Pt2) : Qe a (xm i m) - xm i m ∈ ZT Coef.Lam := by
 obtain ⟨c, hc, l, hl, h⟩ := Qj6 Coef.Lam i m a
 have e : Qe a (xm i m) - xm i m = l + c := by
   rw [add_comm]; exact h
 rw [e]; exact AddSubgroup.mem_sup.mpr ⟨l, hl, c, hc, rfl⟩
def ySig (a : Pt2) : Fin 2 -> ℕ -> Fx := fun i m => sig a (xX i m) - xX i m
lemma Qny (a : Pt2) (i : Fin 2) (m : ℕ) : ySig a i m = pb (J := Jx) (Qe a (xm i m) - xm i m) := by
 funext x; simp [ySig, xX, pb, sig, Qe]
lemma Qjz (a : Pt2) : eps (sig a) = 1 := by simp [eps, sig]
lemma Qf7 (a : Pt2) : YSys (sig a) (ySig a) := by
 refine ⟨fun i m => ?_, fun i m => ?_⟩
 . rw [Qny]; exact pb_ZB (Qcj (Ql1 i m a))
 . simp only [ySig, ellX, Qjz, one_smul, map_sub, map_smul]
   module
def Pt (t : ℕ) (f : Fx) : Fx := fun x => if x.2 t = 0 then f (x.1, x.2 - es t) else 0
lemma Qh5 (t : ℕ) (f : Fx) (k : Jx) :
   slice (Pt t f) k = if k t = 0 then slice f (k - es t) else 0 := by
 funext p; simp only [S2R.slice, Pt]; split_ifs <;> rfl
lemma Pt_ZB (t : ℕ) {f : Fx} (hf : f ∈ ZB) (hl : ∀ k, slice f k ∈ L0) : Pt t f ∈ ZB := by
 obtain ⟨⟨N, hN⟩, hs, hdiff⟩ := hf
 refine ⟨⟨max N (t + 1), fun p j j' h => ?_⟩, fun k => ?_, fun k k' => ?_⟩
 . have ht : j t = j' t := h t (lt_max_of_lt_right (Nat.lt_succ_self t))
   have h1 := Qd5 (t := t) (fun i hi => h i (lt_max_of_lt_left hi))
   simp only [Pt, ht]
   split_ifs
   . exact hN p _ _ h1
   . rfl
 . rw [Qh5]; split_ifs
   . exact hs _
   . exact AddSubgroup.zero_mem _
 . rw [Qh5, Qh5]
   split_ifs
   . exact hdiff _ _
   . rw [sub_zero]; exact hl _
   . rw [zero_sub]; exact AddSubgroup.neg_mem _ (hl _)
   . rw [sub_self]; exact AddSubgroup.zero_mem _
lemma Qtx (t : ℕ) (c : Z5) (f g : Fx) : Pt t (c • f - g) = c • Pt t f - Pt t g := by
 funext x; simp only [Pt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
lemma Qpu (t : ℕ) (D : EF) (i : Fin 2) (m : ℕ) :
   Qd t D (ellX i m) - ellX i m = Pt t (D (ellX i m) - ellX i m) := by
 funext x
 simp only [Qd, LinearMap.coe_mk, AddHom.coe_mk, Pt, Pi.sub_apply]
 split_ifs
 . rw [Qpt i m x.1 (x.2 - es t) x.2]
 . rw [Qpt i m x.1 (x.2 - es t) x.2, sub_self]
variable {d : ℕ -> EF}
lemma Qpv (hd : ∀ t, d t ∈ Ot d t) (S : Subring (EF))
   (hsc : ∀ c ∈ Coef.Lam, scal c ∈ S) (hsig : ∀ a, sig a ∈ S)
   (hsh : ∀ t, d t ≠ 1 -> d t ∈ S -> Qd t (d t) ∈ S) : Os d ≤ S := by
 have hOt : ∀ t, Ot d t ≤ S := by
   intro t
   induction t using Nat.strong_induction_on with
   | _ t ih =>
     apply Subring.closure_le.mpr
     rintro o ((⟨c, hc, rfl⟩ | ⟨a, rfl⟩) | ⟨t', ht', rfl⟩)
     . exact hsc c hc
     . exact hsig a
     . exact Qbp d fun h1 => hsh t' h1 (ih t' ht' (hd t'))
 apply Subring.closure_le.mpr
 rintro o ((⟨c, hc, rfl⟩ | ⟨a, rfl⟩) | ⟨t', rfl⟩)
 . exact hsc c hc
 . exact hsig a
 . exact Qbp d fun h1 => hsh t' h1 (hOt t' (hd t'))
lemma Qbn {o : EF} (h : PZ o) : eps o ∈ Coef.Lam ∧ o (fun _ => 1) = eps o • fun _ => 1 := by
 obtain ⟨e, he, h1, -⟩ := h
 rw [Qcw h1]; exact ⟨he, h1⟩
def ysSub : Subring (EF) where
 carrier := {o | PZ o ∧ ∃ y, YSys o y}
 mul_mem' := by
   rintro a b ⟨ha, ya, hya⟩ ⟨hb, yb, hyb⟩
   refine ⟨(pzSub).mul_mem ha hb, fun i m => a (yb i m) + eps b • ya i m, fun i m => ?_, fun i m => ?_⟩
   . obtain ⟨e, -, -, hZ⟩ := ha
     exact ZB.add_mem (hZ _ (hyb.1 i m)).1 (Qjn (Qbn hb).1 (hya.1 i m))
   . have hab : eps (a * b) = eps a * eps b := by
       apply Qcw
       rw [Module.End.mul_apply, (Qbn hb).2, map_smul, (Qbn ha).2, smul_smul, mul_comm]
     have e1 : (3 : Z5) • (a (yb i (m + 1)) + eps b • ya i (m + 1)) - (a (yb i m) + eps b • ya i m)
         = a ((3 : Z5) • yb i (m + 1) - yb i m) + eps b • ((3 : Z5) • ya i (m + 1) - ya i m) := by
       simp only [map_sub, map_smul]; module
     rw [e1, hyb.2, hya.2, hab]
     simp only [map_sub, map_smul, Module.End.mul_apply]
     module
 one_mem' := ⟨(pzSub).one_mem, fun _ _ => 0, fun _ _ => ZB.zero_mem, fun i m => by
   simp [eps]⟩
 add_mem' := by
   rintro a b ⟨ha, ya, hya⟩ ⟨hb, yb, hyb⟩
   refine ⟨(pzSub).add_mem ha hb, fun i m => ya i m + yb i m, fun i m => ZB.add_mem (hya.1 i m) (hyb.1 i m),
     fun i m => ?_⟩
   have hab : eps (a + b) = eps a + eps b := rfl
   have e1 : (3 : Z5) • (ya i (m + 1) + yb i (m + 1)) - (ya i m + yb i m)
       = ((3 : Z5) • ya i (m + 1) - ya i m) + ((3 : Z5) • yb i (m + 1) - yb i m) := by module
   rw [e1, hya.2, hyb.2, hab, LinearMap.add_apply, add_smul]
   abel
 zero_mem' := ⟨(pzSub).zero_mem, fun _ _ => 0, fun _ _ => ZB.zero_mem, fun i m => by simp [eps]⟩
 neg_mem' := by
   rintro a ⟨ha, ya, hya⟩
   refine ⟨(pzSub).neg_mem ha, fun i m => -ya i m, fun i m => ZB.neg_mem (hya.1 i m), fun i m => ?_⟩
   have hn : eps (-a) = -eps a := rfl
   have e1 : (3 : Z5) • (-ya i (m + 1)) - -ya i m = -((3 : Z5) • ya i (m + 1) - ya i m) := by module
   rw [e1, hya.2, hn, LinearMap.neg_apply, neg_smul]
   abel
lemma Qm5 {ℓ : ℕ} {f : Fn} (h : avgAt ℓ f = 0) : gsum ℓ f = 0 := by
 simp only [avgAt] at h
 have h25 : ((25 : Q5) ^ ℓ)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
 have := (mul_eq_zero.mp h).resolve_left h25
 exact PadicInt.coe_eq_zero.mp this
lemma Qm6 {ℓ : ℕ} {f : Fn} (h : gsum ℓ f = 0) : avgAt ℓ f = 0 := by
 simp [avgAt, h]
lemma Ql2 {c : Z5} (h : LQ c) : (fun _ => c : Fn) ∈ ZTL := by
 obtain ⟨k, hk⟩ := h
 have e : (fun _ => c : Fn) = ((3 : Z5) ^ k * c) • (fun _ => inv3 ^ k : Fn) := by
   funext p; simp only [Pi.smul_apply, smul_eq_mul]
   rw [mul_comm ((3 : Z5) ^ k), mul_assoc, mul_comm _ (inv3 ^ k), Qf, mul_one]
 rw [e]
 refine Qfv hk (Qcj (AddSubgroup.mem_sup_right ⟨inv3 ^ k, Qel Qia k, rfl⟩))
lemma Qm7 {c : Z5} (h : (fun _ => c : Fn) ∈ ZTL) : (fun _ => c : Fx) ∈ ZB := pb_ZB h
lemma Qsi {μ : Z5} (h : LQ μ) (m : ℕ) : LQ (inv3 ^ m * μ) := by
 obtain ⟨k, hk⟩ := h
 refine ⟨k + m, ?_⟩
 rw [pow_add, show (3 : Z5) ^ k * 3 ^ m * (inv3 ^ m * μ) = 3 ^ k * μ * (inv3 ^ m * 3 ^ m) by ring,
   Qf, mul_one]
 exact hk
lemma Qsj (i : Fin 2) {l : Pt2} (hl : l ∈ Gen.Lat) :
   ∃ c : Z5, (c : Q5) = (coord i l : ℚ) ∧ ∀ p, xm i 0 (p + l) - xm i 0 p = c := by
 have hxm : xm i 0 ∈ MT Coef.Lam :=
   AddSubgroup.subset_closure (Or.inr ⟨i, 0, 0, by simp⟩)
 induction hl using AddSubgroup.closure_induction with
 | mem l hl =>
   rcases hl with rfl | rfl
   . refine ⟨if i = 0 then 1 else 0, ?_, fun p => ?_⟩
     . fin_cases i <;> simp [coord, Qb]
     . rw [Qco Coef.Lam _ hxm 0 p, Qba]
       fin_cases i <;> simp
   . refine ⟨if i = 1 then 1 else 0, ?_, fun p => ?_⟩
     . fin_cases i <;> simp [coord, Qb]
     . rw [Qco Coef.Lam _ hxm 1 p, Qba]
       fin_cases i <;> simp
 | zero => exact ⟨0, by fin_cases i <;> simp [coord], fun p => by simp⟩
 | add l l' _ _ ih ih' =>
   obtain ⟨c, hc, h⟩ := ih; obtain ⟨c', hc', h'⟩ := ih'
   refine ⟨c + c', ?_, fun p => ?_⟩
   . rw [PadicInt.coe_add, hc, hc']
     have : coord i (l + l') = coord i l + coord i l' := by fin_cases i <;> simp [coord]
     rw [this]; push_cast; ring
   . have e1 := h p; have e2 := h' (p + l)
     rw [<- add_assoc]; linear_combination e1 + e2
 | neg l _ ih =>
   obtain ⟨c, hc, h⟩ := ih
   refine ⟨-c, ?_, fun p => ?_⟩
   . rw [PadicInt.coe_neg, hc]
     have : coord i (-l) = -coord i l := by fin_cases i <;> simp [coord]
     rw [this]; push_cast; ring
   . have := h (p + -l)
     rw [neg_add_cancel_right] at this
     linear_combination -this
def Dd (a : Pt2) (i : Fin 2) : Fn := Qe a (xm i 0) - xm i 0
lemma Qty (a : Pt2) (i : Fin 2) : Dd a i ∈ ZTL := Qcj (Ql1 i 0 a)
lemma Qtz (a b : Pt2) (i : Fin 2) : Dd (a + b) i = Qe a (Dd b i) + Dd a i := by
 funext p
 simp only [Dd, Qe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.sub_apply]
 rw [show p - (a + b) = p - a - b by abel]; ring
lemma Qt0 {a : Pt2} {k : ℕ} (hk : ∀ j, Lev k (coord j a)) (i : Fin 2) {ℓ : ℕ} (hℓ : k ≤ ℓ) :
   avgAt ℓ (Dd a i) = -((coord i a : ℚ) : Q5) := by
 have hkℓ : ∀ j, Lev ℓ (coord j a) := fun j => Qi (hk j) hℓ
 have hmul : ∀ n : ℕ, avgAt ℓ (Dd (n • a) i) = n * avgAt ℓ (Dd a i) := by
   intro n
   induction n with
   | zero =>
     have : Dd ((0 : ℕ) • a) i = 0 := by funext p; simp [Dd, Qe]
     rw [this]; simp [avgAt, gsum]
   | succ n ih =>
     rw [succ_nsmul', Qtz, Qgz, Qlw ℓ (fun p l hl => Qno (Qty _ i) hl p) hkℓ, ih]
     push_cast; ring
 have hlat : (5 ^ k : ℕ) • a ∈ Gen.Lat := by
   rw [Q6]
   intro j
   obtain ⟨A, hA⟩ := hk j
   refine ⟨A, ?_⟩
   have : coord j ((5 ^ k : ℕ) • a) = (5 ^ k : ℕ) * coord j a := by fin_cases j <;> simp [coord]
   rw [this]; push_cast; exact hA
 obtain ⟨c, hc, hinc⟩ := Qsj i hlat
 have hD : Dd ((5 ^ k : ℕ) • a) i = fun _ => -c := by
   funext p
   simp only [Dd, Qe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply]
   have := hinc (p - (5 ^ k : ℕ) • a)
   rw [sub_add_cancel] at this
   linear_combination -this
 have h1 := hmul (5 ^ k)
 rw [hD, Qhl, PadicInt.coe_neg, hc] at h1
 have hcoord : coord i ((5 ^ k : ℕ) • a) = (5 ^ k : ℕ) * coord i a := by fin_cases i <;> simp [coord]
 rw [hcoord] at h1
 have h5 : ((5 ^ k : ℕ) : Q5) ≠ 0 := by exact_mod_cast (show (5 ^ k : ℕ) ≠ 0 by positivity)
 apply mul_left_cancel₀ h5
 rw [<- h1]; push_cast; ring
lemma Qi5 {o : EF} (ho : PZ o) (h1 : o (fun _ => 1) = fun _ => 1) :
   ∀ f ∈ ZB, o f ∈ ZB ∧ ∀ k, slice (o f) k - slice f k ∈ L0 := by
 obtain ⟨e, -, he, hZ⟩ := ho
 have : e = 1 := by have := congrFun (he.symm.trans h1) ((0 : Pt2), (0 : Jx)); simpa using this
 subst this
 intro f hf
 obtain ⟨h1, h2⟩ := hZ f hf
 exact ⟨h1, fun k => by simpa using h2 k⟩
variable (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
include hd hd1
lemma Qca
   (hdn : ∀ t, d t ≠ 1 -> ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
     ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = d t (ellX i m) - ellX i m) :
   ∀ o ∈ Os d, ∃ y, YSys o y := by
 intro o ho
 have h := Qpv hd ysSub (fun c hc => ⟨Os_pz hd hd1 _ (Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))),
     fun _ _ => 0, fun _ _ => ZB.zero_mem, fun i m => by
       have : eps (scal c) = c := by simp [eps, scal]
       rw [this]
       simp only [scal, LinearMap.smul_apply, Module.End.one_apply, smul_zero, sub_zero, sub_self]⟩)
   (fun a => ⟨Os_pz hd hd1 _ (Ql hd a), ySig a, Qf7 a⟩)
   (fun t ht1 htS => by
     obtain ⟨Y, hY, hYe⟩ := hdn t ht1
     refine ⟨Qhy t (hd1 t) htS.1, fun i m => Pt t (Y i m), ⟨fun i m => Pt_ZB t (hY i m).1 (hY i m).2,
       fun i m => ?_⟩⟩
     have he : eps (Qd t (d t)) = 1 := Qcw (by rw [one_smul]; exact Q8 t (hd1 t))
     rw [he, one_smul, Qpu, <- hYe, Qtx]) ho
 exact h.2
lemma Qpw
   (hdn : ∀ t, d t ≠ 1 -> ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
     ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = d t (ellX i m) - ellX i m)
   {w : EF} (hw : w ∈ Os d) (hw1 : w (fun _ => 1) = fun _ => 1) :
   ∃ a : Pt2, ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
     ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = (w * sig a) (ellX i m) - ellX i m := by
 obtain ⟨Yw, hYw⟩ := Qca hd hd1 hdn w hw
 have hew : eps w = 1 := Qcw (by rw [hw1, one_smul])
 have hwZ := Qi5 (Os_pz hd hd1 w hw) hw1
 have hdec : ∀ i : Fin 2, ∃ L, Step L (slice (Yw i 0) 0) ∧ ∃ μ, LQ μ ∧ ∃ r : ℚ, r ∈ Psi ∧
     avgAt L (slice (Yw i 0) 0) = (μ : Q5) + (r : Q5) := by
   intro i
   obtain ⟨L, hL⟩ := Qei ((hYw.1 i 0).2.1 0)
   exact ⟨L, hL, Qom ((hYw.1 i 0).2.1 0) L⟩
 choose L hL μ hμ r hr hav using hdec
 set a : Pt2 := (⟨r 0, hr 0⟩, ⟨r 1, hr 1⟩) with ha
 have hca : ∀ i, coord i a = r i := by intro i; fin_cases i <;> rfl
 obtain ⟨ka, hka⟩ := Qf6 a
 have hwa : w * sig a ∈ Os d := (Os d).mul_mem hw (Ql hd a)
 have hwa1 : (w * sig a) (fun _ => 1) = fun _ => 1 := by
   rw [Module.End.mul_apply]; simp only [sig, LinearMap.coe_mk, AddHom.coe_mk]; exact hw1
 have hwaZ := Qi5 (Os_pz hd hd1 _ hwa) hwa1
 set Y : Fin 2 -> ℕ -> Fx := fun i m => w (ySig a i m) + Yw i m - (inv3 ^ m * μ i) • (fun _ => (1 : Z5))
   with hYdef
 have hYZB : ∀ i m, Y i m ∈ ZB := by
   intro i m
   refine ZB.sub_mem (ZB.add_mem (hwZ _ ((Qf7 a).1 i m)).1 (hYw.1 i m)) ?_
   have := Qm7 (Ql2 (Qsi (hμ i) m))
   convert this using 1
   funext x; simp
 have hYeq : ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = (w * sig a) (ellX i m) - ellX i m := by
   intro i m
   have h1 := (Qf7 a).2 i m
   have h2 := hYw.2 i m
   rw [Qjz, one_smul] at h1
   rw [hew, one_smul] at h2
   have h3 : (3 : Z5) * inv3 ^ (m + 1) = inv3 ^ m := by
     rw [pow_succ, <- mul_assoc, mul_comm (3 : Z5), mul_assoc, Qy, mul_one]
   simp only [hYdef]
   have e1 : (3 : Z5) • (w (ySig a i (m + 1)) + Yw i (m + 1) - (inv3 ^ (m + 1) * μ i) • (fun _ => (1 : Z5)))
       - (w (ySig a i m) + Yw i m - (inv3 ^ m * μ i) • (fun _ => (1 : Z5)))
       = w ((3 : Z5) • ySig a i (m + 1) - ySig a i m) + ((3 : Z5) • Yw i (m + 1) - Yw i m)
         - (((3 : Z5) * inv3 ^ (m + 1) - inv3 ^ m) * μ i) • (fun _ => (1 : Z5)) := by
     simp only [map_sub, map_smul]; module
   rw [e1, h1, h2, h3, sub_self, zero_mul, zero_smul, sub_zero, map_sub, Module.End.mul_apply]
   abel
 have hG : ∀ i m, slice (Y i m) 0 ∈ L0 := by
   intro i m
   induction m with
   | zero =>
     set G := slice (Y i 0) 0
     have hGZ : G ∈ ZTL := (hYZB i 0).2.1 0
     have hlam : slice (w (ySig a i 0)) 0 - Dd a i ∈ L0 := by
       have := (hwZ _ ((Qf7 a).1 i 0)).2 0
       rwa [Qny, Qra] at this
     obtain ⟨Llam, hLlam⟩ := Qjy hlam
     obtain ⟨LG, hLG⟩ := Qei hGZ
     set ℓ := max (max Llam LG) (max (L i) ka)
     have eG : G = (slice (w (ySig a i 0)) 0 - Dd a i) + Dd a i + slice (Yw i 0) 0
         - (μ i) • (fun _ => (1 : Z5)) := by
       simp only [G, hYdef, pow_zero, one_mul]
       funext p; simp [S2R.slice]
     apply Qfl hGZ (step_mono (le_trans (le_max_right _ _) (le_max_left _ _)) hLG)
     apply Qm5
     rw [eG, Qpp, Qgz, Qgz, Qm6 (hLlam ℓ (le_trans (le_max_left _ _) (le_max_left _ _))),
       Qt0 hka i (le_trans (le_max_right _ _) (le_max_right _ _)),
       Qly (hL i) (le_trans (le_max_left _ _) (le_max_right _ _)), hav i, hca i, Qok]
     have : avgAt ℓ (fun _ => (1 : Z5) : Fn) = 1 := by rw [Qhl]; simp
     rw [this]; ring
   | succ m ih =>
     apply Qm4 ((hYZB i (m + 1)).2.1 0)
     have h2 := (hwaZ _ (Qps i m)).2 0
     have e : (3 : Z5) • slice (Y i (m + 1)) 0
         = (slice ((w * sig a) (ellX i m)) 0 - slice (ellX i m) 0) + slice (Y i m) 0 := by
       have := congrArg (fun f => S2R.slice f 0) (hYeq i m)
       have e2 : slice ((w * sig a) (ellX i m) - ellX i m) 0
           = slice ((w * sig a) (ellX i m)) 0 - slice (ellX i m) 0 := rfl
       rw [e2] at this
       rw [<- this]; funext p; simp [S2R.slice]
     rw [e]; exact AddSubgroup.add_mem _ h2 ih
 refine ⟨a, Y, fun i m => ⟨hYZB i m, fun k => ?_⟩, hYeq⟩
 have := AddSubgroup.add_mem _ ((hYZB i m).2.2 k 0) (hG i m)
 rwa [sub_add_cancel] at this
end YS
namespace Rig
open Template TemplateF TemplateM FinalX CC S2R Chars Avg YS Sig2
def PhX (j : Fin 2) (n : ℕ) (x : Xs) : ℤ := PhiI (wt n) (coord j x.1)
lemma Qt1 (j : Fin 2) (n : ℕ) (x : Xs) : xX j n x = inv3 ^ n * ((PhX j n x : ℤ) : Z5) := rfl
lemma Qsk (j : Fin 2) (k : ℕ) (x : Xs) :
   ellX j k x = inv3 ^ k * (((PhX j (k + 1) x : ℤ) : Z5) - PhX j k x) := by
 simp only [ellX, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Qt1, pow_succ]
 linear_combination (inv3 ^ k * ((PhX j (k + 1) x : ℤ) : Z5)) * Qy
def p0 : Xs := ((0 : Pt2), (0 : Jx))
lemma Qt2 (j : Fin 2) (n : ℕ) : PhX j n p0 = 0 := by
 have : coord j (0 : Pt2) = 0 := by fin_cases j <;> simp [coord]
 simp [PhX, p0, this, Qek]
lemma Ql3 (m s : ℕ) : (3 : Z5) ^ m * inv3 ^ (m + s) = inv3 ^ s := by
 rw [pow_add, <- mul_assoc, mul_comm ((3 : Z5) ^ m), Qf, one_mul]
lemma Qkh {s : ℕ} {z : ℕ -> Fx} {c : Fin 2 -> Z5}
   (hrel : ∀ m, (3 : Z5) • z (m + 1) - z m = ∑ j, c j • ellX j (m + s)) (x : Xs) :
   ∀ m, (3 : Z5) ^ m * z m x - z 0 x
     = ∑ j, c j * inv3 ^ s * (((PhX j (m + s) x : ℤ) : Z5) - PhX j s x) := by
 intro m
 induction m with
 | zero => simp
 | succ m ih =>
   have h := congrFun (hrel m) x
   simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Qsk] at h
   rw [Fin.sum_univ_two] at h ih ⊢
   rw [show m + 1 + s = m + s + 1 by omega]
   have hp := Ql3 m s
   linear_combination (3 : Z5) ^ m * h + ih
     + (c 0 * (((PhX 0 (m + s + 1) x : ℤ) : Z5) - PhX 0 (m + s) x)
       + c 1 * (((PhX 1 (m + s + 1) x : ℤ) : Z5) - PhX 1 (m + s) x)) * hp
lemma Qpx (j : Fin 2) (k : ℕ) (x : Xs) :
   ∃ L : ℕ, ∃ q : ℤ, (5 : ℚ) ^ L * (((PhX j k x : ℤ) : ℚ) - coord j x.1) = (3 : ℚ) ^ k * q := by
 have hx := Qg j x.1
 obtain ⟨q, hq⟩ := Qgj (wt k) k (Qg4 k) (Qdz hx)
 exact ⟨lev (coord j x.1), q, by simpa [PhX, PhiI] using hq⟩
lemma Qon (j : Fin 2) (k : ℕ) (x : Xs) :
   ∃ L : ℕ, ∃ q : ℤ, (((PhX j k x : ℤ) : ℚ) - coord j x.1) = (3 : ℚ) ^ k * ((q : ℚ) / (5 : ℚ) ^ L) := by
 obtain ⟨L, q, h⟩ := Qpx j k x
 refine ⟨L, q, ?_⟩
 have h5 : (5 : ℚ) ^ L ≠ 0 := by positivity
 field_simp
 linear_combination h
lemma Qt3 (q : ℤ) (L : ℕ) : IsIntegral ℤ_[3] (((((q : ℚ) / (5 : ℚ) ^ L) : ℚ) : Ω)) := by
 have hnorm : ‖((((q : ℚ) / (5 : ℚ) ^ L : ℚ)) : ℚ_[3])‖ ≤ 1 := by
   have h5 : ‖((5 : ℚ) : ℚ_[3])‖ = 1 := by
     have hle : ‖(((5 : ℤ) : ℚ) : ℚ_[3])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one 5
     have hnlt : ¬ ‖(((5 : ℤ) : ℚ) : ℚ_[3])‖ < 1 := by
       rw [show ((((5 : ℤ) : ℚ)) : ℚ_[3]) = ((5 : ℤ) : ℚ_[3]) by push_cast; rfl, Padic.norm_intCast_lt_one_iff]
       norm_num
     have := le_antisymm hle (not_lt.mp hnlt)
     simpa using this
   push_cast
   rw [norm_div, norm_pow]
   have h5' : ‖(5 : ℚ_[3])‖ = 1 := by simpa using h5
   rw [h5', one_pow, div_one]
   exact_mod_cast Padic.norm_int_le_one q
 have e : ((((q : ℚ) / (5 : ℚ) ^ L : ℚ)) : Ω) = algebraMap ℚ_[3] Ω (((q : ℚ) / (5 : ℚ) ^ L : ℚ) : ℚ_[3]) := by
   rw [map_ratCast]
 rw [e]; exact y_int hnorm
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
 {T : ℕ × Quotient sX -> Z5} {π : Idx Xs -> Z5}
 (hx : AlgebraicIndependent ℚ (xfam T π)) {y : (ℕ × Quotient sX) ⊕ Idx Xs -> ℚ_[3]}
 (hy : AlgebraicIndependent ℚ y) (hyn : ∀ i, ‖y i‖ ≤ 1)
include hd hd1 hx hy hyn
lemma Ql4 {s : ℕ} {z : ℕ -> Fx} (hz : ∀ m, z m ∈ Zc (cdata hd hd1) T π) {c : Fin 2 -> Z5}
   (hc : ∀ j, c j ∈ Coef.Lam) (hrel : ∀ m, (3 : Z5) • z (m + 1) - z m = ∑ j, c j • ellX j (m + s)) (x : Xs) :
   ((z 0 x : Z5) : Q5) - (z 0 p0 : Q5)
     + ∑ j, (c j : Q5) * ((((1 / 3 : ℚ) ^ s * (coord j x.1 - (PhX j s x : ℚ))) : ℚ) : Q5) = 0 := by
 set Fd := IntermediateField.adjoin K0 (Set.range (xfam T π))
 have hI : ∀ m, IntD hx hy p0 (z m) := fun m => Qnl (Qcu hd hd1) hx hy hyn p0 (hz m)
 obtain ⟨h0, -⟩ := hI 0 x
 set cF : Fin 2 -> Fd := fun j => ⟨(c j : Q5), Qci (hc j)⟩
 set DF : Fd := ⟨_, h0⟩ + ∑ j, cF j * (((((1 / 3 : ℚ) ^ s * (coord j x.1 - (PhX j s x : ℚ))) : ℚ) : Fd))
 have hDF : ((DF : Fd) : Q5) = ((z 0 x : Z5) : Q5) - (z 0 p0 : Q5)
     + ∑ j, (c j : Q5) * ((((1 / 3 : ℚ) ^ s * (coord j x.1 - (PhX j s x : ℚ))) : ℚ) : Q5) := by
   simp only [DF, cF, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
     SubfieldClass.coe_ratCast]
 have h3 : ((inv3 : Z5) : Q5) = ((1 / 3 : ℚ) : Q5) := by rw [Qhp]; push_cast; ring
 have h3c : ((3 : Z5) : Q5) = 3 := by
   have : ((3 : ℕ) : Z5) = 3 := by norm_num
   rw [<- this, PadicInt.coe_natCast]; norm_num
 have h33 : ((1 / 3 : Q5)) ^ s * (3 : Q5) ^ s = 1 := by
   rw [<- mul_pow]; norm_num
 have hdiv : ∀ N : ℕ, ∃ w : Ω, IsIntegral ℤ_[3] w ∧ sig hx hy DF = (3 : Ω) ^ N * w := by
   intro N
   obtain ⟨hN, hNi⟩ := hI N x
   have hq : ∀ j, ∃ L : ℕ, ∃ q : ℤ,
       (((PhX j (N + s) x : ℤ) : ℚ) - coord j x.1) = (3 : ℚ) ^ (N + s) * ((q : ℚ) / (5 : ℚ) ^ L) :=
     fun j => Qon j (N + s) x
   choose L q hLq using hq
   set WF : Fd := ⟨_, hN⟩ - ∑ j, cF j * ((((q j : ℚ) / (5 : ℚ) ^ L j : ℚ) : Fd))
   refine ⟨sig hx hy WF, ?_, ?_⟩
   . have hW : sig hx hy WF = sig hx hy ⟨_, hN⟩
         - ∑ j, sig hx hy (cF j) * ((((q j : ℚ) / (5 : ℚ) ^ L j : ℚ)) : Ω) := by
       simp only [WF, map_sub, map_sum, map_mul, map_ratCast]
     rw [hW]
     exact hNi.sub (IsIntegral.sum _ fun j _ => (Qez hx hy (hc j)).mul (Qt3 (q j) (L j)))
   . have hEq : DF = (((3 : ℚ) : Fd)) ^ N * WF := by
       apply Subtype.ext
       rw [hDF]
       simp only [WF, cF, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
         AddSubmonoidClass.coe_finsetSum, SubfieldClass.coe_ratCast]
       have tx := Qkh hrel x N
       have tp := Qkh hrel p0 N
       simp only [Qt2, Int.cast_zero, sub_self, mul_zero, Finset.sum_const_zero] at tp
       have tx' := congrArg (fun t : Z5 => (t : Q5)) tx
       have tp' := congrArg (fun t : Z5 => (t : Q5)) tp
       simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_sum, PadicInt.coe_intCast,
         h3, PadicInt.coe_zero, h3c] at tx' tp'
       rw [Fin.sum_univ_two] at tx' ⊢
       rw [Fin.sum_univ_two]
       have hq0 := congrArg (fun t : ℚ => (t : Q5)) (hLq 0)
       have hq1 := congrArg (fun t : ℚ => (t : Q5)) (hLq 1)
       push_cast at hq0 hq1 tx' tp' ⊢
       rw [pow_add] at hq0 hq1
       linear_combination -tx' + tp' - (c 0 : Q5) * (1 / 3 : Q5) ^ s * hq0
         - (c 1 : Q5) * (1 / 3 : Q5) ^ s * hq1
         - ((c 0 : Q5) * ((q 0 : Q5) / 5 ^ L 0) + (c 1 : Q5) * ((q 1 : Q5) / 5 ^ L 1))
           * (3 : Q5) ^ N * h33
     rw [hEq, map_mul, map_pow, map_ratCast]
     push_cast; rfl
 have hzero : sig hx hy DF = 0 := Qep hdiv
 have hDF0 : DF = 0 := (sig hx hy).injective (by rw [hzero, map_zero])
 rw [<- hDF, hDF0]; rfl
omit hd hd1 hx hy hyn in
lemma Qpy (j : Fin 2) {r : ℚ} (hr : r ∈ Psi) :
   ∃ P : Pt2, coord j P = r ∧ ∀ i, i ≠ j -> coord i P = 0 := by
 rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
 . refine ⟨(⟨r, hr⟩, 0), by simp [coord], fun i hi => ?_⟩
   rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
   . exact absurd rfl hi
   . simp [coord]
 . refine ⟨(0, ⟨r, hr⟩), by simp [coord], fun i hi => ?_⟩
   rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
   . simp [coord]
   . exact absurd rfl hi
omit hd hd1 hx hy hyn in
lemma Qm8 (L : ℕ) (N : ℤ) : (1 / (5 : ℚ) ^ (L + 1)) - N ≠ 0 := by
 intro h
 have h5 : (5 : ℚ) ^ (L + 1) ≠ 0 := by positivity
 have e : ((5 ^ (L + 1) * N : ℤ) : ℚ) = 1 := by
   push_cast
   field_simp at h
   linarith
 have e' : (5 ^ (L + 1) * N : ℤ) = 1 := by exact_mod_cast e
 have hd5 : (5 : ℤ) ∣ 1 := by rw [<- e']; exact Dvd.dvd.mul_right (dvd_pow_self 5 (by omega)) N
 norm_num at hd5
lemma Qoo (hT : AlgebraicIndependent K0 (fun k => (T k : Q5)))
   (hπ : AlgebraicIndependent (Wall T) (fun j => (π j : Q5)))
   {s : ℕ} {z : ℕ -> Fx} (hz : ∀ m, z m ∈ Zc (cdata hd hd1) T π) {c : Fin 2 -> Z5}
   (hc : ∀ j, c j ∈ Coef.Lam) (hrel : ∀ m, (3 : Z5) • z (m + 1) - z m = ∑ j, c j • ellX j (m + s)) :
   ∀ j, c j = 0 := by
 have hf := Ql4 hd hd1 hx hy hyn hz hc hrel
 have hdK : ∀ x, ((z 0 x : Z5) : Q5) - ((z 0 p0 : Z5) : Q5) ∈ K0 := by
   intro x
   have e := hf x
   have e2 : ((z 0 x : Z5) : Q5) - ((z 0 p0 : Z5) : Q5)
       = -∑ j, (c j : Q5) * ((((1 / 3 : ℚ) ^ s * (coord j x.1 - (PhX j s x : ℚ))) : ℚ) : Q5) := by
     linear_combination e
   rw [e2]
   refine K0.neg_mem (K0.sum_mem fun j _ => K0.mul_mem (Q3 (hc j)) ?_)
   exact SubfieldClass.ratCast_mem K0 _
 obtain ⟨zB, hzB, k, hk⟩ := vt (Qcu hd hd1) hT hπ (hz 0) p0 hdK
 have hzB' : zB ∈ ZB := hzB
 obtain ⟨L, hL⟩ := Qei (hzB'.2.1 0)
 intro j
 obtain ⟨P, hPj, hPo⟩ := Qpy j (r := 1 / (5 : ℚ) ^ (L + 1)) ⟨L + 1, 1, by rw [mul_one_div_cancel (by positivity)]; norm_num⟩
 have hstep : zB (P, 0) = zB p0 := by
   have := hL P 0 (fun i => by
     have hc0 : ⌊(5 : ℚ) ^ L * coord i P⌋ = 0 := by
       by_cases hij : i = j
       . subst hij; rw [hPj]
         rw [Int.floor_eq_iff]
         constructor
         . positivity
         . have : (5 : ℚ) ^ L * (1 / 5 ^ (L + 1)) = 1 / 5 := by
             rw [pow_succ]; field_simp
           rw [this]; norm_num
       . rw [hPo i hij]; simp
     have hc1 : ⌊(5 : ℚ) ^ L * coord i (0 : Pt2)⌋ = 0 := by
       have : coord i (0 : Pt2) = 0 := by fin_cases i <;> simp [coord]
       rw [this]; simp
     rw [hc0, hc1])
   exact this
 have hz0 : ((z 0 (P, 0) : Z5) : Q5) - ((z 0 p0 : Z5) : Q5) = 0 := by
   have h1 := hk (P, 0)
   rw [show ((zB (P, 0) : Z5) : Q5) - ((zB p0 : Z5) : Q5) = 0 by rw [hstep, sub_self]] at h1
   exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by norm_num))
 have e := hf (P, 0)
 rw [hz0, zero_add] at e
 have hother : ∀ i, i ≠ j -> (c i : Q5) * ((((1 / 3 : ℚ) ^ s * (coord i P - (PhX i s (P, 0) : ℚ))) : ℚ) : Q5) = 0 := by
   intro i hi
   have hPhi : PhX i s (P, 0) = 0 := by simp [PhX, hPo i hi, Qek]
   simp [hPo i hi, hPhi]
 rw [Finset.sum_eq_single j (fun i _ hi => hother i hi) (fun h => absurd (Finset.mem_univ j) h), hPj] at e
 have hne : ((((1 / 3 : ℚ) ^ s * (1 / (5 : ℚ) ^ (L + 1) - (PhX j s (P, 0) : ℚ))) : ℚ) : Q5) ≠ 0 := by
   have : ((1 / 3 : ℚ) ^ s * (1 / (5 : ℚ) ^ (L + 1) - (PhX j s (P, 0) : ℚ))) ≠ 0 :=
     mul_ne_zero (pow_ne_zero _ (by norm_num)) (Qm8 L _)
   exact_mod_cast this
 have := (mul_eq_zero.mp e).resolve_right hne
 exact PadicInt.coe_eq_zero.mp this
omit hd hd1 hx hy hyn in
lemma Qb0 : half ∈ Coef.Lam := by
 refine ⟨2, by norm_num, ?_⟩
 have : ((2 : ℕ) : Q5) * ((half : Z5) : Q5) = 1 := by
   rw [TemplateM.Qky]; push_cast; norm_num
 rw [this]; exact isIntegral_one
omit hd hd1 hx hy hyn in
lemma Qsl {c : Z5} (hc : S1Red.IsR c) : c ∈ Coef.Lam := by
 obtain ⟨e, n, rfl⟩ := hc
 exact Coef.Lam.mul_mem (Coef.Lam.pow_mem Qb0 e) (intCast_mem Coef.Lam n)
omit hd hd1 hx hy hyn in
lemma Qsm (f : ℕ -> Fx) (m s : ℕ) :
   (3 : Z5) • ∑ k ∈ Finset.range s, (3 : Z5) ^ k • f (m + 1 + k)
     - ∑ k ∈ Finset.range s, (3 : Z5) ^ k • f (m + k) = (3 : Z5) ^ s • f (m + s) - f m := by
 induction s with
 | zero => simp
 | succ s ih =>
   rw [Finset.sum_range_succ, Finset.sum_range_succ, smul_add, show m + 1 + s = m + (s + 1) by omega]
   have e : (3 : Z5) • ∑ k ∈ Finset.range s, (3 : Z5) ^ k • f (m + 1 + k)
       = (3 : Z5) ^ s • f (m + s) - f m + ∑ k ∈ Finset.range s, (3 : Z5) ^ k • f (m + k) := by
     rw [<- ih]; abel
   rw [e, smul_smul, <- pow_succ']
   abel
lemma Qrb (hT : AlgebraicIndependent K0 (fun k => (T k : Q5)))
   (hπ : AlgebraicIndependent (Wall T) (fun j => (π j : Q5)))
   (hdn : ∀ t, d t ≠ 1 -> ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
     ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = d t (ellX i m) - ellX i m)
   {o : EF} (ho : o ∈ Os d) (s : ℕ) (b : Fin 2 -> Fin 2 -> Z5)
   (hb : ∀ i j, S1Red.IsR (b i j)) (yh : Fin 2 -> ℕ -> Fx) (hyh : ∀ i m, yh i m ∈ Zc (cdata hd hd1) T π)
   (hrel : ∀ i m, (3 : Z5) • yh i (m + 1) - yh i m = o (ellX i m) - ∑ j, b i j • ellX j (m + s)) :
   ∀ i j, b i j = if i = j then 3 ^ s * eps o else 0 := by
 obtain ⟨Y, hYZ, hYe⟩ := Qca hd hd1 hdn o ho
 have hε : eps o ∈ Coef.Lam := (Qbn (Os_pz hd hd1 o ho)).1
 have hZc : ∀ v ∈ ZB, v ∈ Zc (cdata hd hd1) T π := fun v hv => Qfu T π (ZB_le (cdata hd hd1) T hv)
 set η : Fin 2 -> ℕ -> Fx := fun i m => ∑ k ∈ Finset.range s, (3 : Z5) ^ k • ellX i (m + k)
 have hηZ : ∀ i m, η i m ∈ ZB := fun i m =>
   ZB.sum_mem fun k _ => Qjn (Coef.Lam.pow_mem (Coef.Qdt 3) k) (Qps i (m + k))
 intro i
 set c : Fin 2 -> Z5 := fun j => (if i = j then 3 ^ s * eps o else 0) - b i j
 have hc : ∀ j, c j ∈ Coef.Lam := fun j => by
   refine Coef.Lam.sub_mem ?_ (Qsl (hb i j))
   split_ifs
   . exact Coef.Lam.mul_mem (Coef.Lam.pow_mem (Coef.Qdt 3) s) hε
   . exact Coef.Lam.zero_mem
 set z : ℕ -> Fx := fun m => yh i m - Y i m + eps o • η i m
 have hz : ∀ m, z m ∈ Zc (cdata hd hd1) T π := by
   intro m
   refine (Zc (cdata hd hd1) T π).add_mem ((Zc (cdata hd hd1) T π).sub_mem (hyh i m) (hZc _ (hYZ i m))) ?_
   have := O_Zc (Qcu hd hd1) T π (Qc4 hd hd1 hε) (hZc _ (hηZ i m))
   simpa [scal] using this
 have hzrel : ∀ m, (3 : Z5) • z (m + 1) - z m = ∑ j, c j • ellX j (m + s) := by
   intro m
   have h1 := hrel i m
   have h2 := hYe i m
   have h3 := Qsm (ellX i) m s
   have hsum : ∑ j, c j • ellX j (m + s) = (3 ^ s * eps o) • ellX i (m + s) - ∑ j, b i j • ellX j (m + s) := by
     simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
       if_true]
   rw [hsum]
   simp only [z, η]
   have e : (3 : Z5) • (yh i (m + 1) - Y i (m + 1) + eps o • ∑ k ∈ Finset.range s, (3 : Z5) ^ k • ellX i (m + 1 + k))
       - (yh i m - Y i m + eps o • ∑ k ∈ Finset.range s, (3 : Z5) ^ k • ellX i (m + k))
       = ((3 : Z5) • yh i (m + 1) - yh i m) - ((3 : Z5) • Y i (m + 1) - Y i m)
         + eps o • ((3 : Z5) • ∑ k ∈ Finset.range s, (3 : Z5) ^ k • ellX i (m + 1 + k)
           - ∑ k ∈ Finset.range s, (3 : Z5) ^ k • ellX i (m + k)) := by module
   rw [e, h1, h2, h3]
   rw [mul_smul]
   module
 have hzero := Qoo hd hd1 hx hy hyn hT hπ hz hc hzrel
 intro j
 have := hzero j
 simp only [c, sub_eq_zero] at this
 exact this.symm
end Rig
namespace S1Red
open TemplateF BaerF Assembly
section CommSec
variable {B : Type} [AddCommGroup B] [Module Z5 B]
 {M : AddSubgroup B} {π0 π1 : B →ₗ[Z5] Z5} {one : B}
 {x : Fin 2 -> ℕ -> B} {O : Subring (Module.End Z5 B)}
 {ε : Module.End Z5 B -> Z5} (I : Iface M π0 π1 one x O ε)
include I
lemma Qge (t : Qc (DI I)) {c₀ c₁ : Z5}
   (ht : ∀ g : M, ((t.k g : M) : B) = (c₀ * π0 g + c₁ * π1 g) • one)
   {α : AddAut M} (hα : α ∈ autMf (DI I)) : t.aut + α = α + t.aut := by
 obtain ⟨hπ, o, ho, hε, hαZ⟩ := Qb2 I hα
 ext g
 show ((t.aut (α g) : M) : B) = ((α (t.aut g) : M) : B)
 have hkZ : ((t.k g : M) : B) ∈ Zof M π0 π1 := (rad_iff I _).mp (fun y => t.rad g y)
 rw [Qc.Qh, Qc.Qh, map_add, AddSubgroup.coe_add, AddSubgroup.coe_add, hαZ _ hkZ,
   ht, ht, map_smul, I.ε_one o ho, hε, one_smul, (hπ g).1, (hπ g).2]
lemma Qsn
   (hTF : ∀ t : Qc (DI I), (∀ z : M, (z : B) ∈ Zof M π0 π1 -> t.k z = 0) →
     ∃ c₀ c₁ : Z5, ∀ g : M, ((t.k g : M) : B) = (c₀ * π0 g + c₁ * π1 g) • one)
   (Y : Module.End Z5 B -> Fin 2 -> ℕ -> B)
   (hY : ∀ o ∈ O, ε o = 1 -> (∀ i m, Y o i m ∈ Zof M π0 π1) ∧
     ∀ i m, (3 : Z5) • Y o i (m + 1) - Y o i m = o (ell x i m) - ell x i m)
   (hY0 : ∀ o ∈ O, ∀ o' ∈ O, ε o = 1 -> ε o' = 1 -> ∀ (i : Fin 2) (c : Z5),
     (o (Y o' i 0) - Y o' i 0) - (o' (Y o i 0) - Y o i 0) = c • one -> c = 0)
   (hOc : ∀ o ∈ O, ∀ o' ∈ O, ∀ z ∈ Zof M π0 π1, o (o' z) = o' (o z)) :
   ∀ α ∈ autMf (DI I), ∀ α' ∈ autMf (DI I), α + α' = α' + α := by
 have tlift : ∀ α ∈ autMf (DI I), ∃ θ ∈ autMf (DI I), ∃ o ∈ O, ε o = 1 ∧
     (∀ z : M, (z : B) ∈ Zof M π0 π1 -> ((θ z : M) : B) = o z) ∧
     (∀ g : M, π0 (θ g : B) = π0 g ∧ π1 (θ g : B) = π1 g) ∧
     (∀ i m, ((θ ⟨x i m, I.x_mem i m⟩ : M) : B) = x i m + Y o i m) ∧
     ∃ t : Qc (DI I), (∀ z : M, (z : B) ∈ Zof M π0 π1 -> t.k z = 0) ∧ t.aut + θ = α := by
   intro α hα
   obtain ⟨-, o, ho, hε, hαZ⟩ := Qb2 I hα
   obtain ⟨-, o'', ho'', -, hα''Z⟩ := Qb2 I ((autMf (DI I)).neg_mem hα)
   have hunit : ∃ o' ∈ O, ∀ z ∈ Zof M π0 π1, o' (o z) = z ∧ o (o' z) = z := by
     refine ⟨o'', ho'', fun z hz => ⟨?_, ?_⟩⟩
     . have h1 := hαZ ⟨z, hz.1⟩ hz
       have h2 := hα''Z (α ⟨z, hz.1⟩) (mapsZ I hα _ hz)
       rw [<- h1, <- h2]
       show (((-α + α) ⟨z, hz.1⟩ : M) : B) = z
       rw [neg_add_cancel]; rfl
     . have h1 := hα''Z ⟨z, hz.1⟩ hz
       have h2 := hαZ ((-α) ⟨z, hz.1⟩) (mapsZ I ((autMf (DI I)).neg_mem hα) _ hz)
       rw [<- h1, <- h2]
       show (((α + -α) ⟨z, hz.1⟩ : M) : B) = z
       rw [add_neg_cancel]; rfl
   obtain ⟨hYZ, hYe⟩ := hY o ho hε
   have hrel : ∀ i m, (3 : Z5) • Y o i (m + 1) - Y o i m
       = o (ell x i m) - (3 : Z5) ^ 0 • ell x i (m + 0) := by
     intro i m; rw [hYe, pow_zero, one_smul, add_zero]
   obtain ⟨θ, hθ, hθZ, hθπ, hθx⟩ := Qjf I o ho hε hunit 0 (Y o) hYZ hrel
   obtain ⟨t, htZ, ht⟩ := Qbl I hα hθ (fun z hz => by rw [hαZ z hz, hθZ z hz])
   refine ⟨θ, hθ, o, ho, hε, hθZ, hθπ, fun i m => ?_, t, htZ, ht⟩
   rw [hθx, pow_zero, one_smul, add_zero]
 intro α hα α' hα'
 obtain ⟨θ, hθ, o, ho, hε, hθZ, hθπ, hθx, t, htZ, rfl⟩ := tlift α hα
 obtain ⟨θ', hθ', o', ho', hε', hθ'Z, hθ'π, hθ'x, t', ht'Z, rfl⟩ := tlift α' hα'
 have hθθ : θ + θ' = θ' + θ := by
   have hagree : ∀ z : M, (z : B) ∈ Zof M π0 π1 -> (((θ + θ') z : M) : B) = ((θ' + θ) z : M) := by
     intro z hz
     show ((θ (θ' z) : M) : B) = ((θ' (θ z) : M) : B)
     rw [hθZ _ (mapsZ I hθ' z hz), hθ'Z z hz, hθ'Z _ (mapsZ I hθ z hz), hθZ z hz]
     exact hOc o ho o' ho' z hz
   obtain ⟨s, hsZ, hs⟩ := Qbl I ((autMf (DI I)).add_mem hθ hθ') ((autMf (DI I)).add_mem hθ' hθ) hagree
   obtain ⟨c₀, c₁, hc⟩ := hTF s hsZ
   have hci : ∀ i : Fin 2, (if i = 0 then c₀ else c₁) = 0 := by
     intro i
     have hx := congrArg (fun e : AddAut M => ((e ⟨x i 0, I.x_mem i 0⟩ : M) : B)) hs
     have hYZo := (hY o ho hε).1
     have hYZo' := (hY o' ho' hε').1
     have e1 : (((θ + θ') ⟨x i 0, I.x_mem i 0⟩ : M) : B) = x i 0 + Y o i 0 + o (Y o' i 0) := by
       show ((θ (θ' ⟨x i 0, I.x_mem i 0⟩) : M) : B) = _
       have : θ' ⟨x i 0, I.x_mem i 0⟩ = ⟨x i 0, I.x_mem i 0⟩ + ⟨Y o' i 0, (hYZo' i 0).1⟩ :=
         Subtype.ext (by rw [hθ'x]; rfl)
       rw [this, map_add, AddSubgroup.coe_add, hθx, hθZ _ (hYZo' i 0)]
     have e2 : (((θ' + θ) ⟨x i 0, I.x_mem i 0⟩ : M) : B) = x i 0 + Y o' i 0 + o' (Y o i 0) := by
       show ((θ' (θ ⟨x i 0, I.x_mem i 0⟩) : M) : B) = _
       have : θ ⟨x i 0, I.x_mem i 0⟩ = ⟨x i 0, I.x_mem i 0⟩ + ⟨Y o i 0, (hYZo i 0).1⟩ :=
         Subtype.ext (by rw [hθx]; rfl)
       rw [this, map_add, AddSubgroup.coe_add, hθ'x, hθ'Z _ (hYZo i 0)]
     have e3 : (((s.aut + (θ' + θ)) ⟨x i 0, I.x_mem i 0⟩ : M) : B)
         = x i 0 + Y o' i 0 + o' (Y o i 0) + (if i = 0 then c₀ else c₁) • one := by
       show ((s.aut ((θ' + θ) ⟨x i 0, I.x_mem i 0⟩) : M) : B) = _
       have hπθ : ∀ g : M, π0 (((θ' + θ) g : M) : B) = π0 g ∧ π1 (((θ' + θ) g : M) : B) = π1 g := by
         intro g
         show π0 ((θ' (θ g) : M) : B) = π0 g ∧ π1 ((θ' (θ g) : M) : B) = π1 g
         rw [(hθ'π _).1, (hθ'π _).2, (hθπ g).1, (hθπ g).2]; exact ⟨rfl, rfl⟩
       rw [Qc.Qh, AddSubgroup.coe_add, hc, (hπθ _).1, (hπθ _).2, e2]
       show x i 0 + Y o' i 0 + o' (Y o i 0) + (c₀ * π0 (x i 0) + c₁ * π1 (x i 0)) • one = _
       rw [I.πx0, I.πx1]
       rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
       . simp
       . simp
     rw [e3, e1] at hx
     apply hY0 o ho o' ho' hε hε' i
     linear_combination (norm := module) (-1 : Z5) • hx
   have h0 := hci 0; have h1 := hci 1
   simp only [if_true, show (1 : Fin 2) ≠ 0 by decide, if_false] at h0 h1
   have hs0 : s.aut = 0 := by
     rw [Qc.Qcm]
     intro g; apply Subtype.ext; rw [hc, h0, h1]; simp
   rw [hs0, zero_add] at hs
   exact hs.symm
 obtain ⟨c₀, c₁, hc⟩ := hTF t htZ
 obtain ⟨d₀, d₁, hd⟩ := hTF t' ht'Z
 have ct : ∀ β ∈ autMf (DI I), t.aut + β = β + t.aut := fun β hβ => Qge I t hc hβ
 have ct' : ∀ β ∈ autMf (DI I), t'.aut + β = β + t'.aut := fun β hβ => Qge I t' hd hβ
 have e1 : t.aut + θ + (t'.aut + θ') = (t.aut + t'.aut) + (θ + θ') := by
   rw [add_assoc, <- add_assoc θ, <- ct' θ hθ, add_assoc, add_assoc]
 have e2 : t'.aut + θ' + (t.aut + θ) = (t'.aut + t.aut) + (θ' + θ) := by
   rw [add_assoc, <- add_assoc θ', <- ct θ' hθ', add_assoc, add_assoc]
 rw [e1, e2, hθθ, ct t'.aut (Qc.Qnf t')]
lemma Ql5 (k : M →+ M) (v : M) :
   ((k ⟨half • (v : B), I.half_mem _ v.2⟩ : M) : B) = half • ((k v : M) : B) := by
 set w : M := ⟨half • (v : B), I.half_mem _ v.2⟩
 have h2 : (2 : ℕ) • w = v := by
   apply Subtype.ext
   simp only [w, AddSubgroup.coe_nsmul]
   rw [<- Nat.cast_smul_eq_nsmul Z5, smul_smul]; norm_num [Q0]
 have := congrArg (fun u : M => ((k u : M) : B)) h2
 simp only [map_nsmul, AddSubgroup.coe_nsmul] at this
 rw [<- this, <- Nat.cast_smul_eq_nsmul Z5, smul_smul]
 norm_num [mul_comm half 2, Q0]
lemma Qki (k : M →+ M) {c : Z5} (hc : IsR c) (v : M) :
   ((k ⟨c • (v : B), R_mem I hc v.2⟩ : M) : B) = c • ((k v : M) : B) := by
 obtain ⟨e, n, rfl⟩ := hc
 set w : M := ⟨(n : Z5) • (v : B), by rw [Int.cast_smul_eq_zsmul]; exact M.zsmul_mem v.2 n⟩
 have hn : ((k w : M) : B) = (n : Z5) • ((k v : M) : B) := by
   have e1 : w = n • v := by apply Subtype.ext; simp [w, Int.cast_smul_eq_zsmul]
   rw [e1, map_zsmul, AddSubgroup.coe_zsmul, Int.cast_smul_eq_zsmul]
 have hh : ∀ j : ℕ, ((k ⟨half ^ j • (w : B), Qr I j w.2⟩ : M) : B) = half ^ j • ((k w : M) : B) := by
   intro j
   induction j with
   | zero => simp
   | succ j ih =>
     have e2 : (⟨half ^ (j + 1) • (w : B), Qr I (j + 1) w.2⟩ : M)
         = ⟨half • ((⟨half ^ j • (w : B), Qr I j w.2⟩ : M) : B), I.half_mem _ (Qr I j w.2)⟩ := by
       apply Subtype.ext; simp only; rw [pow_succ', mul_smul]
     rw [e2, Ql5 I, ih, <- mul_smul, <- pow_succ']
 have e3 : (⟨(half ^ e * n) • (v : B), R_mem I ⟨e, n, rfl⟩ v.2⟩ : M) = ⟨half ^ e • (w : B), Qr I e w.2⟩ := by
   apply Subtype.ext; simp only [w]; rw [mul_smul]
 rw [e3, hh, hn, <- mul_smul]
lemma Qku (Dp : AddSubgroup Z5)
   (hD : ∀ u : B, (∀ m : ℕ, ∃ w ∈ Zof M π0 π1, u = (3 : Z5) ^ m • w) -> ∃ c ∈ Dp, u = c • one)
   (t : Qc (DI I)) (htZ : ∀ z : M, (z : B) ∈ Zof M π0 π1 -> t.k z = 0) :
   ∃ c₀ ∈ Dp, ∃ c₁ ∈ Dp, ∀ g : M, ((t.k g : M) : B) = (c₀ * π0 g + c₁ * π1 g) • one := by
 have hkZ : ∀ h : M, ((t.k h : M) : B) ∈ Zof M π0 π1 := fun h => (rad_iff I _).mp (fun y => t.rad h y)
 have hpow : ∀ i m, ((t.k ⟨x i 0, I.x_mem i 0⟩ : M) : B) = (3 : Z5) ^ m • ((t.k ⟨x i m, I.x_mem i m⟩ : M) : B) := by
   intro i m
   set u : M := (3 ^ m : ℕ) • (⟨x i m, I.x_mem i m⟩ : M) - ⟨x i 0, I.x_mem i 0⟩
   have hu : (u : B) ∈ Zof M π0 π1 := by
     refine ⟨u.2, ?_, ?_⟩ <;>
     . simp only [u, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, map_sub, map_nsmul, I.πx0, I.πx1]
       split_ifs <;> simp [nsmul_eq_mul, mul_comm, Qf]
   have h0 := htZ u hu
   simp only [u, map_sub, map_nsmul, sub_eq_zero] at h0
   rw [<- h0, AddSubgroup.coe_nsmul, <- Nat.cast_smul_eq_nsmul Z5]
   push_cast; rfl
 have hc : ∀ i, ∃ c ∈ Dp, ((t.k ⟨x i 0, I.x_mem i 0⟩ : M) : B) = c • one :=
   fun i => hD _ (fun m => ⟨_, hkZ _, hpow i m⟩)
 obtain ⟨c₀, h₀, e₀⟩ := hc 0
 obtain ⟨c₁, h₁, e₁⟩ := hc 1
 refine ⟨c₀, h₀, c₁, h₁, fun g => ?_⟩
 obtain ⟨r, hr0, hr1⟩ := I.R g g.2
 set a₀ := (3 : Z5) ^ r * π0 g
 set a₁ := (3 : Z5) ^ r * π1 g
 have hxr : ∀ i, ((t.k ⟨x i r, I.x_mem i r⟩ : M) : B) = inv3 ^ r • ((t.k ⟨x i 0, I.x_mem i 0⟩ : M) : B) := by
   intro i
   rw [hpow i r, smul_smul, Qf, one_smul]
 set v₀ : M := ⟨a₀ • x 0 r, R_mem I hr0 (I.x_mem 0 r)⟩
 set v₁ : M := ⟨a₁ • x 1 r, R_mem I hr1 (I.x_mem 1 r)⟩
 have h3r : (3 : Z5) ^ r * inv3 ^ r = 1 := by rw [mul_comm]; exact Qf r
 have hz : ((g - v₀ - v₁ : M) : B) ∈ Zof M π0 π1 := by
   refine ⟨(g - v₀ - v₁).2, ?_, ?_⟩
   . simp only [v₀, v₁, AddSubgroup.coe_sub, map_sub, map_smul, smul_eq_mul, I.πx0, I.πx1]
     simp only [Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, sub_zero, a₀]
     linear_combination (-(π0 (g : B))) * h3r
   . simp only [v₀, v₁, AddSubgroup.coe_sub, map_sub, map_smul, smul_eq_mul, I.πx0, I.πx1]
     simp only [Fin.isValue, ↓reduceIte, zero_ne_one, mul_zero, sub_zero, a₁]
     linear_combination (-(π1 (g : B))) * h3r
 have hg : g = (g - v₀ - v₁) + v₀ + v₁ := by abel
 have hk := congrArg (fun h : M => ((t.k h : M) : B)) hg
 simp only [map_add, AddSubgroup.coe_add, htZ _ hz, AddSubgroup.coe_zero, zero_add] at hk
 have hv0 : ((t.k v₀ : M) : B) = a₀ • ((t.k ⟨x 0 r, I.x_mem 0 r⟩ : M) : B) :=
   Qki I t.k hr0 ⟨x 0 r, I.x_mem 0 r⟩
 have hv1 : ((t.k v₁ : M) : B) = a₁ • ((t.k ⟨x 1 r, I.x_mem 1 r⟩ : M) : B) :=
   Qki I t.k hr1 ⟨x 1 r, I.x_mem 1 r⟩
 rw [hk, hv0, hv1, hxr 0, hxr 1, e₀, e₁, smul_smul, smul_smul, smul_smul,
   smul_smul, <- add_smul]
 congr 1
 simp only [a₀, a₁]
 have h3 : (3 : Z5) ^ r * inv3 ^ r = 1 := by rw [mul_comm]; exact Qf r
 linear_combination (c₀ * π0 g + c₁ * π1 g) * h3
end CommSec
end S1Red
namespace Inst
open Template TemplateF TemplateM FinalX CC S2R Chars Avg YS Sig2 Rig S1Red Assembly
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
 (T : ℕ × Quotient sX -> Z5) (π : Idx Xs -> Z5)
abbrev ZZ : AddSubgroup Fx := Zc (cdata hd hd1) T π
lemma Qnz (a : Pt2) (f : Fx) : trX a f = sig a f := rfl
lemma Qh6 {v : Fx} (hv : v ∈ ZB) : v ∈ ZZ hd hd1 T π :=
 Qfu T π (ZB_le (cdata hd hd1) T hv)
lemma O_ZZ {o : EF} (ho : o ∈ Os d) {v : Fx} (hv : v ∈ ZZ hd hd1 T π) : o v ∈ ZZ hd hd1 T π :=
 O_Zc (Qcu hd hd1) T π ho hv
lemma Qso {c : Z5} (hc : c ∈ Coef.Lam) : scal c ∈ Os d :=
 Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))
lemma zhyp : ZHypX Coef.Lam (ZZ hd hd1 T π) where
 per := fun z hz i y => by
   have := Qih (cdata hd hd1) T π hz (y.1 + Qb i, y.2) y ⟨rfl, by
     rw [add_sub_cancel_left]; exact AddSubgroup.subset_closure (by fin_cases i <;> simp)⟩
   exact this
 half := fun z hz => by
   have := O_ZZ hd hd1 T π (Qso Qb0) hz
   simpa [scal] using this
 trans := fun a z hz => by rw [Qnz]; exact O_ZZ hd hd1 T π (Ql hd a) hz
 ZT_le := fun z hz => Qh6 hd hd1 T π (pb_ZB (Qcj hz))
abbrev MM : AddSubgroup Fx := MfX Coef.Lam (ZZ hd hd1 T π)
abbrev sl (i : Fin 2) : Fx →ₗ[Z5] Z5 := slX (0 : Jx) i
lemma Qo {g : Fx} : g ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1) ↔ g ∈ ZZ hd hd1 T π := by
 constructor
 . rintro ⟨hg, h0, h1⟩
   exact Qr1 (0 : Jx) (zhyp hd hd1 T π) Qb0 hg h0 h1
 . intro hg
   exact ⟨AddSubgroup.mem_sup_left hg, Qcf (0 : Jx) (zhyp hd hd1 T π) hg 0,
     Qcf (0 : Jx) (zhyp hd hd1 T π) hg 1⟩
lemma Qpz (i : Fin 2) : sl i (oneX : Fx) = 0 := by
 simp [sl, slX, oneX]
lemma sl_xX (i j : Fin 2) (m : ℕ) : sl i (xX j m) = if j = i then inv3 ^ m else 0 := by
 show slX (0 : Jx) i (pb (xm j m)) = _
 rw [Qfe, Qba]
 by_cases h : j = i
 . subst h; simp
 . rw [if_neg (Ne.symm h), if_neg h]
lemma Qop
   (hcorner : ∀ φ : ZZ hd hd1 T π →+ ZZ hd hd1 T π, ∃ o ∈ Os d, ∀ y : ZZ hd hd1 T π,
     ((φ y : ZZ hd hd1 T π) : Fx) = o y)
   (φ : Zof (MM hd hd1 T π) (sl 0) (sl 1) →+ Zof (MM hd hd1 T π) (sl 0) (sl 1)) :
   ∃ o ∈ Os d, ∀ z, ((φ z : Zof (MM hd hd1 T π) (sl 0) (sl 1)) : Fx) = o z := by
 let ψ : ZZ hd hd1 T π →+ ZZ hd hd1 T π :=
   { toFun := fun z => ⟨(φ ⟨z, (Qo hd hd1 T π).mpr z.2⟩ : Fx), (Qo hd hd1 T π).mp (φ _).2⟩
     map_zero' := by
       apply Subtype.ext
       have : (⟨((0 : ZZ hd hd1 T π) : Fx), (Qo hd hd1 T π).mpr (0 : ZZ hd hd1 T π).2⟩ :
         Zof (MM hd hd1 T π) (sl 0) (sl 1)) = 0 := rfl
       simp only [this, map_zero]; rfl
     map_add' := fun a b => by
       apply Subtype.ext
       have : (⟨((a + b : ZZ hd hd1 T π) : Fx), (Qo hd hd1 T π).mpr (a + b).2⟩ :
         Zof (MM hd hd1 T π) (sl 0) (sl 1)) = ⟨a, (Qo hd hd1 T π).mpr a.2⟩ + ⟨b, (Qo hd hd1 T π).mpr b.2⟩ := rfl
       simp only [this, map_add]; rfl }
 obtain ⟨o, ho, hφ⟩ := hcorner ψ
 refine ⟨o, ho, fun z => ?_⟩
 have := hφ ⟨z, (Qo hd hd1 T π).mp z.2⟩
 exact this
variable {T π}
lemma iface
   (hcorner : ∀ φ : ZZ hd hd1 T π →+ ZZ hd hd1 T π, ∃ o ∈ Os d, ∀ y : ZZ hd hd1 T π,
     ((φ y : ZZ hd hd1 T π) : Fx) = o y)
   (hT : AlgebraicIndependent K0 (fun k => (T k : Q5)))
   (hπ : AlgebraicIndependent (Wall T) (fun j => (π j : Q5)))
   (hx : AlgebraicIndependent ℚ (xfam T π)) {y : (ℕ × Quotient sX) ⊕ Idx Xs -> ℚ_[3]}
   (hy : AlgebraicIndependent ℚ y) (hyn : ∀ i, ‖y i‖ ≤ 1)
   (hdn : ∀ t, d t ≠ 1 -> ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
     ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = d t (ellX i m) - ellX i m) :
   Iface (MM hd hd1 T π) (sl 0) (sl 1) (oneX : Fx) xX (Os d) eps where
 half_mem := Qqt (zhyp hd hd1 T π) Qb0
 const_mem := Qlg (zhyp hd hd1 T π)
 π0_one := Qpz 0
 π1_one := Qpz 1
 rat := Qrz (0 : Jx) (zhyp hd hd1 T π)
 Qdb := fun c h => Qr0 ((0 : Pt2), (0 : Jx)) c h
 x_mem := fun i m => Qoa (zhyp hd hd1 T π) i m
 πx0 := fun i m => sl_xX 0 i m
 πx1 := fun i m => sl_xX 1 i m
 R := MfX_R (0 : Jx) (zhyp hd hd1 T π)
 O_Z := fun o ho z hz => (Qo hd hd1 T π).mpr (O_ZZ hd hd1 T π ho ((Qo hd hd1 T π).mp hz))
 ε_one := fun o ho => (Qbn (Os_pz hd hd1 o ho)).2
 Qgp := Qop hd hd1 T π hcorner
 rigid := fun o ho s b hb yh hyh hrel =>
   Qrb hd hd1 hx hy hyn hT hπ hdn ho s b hb yh (fun i m => (Qo hd hd1 T π).mp (hyh i m)) hrel
def ptOf (a : ℚ × ℚ) (h : Psi2 a) : Pt2 := (⟨a.1, h.1⟩, ⟨a.2, h.2⟩)
def σR (a : ℚ × ℚ) : EF := by
 classical exact if h : Psi2 a then sig (ptOf a h) else 0
lemma σR_of {a : ℚ × ℚ} (h : Psi2 a) : σR a = sig (ptOf a h) := by simp [σR, h]
lemma int5 {d : Z5} {a : ℚ} (hda : (d : Q5) = a) {k : ℕ} {n : ℤ} (hn : a * 5 ^ k = n) :
   ∃ m : ℤ, a = m := by
 have hle : ‖((n : ℚ) : Q5)‖ ≤ (5 : ℝ) ^ (-(k : ℤ)) := by
   rw [<- hn]; push_cast
   rw [norm_mul, norm_pow, <- hda]
   have h5 : ‖(5 : Q5)‖ = (5 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 5)
   rw [h5, zpow_neg, zpow_natCast, inv_pow]
   calc ‖(d : Q5)‖ * ((5 : ℝ) ^ k)⁻¹ ≤ 1 * ((5 : ℝ) ^ k)⁻¹ :=
         mul_le_mul_of_nonneg_right (PadicInt.norm_le_one d) (by positivity)
     _ = ((5 : ℝ) ^ k)⁻¹ := one_mul _
 have hle' : ‖((n : ℤ) : Q5)‖ ≤ ((5 : ℕ) : ℝ) ^ (-(k : ℤ)) := by
   have : ((n : ℚ) : Q5) = ((n : ℤ) : Q5) := by push_cast; rfl
   rw [<- this]; exact_mod_cast hle
 obtain ⟨m, hm⟩ := (Padic.norm_int_le_pow_iff_dvd n k).mp hle'
 refine ⟨m, ?_⟩
 have h5 : (5 : ℚ) ^ k ≠ 0 := by positivity
 apply mul_right_cancel₀ h5
 rw [hn, hm]; push_cast; ring
variable (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f) (h0 : ∀ N, H0 (d := d) N)
lemma Qn0 {I : Iface (MM hd hd1 T π) (sl 0) (sl 1) (oneX : Fx) xX (Os d) eps} {θ : AddAut (MM hd hd1 T π)}
   (hθ : θ ∈ autMf (DI I)) {o : EF}
   (hθZ : ∀ z : MM hd hd1 T π, (z : Fx) ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1) -> ((θ z : MM hd hd1 T π) : Fx) = o z) :
   ∀ n : ℕ, ∀ z : MM hd hd1 T π, (z : Fx) ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1) →
     (((n • θ) z : MM hd hd1 T π) : Fx) = (o ^ n) z := by
 intro n
 induction n with
 | zero => intro z _; simp
 | succ n ih =>
   intro z hz
   rw [succ_nsmul, AddAut.add_apply, ih _ (mapsZ I hθ z hz), hθZ z hz, pow_succ, Module.End.mul_apply]
include hd in
lemma Qp0 (hT : AlgebraicIndependent K0 (fun k => (T k : Q5))) {o : EF}
   (ho : o ∈ Os d) (h : ∀ z ∈ ZZ hd hd1 T π, o z = 0) : ∀ f, Inv sX f -> o f = 0 := by
 intro f hf
 have he : e T 0 ∈ ZZ hd hd1 T π := Qfu T π (e_mem (cdata hd hd1) T 0)
 exact GenL.kills sX (fun c => T (0, c)) (Qc3 hT 0) (o := fun f => o f)
   (Qe0 (Qdd hd o ho)) (h _ he) hf
include hd in
lemma Ql6 (hT : AlgebraicIndependent K0 (fun k => (T k : Q5))) {o o' : EF}
   (ho : o ∈ Os d) (ho' : o' ∈ Os d) (h : ∀ z ∈ ZZ hd hd1 T π, o z = o' z) : EqI o o' := by
 have := Qp0 hd hd1 (π := π) hT ((Os d).sub_mem ho ho') (fun z (hz : z ∈ ZZ hd hd1 T π) => by
   simp only [LinearMap.sub_apply, h z hz, sub_self])
 intro f hf
 have h2 := this f hf
 simp only [LinearMap.sub_apply, sub_eq_zero] at h2
 exact h2
lemma tlift (I : Iface (MM hd hd1 T π) (sl 0) (sl 1) (oneX : Fx) xX (Os d) eps)
   (hdn : ∀ t, d t ≠ 1 -> ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
     ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = d t (ellX i m) - ellX i m)
   {v : EF} (hv : v ∈ Os d) (hv1 : v (fun _ => 1) = fun _ => 1)
   (he : ∃ e ∈ Os d, EqI (e * v) 1) :
   ∃ θ ∈ autMf (DI I), ∀ z : MM hd hd1 T π, (z : Fx) ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1) →
     ((θ z : MM hd hd1 T π) : Fx) = v z := by
 have hev : eps v = 1 := Qcw (by rw [hv1, one_smul])
 obtain ⟨y, hyZB, hye⟩ := Qca hd hd1 hdn v hv
 obtain ⟨e, heO, hev'⟩ := he
 have hunit : ∃ o' ∈ Os d, ∀ z ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1), o' (v z) = z ∧ v (o' z) = z := by
   refine ⟨e, heO, fun z hz => ?_⟩
   have hzI : Inv sX z := Qih (cdata hd hd1) T π ((Qo hd hd1 T π).mp hz)
   have h1 : (e * v) z = z := hev' z hzI
   refine ⟨h1, ?_⟩
   rw [<- Module.End.mul_apply, Qn hd _ hv _ heO]; exact h1
 have hrel : ∀ i m, (3 : Z5) • y i (m + 1) - y i m = v (ell xX i m) - (3 : Z5) ^ 0 • ell xX i (m + 0) := by
   intro i m
   rw [pow_zero, one_smul, add_zero]
   have := hye i m
   rw [hev, one_smul] at this
   exact this
 obtain ⟨θ, hθ, hθZ, -, -⟩ := Qjf I v hv hev hunit 0 y
   (fun i m => (Qo hd hd1 T π).mpr (Qh6 hd hd1 T π (hyZB i m))) hrel
 exact ⟨θ, hθ, hθZ⟩
lemma Qrc (hx : AlgebraicIndependent ℚ (xfam T π)) {y : (ℕ × Quotient sX) ⊕ Idx Xs -> ℚ_[3]}
   (hy : AlgebraicIndependent ℚ y) (hyn : ∀ i, ‖y i‖ ≤ 1) (u : Fx)
   (hu : ∀ m : ℕ, ∃ w ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1), u = (3 : Z5) ^ m • w) :
   ∃ c ∈ Dp (cdata hd hd1) T π, u = c • (oneX : Fx) := by
 have hu' : ∀ N : ℕ, ∃ w ∈ ZZ hd hd1 T π, u = (3 : Z5) ^ N • w := fun N => by
   obtain ⟨w, hw, h⟩ := hu N; exact ⟨w, (Qo hd hd1 T π).mp hw, h⟩
 have hconst := Qhx (Qcu hd hd1) hx hy hyn p0 hu'
 refine ⟨u p0, ?_, funext fun x => by simp [oneX, hconst x]⟩
 apply Qms T π (Qcu hd hd1) (fun c hc => Qc4 hd hd1 hc)
 intro m
 obtain ⟨w, hw, huw⟩ := hu' m
 refine ⟨w, hw, ?_⟩
 rw [<- huw]; funext x; simp [CC.one, hconst x]
def ψR (a : ℚ × ℚ) : AddAut (MM hd hd1 T π) := by
 classical exact if h : Psi2 a then trAut (zhyp hd hd1 T π) Qb0 (ptOf a h) else 0
lemma ψR_of {a : ℚ × ℚ} (h : Psi2 a) : ψR hd hd1 a = trAut (zhyp hd hd1 T π) Qb0 (ptOf a h) := by
 simp [ψR, h]
lemma Qi6 (g : Pt2) : ptOf (coord 0 g, coord 1 g) ⟨Qg 0 g, Qg 1 g⟩ = g := by
 apply Prod.ext <;> apply Subtype.ext <;> rfl
include hdu h0 in
lemma Qt4 (I : Iface (MM hd hd1 T π) (sl 0) (sl 1) (oneX : Fx) xX (Os d) eps)
   (hT : AlgebraicIndependent K0 (fun k => (T k : Q5)))
   (hx : AlgebraicIndependent ℚ (xfam T π)) {y : (ℕ × Quotient sX) ⊕ Idx Xs -> ℚ_[3]}
   (hy : AlgebraicIndependent ℚ y) (hyn : ∀ i, ‖y i‖ ≤ 1)
   (hdn : ∀ t, d t ≠ 1 -> ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
     ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = d t (ellX i m) - ellX i m)
   (HR : ∀ u ∈ Os d, u (fun _ => 1) = (fun _ => 1) -> (∃ e ∈ Os d, EqI (e * u) 1) -> ∀ n : ℕ, 1 ≤ n →
     ∃ v ∈ Os d, v (fun _ => 1) = (fun _ => 1) ∧ (∃ e ∈ Os d, EqI (e * v) 1) ∧
       ∃ g : Pt2, EqI (v ^ n) (u * sig g)) :
   Qo4 I (Dp (cdata hd hd1) T π) σR (ψR hd hd1) := by
 have hπi : Function.Injective π := by
   have := (hx.comp Sum.inr Sum.inr_injective).injective
   intro a b hab
   exact this (by simp [xfam, hab])
 have hTF : ∀ t : Qc (DI I), (∀ z : MM hd hd1 T π, (z : Fx) ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1) -> t.k z = 0) →
     ∃ c₀ ∈ Dp (cdata hd hd1) T π, ∃ c₁ ∈ Dp (cdata hd hd1) T π,
       ∀ g : MM hd hd1 T π, ((t.k g : MM hd hd1 T π) : Fx) = (c₀ * sl 0 g + c₁ * sl 1 g) • (oneX : Fx) :=
   fun t htZ => Qku I _ (Qrc hd hd1 hx hy hyn) t htZ
 have hone : ∀ o ∈ Os d, eps o = 1 -> o (fun _ => 1) = fun _ => 1 := fun o ho hε => by
   rw [(Qbn (Os_pz hd hd1 o ho)).2, hε, one_smul]
 have hZinv : ∀ z ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1), Inv sX z :=
   fun z hz => Qih (cdata hd hd1) T π ((Qo hd hd1 T π).mp hz)
 have hunitE : ∀ θ ∈ autMf (DI I), ∀ o ∈ Os d, (∀ z : MM hd hd1 T π, (z : Fx) ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1) →
     ((θ z : MM hd hd1 T π) : Fx) = o z) -> ∃ e ∈ Os d, EqI (e * o) 1 := by
   intro θ hθ o ho hθZ
   obtain ⟨-, o'', ho'', -, hθ''Z⟩ := Qb2 I ((autMf (DI I)).neg_mem hθ)
   refine ⟨o'', ho'', Ql6 hd hd1 (π := π) hT ((Os d).mul_mem ho'' ho) (Os d).one_mem (fun z hz => ?_)⟩
   have hzZ := (Qo hd hd1 T π).mpr hz
   have h1 := hθZ ⟨z, hzZ.1⟩ hzZ
   have h2 := hθ''Z (θ ⟨z, hzZ.1⟩) (mapsZ I hθ _ hzZ)
   rw [Module.End.mul_apply, <- h1, <- h2]
   show (((-θ + θ) ⟨z, hzZ.1⟩ : MM hd hd1 T π) : Fx) = z
   rw [neg_add_cancel]; rfl
 refine
   { Qd2 := fun c hc q hq => Qd2 T π hc hq
     Qd3 := fun n => Qd3 T π (Qcu hd hd1) n
     Qij := fun c hc => AddSubgroup.mem_sup_left (Qij T π hc)
     Dp_int5 := fun c _ a k hca hn => by obtain ⟨n, hn⟩ := hn; exact int5 hca hn
     Qfc := fun c hc => Qfc T π (Qcu hd hd1) hc
     Qfd := Qfd T π (Qcu hd hd1) hπi
     O_count := Qd4 d
     twist_form := hTF
     ψ_mem := fun a ha => by
       rw [ψR_of hd hd1 ha]; exact Qpe (0 : Jx) (zhyp hd hd1 T π) Qb0 _ _ _ _ _ _
     ψ_Z := fun a ha z _ => by rw [ψR_of hd hd1 ha, σR_of ha]; rfl
     ψ_add := fun a b ha hb => by
       rw [ψR_of hd hd1 ha, ψR_of hd hd1 hb, ψR_of hd hd1 (Qqg ha hb), <- Qpc]
       congr 1
     ψ_int := fun n₀ n₁ g => by
       rw [ψR_of hd hd1 (Qhr n₀ n₁)]
       have e : ptOf ((n₀ : ℚ), (n₁ : ℚ)) (Qhr n₀ n₁) = n₀ • Qb 0 + n₁ • Qb 1 := by
         apply Prod.ext <;> apply Subtype.ext <;> simp [ptOf, Qb]
       rw [e]
       exact Qpd (0 : Jx) (zhyp hd hd1 T π) Qb0 n₀ n₁ g
     σ_triv := fun a ha h => by
       have htr := Qqu (Λ := Coef.Lam) (((0 : Pt2), (0 : Jx)) : Xs) (ptOf a ha) (fun z hz => by
         rw [Qnz, <- σR_of ha]
         exact h ⟨_, AddSubgroup.mem_sup_left ((zhyp hd hd1 T π).ZT_le z hz)⟩
           ((Qo hd hd1 T π).mpr ((zhyp hd hd1 T π).ZT_le z hz)))
       obtain ⟨n₀, h₀⟩ := htr 0
       obtain ⟨n₁, h₁⟩ := htr 1
       exact ⟨n₀, n₁, Prod.ext h₀ h₁⟩
     H := fun θ hθ n hn hnθ => by
       obtain ⟨-, o, ho, hε, hθZ⟩ := Qb2 I hθ
       have hpow : ∀ z ∈ ZZ hd hd1 T π, (o ^ n) z = (1 : EF) z := by
         intro z hz
         have hzZ := (Qo hd hd1 T π).mpr hz
         rw [<- Qn0 hd hd1 hθ hθZ n ⟨z, hzZ.1⟩ hzZ, hnθ ⟨z, hzZ.1⟩ hzZ]; rfl
       have hEq := Ql6 hd hd1 (π := π) hT ((Os d).pow_mem ho n) (Os d).one_mem hpow
       obtain ⟨g, hg⟩ := H_S2 hd hd1 hdu h0 ho (hone o ho hε) (by omega) hEq
       refine ⟨(coord 0 g, coord 1 g), ⟨Qg 0 g, Qg 1 g⟩, fun z hz => ?_⟩
       rw [hθZ z hz, σR_of ⟨Qg 0 g, Qg 1 g⟩, Qi6, hg z (hZinv z hz)]
     div := fun θ hθ n hn => by
       obtain ⟨-, o, ho, hε, hθZ⟩ := Qb2 I hθ
       obtain ⟨v, hv, hv1, hve, g, hg⟩ := HR o ho (hone o ho hε) (hunitE θ hθ o ho hθZ) n hn
       obtain ⟨θ', hθ', hθ'Z⟩ := tlift hd hd1 I hdn hv hv1 hve
       refine ⟨θ', hθ', (coord 0 g, coord 1 g), ⟨Qg 0 g, Qg 1 g⟩, fun z hz => ?_⟩
       rw [Qn0 hd hd1 hθ' hθ'Z n z hz, hg z (hZinv z hz), Module.End.mul_apply, AddAut.add_apply]
       have hψ : (((ψR hd hd1 (coord 0 g, coord 1 g)) z : MM hd hd1 T π) : Fx) = sig g z := by
         rw [ψR_of hd hd1 ⟨Qg 0 g, Qg 1 g⟩, Qi6]; rfl
       have hψZ : ((ψR hd hd1 (coord 0 g, coord 1 g) z : MM hd hd1 T π) : Fx) ∈ Zof (MM hd hd1 T π) (sl 0) (sl 1) := by
         rw [hψ]
         exact (Qo hd hd1 T π).mpr (O_ZZ hd hd1 T π (Ql hd g) ((Qo hd hd1 T π).mp hz))
       rw [hθZ _ hψZ, hψ]
     comm := by
       classical
       let Y : EF -> Fin 2 -> ℕ -> Fx := fun o =>
         if h : o ∈ Os d then Classical.choose (Qca hd hd1 hdn o h) else fun _ _ => 0
       have hYs : ∀ o (ho : o ∈ Os d), YSys o (Y o) := fun o ho => by
         simp only [Y, dif_pos ho]; exact Classical.choose_spec (Qca hd hd1 hdn o ho)
       refine Qsn I (fun t ht => ?_) Y (fun o ho hε => ⟨fun i m => ?_, fun i m => ?_⟩) ?_ ?_
       . obtain ⟨c₀, -, c₁, -, h⟩ := hTF t ht; exact ⟨c₀, c₁, h⟩
       . exact (Qo hd hd1 T π).mpr (Qh6 hd hd1 T π ((hYs o ho).1 i m))
       . have := (hYs o ho).2 i m; rw [hε, one_smul] at this; exact this
       . intro o ho o' ho' hε hε' i c hc
         have hp := Qi5 (Os_pz hd hd1 o ho) (hone o ho hε)
         have hp' := Qi5 (Os_pz hd hd1 o' ho') (hone o' ho' hε')
         have h1 := (hp _ ((hYs o' ho').1 i 0)).2 0
         have h2 := (hp' _ ((hYs o ho).1 i 0)).2 0
         have h3 : S2R.slice ((o (Y o' i 0) - Y o' i 0) - (o' (Y o i 0) - Y o i 0)) 0 ∈ L0 := by
           have : S2R.slice ((o (Y o' i 0) - Y o' i 0) - (o' (Y o i 0) - Y o i 0)) 0
               = (S2R.slice (o (Y o' i 0)) 0 - S2R.slice (Y o' i 0) 0)
                 - (S2R.slice (o' (Y o i 0)) 0 - S2R.slice (Y o i 0) 0) := rfl
           rw [this]; exact AddSubgroup.sub_mem _ h1 h2
         rw [hc] at h3
         have hs : S2R.slice (c • (oneX : Fx)) 0 = fun _ => c := by funext p; simp [S2R.slice, oneX]
         rw [hs] at h3
         exact Qq9 h3
       . exact fun o ho o' ho' z _ => by
           rw [<- Module.End.mul_apply, Qn hd _ ho _ ho', Module.End.mul_apply] }
include hd hd1 hdu h0 in
lemma Qi7
   (hdn : ∀ t, d t ≠ 1 -> ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
     ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = d t (ellX i m) - ellX i m)
   (HR : ∀ u ∈ Os d, u (fun _ => 1) = (fun _ => 1) -> (∃ e ∈ Os d, EqI (e * u) 1) -> ∀ n : ℕ, 1 ≤ n →
     ∃ v ∈ Os d, v (fun _ => 1) = (fun _ => 1) ∧ (∃ e ∈ Os d, EqI (e * v) 1) ∧
       ∃ g : Pt2, EqI (v ^ n) (u * sig g)) :
   ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* Multiplicative ℝ) := by
 obtain ⟨T, π, hx, hcorner⟩ := Qpm hd hd1
 obtain ⟨y, hy, hyn⟩ := Qqr (s := sX)
 have hT := hT_of hx
 have hπ := hπ_of hx
 have I := iface hd hd1 hcorner hT hπ hx hy hyn hdn
 exact Qdr I (Qt4 hd hd1 hdu h0 I hT hx hy hyn hdn HR)
end Inst
namespace Book
open Template TemplateF TemplateM FinalX CC S2R Chars Avg YS
def Qc6 (u : EF) : Prop :=
 ∃ Y : Fin 2 -> ℕ -> Fx, (∀ i m, Y i m ∈ ZB ∧ ∀ k, slice (Y i m) k ∈ L0) ∧
   ∀ i m, (3 : Z5) • Y i (m + 1) - Y i m = u (ellX i m) - ellX i m
def enum (S : Subring (EF)) : ℕ -> EF := by
 classical
 exact if h : Countable S then
   fun k => ((@exists_surjective_nat S ⟨0⟩ h).choose k : EF) else fun _ => 0
lemma Qp1 {S : Subring (EF)} (hS : Countable S) {w : EF}
   (hw : w ∈ S) : ∃ k, enum S k = w := by
 classical
 obtain ⟨k, hk⟩ := (@exists_surjective_nat S ⟨0⟩ hS).choose_spec ⟨w, hw⟩
 exact ⟨k, by simp only [enum, dif_pos hS]; rw [hk]⟩
def cand (D : ℕ -> EF) (N : ℕ) : EF :=
 enum (Ot D (Nat.unpair (Nat.unpair N).1).1) (Nat.unpair (Nat.unpair N).1).2
def Adm (D : ℕ -> EF) (N : ℕ) (w : EF) : Prop :=
 w (fun _ => 1) = (fun _ => 1) ∧ (∃ e ∈ Ot D N, EqI (e * w) 1) ∧
   (¬ ∃ v ∈ Ot D N, ∃ g : Pt2, EqI (v ^ 5) (w * sig g)) ∧ (∃ a : Pt2, Qc6 (w * sig a))
def next (D : ℕ -> EF) (N : ℕ) : EF := by
 classical
 exact if h : Adm D N (cand D N) then cand D N * sig (Classical.choose h.2.2.2) else 1
def Qv : ℕ -> ℕ -> EF
 | 0 => fun _ => 1
 | N + 1 => Function.update (Qv N) N (next (Qv N) N)
def dd (N : ℕ) : EF := next (Qv N) N
lemma Qds : ∀ N t, t < N -> Qv N t = dd t := by
 intro N
 induction N with
 | zero => intro t h; omega
 | succ N ih =>
   intro t ht
   simp only [Qv]
   rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
   . rw [Function.update_of_ne (by omega), ih t h]
   . rw [Function.update_self]; rfl
lemma Qf8 : ∀ N t, N ≤ t -> Qv N t = 1 := by
 intro N
 induction N with
 | zero => intro t _; rfl
 | succ N ih =>
   intro t ht
   simp only [Qv]
   rw [Function.update_of_ne (by omega), ih t (by omega)]
lemma Qrd {D D' : ℕ -> EF} {t : ℕ} (h : ∀ s < t, D s = D' s) : Ot D t = Ot D' t := by
 have hg : gensT D t = gensT D' t := by
   ext o
   simp only [gensT, Set.mem_union, Set.mem_setOf_eq, Set.mem_range]
   constructor
   . rintro ((h1 | h1) | ⟨s, hs, rfl⟩)
     . exact Or.inl (Or.inl h1)
     . exact Or.inl (Or.inr h1)
     . exact Or.inr ⟨s, hs, by unfold tw; rw [h s hs]⟩
   . rintro ((h1 | h1) | ⟨s, hs, rfl⟩)
     . exact Or.inl (Or.inl h1)
     . exact Or.inl (Or.inr h1)
     . exact Or.inr ⟨s, hs, by unfold tw; rw [h s hs]⟩
 simp only [Ot, hg]
lemma Qi8 {N t : ℕ} (h : t ≤ N) : Ot (Qv N) t = Ot dd t :=
 Qrd fun s hs => Qds N s (by omega)
lemma Qkj (N : ℕ) : (Nat.unpair (Nat.unpair N).1).1 ≤ N :=
 (Nat.unpair_left_le _).trans (Nat.unpair_left_le N)
lemma Qre (N : ℕ) : cand (Qv N) N = cand dd N := by
 simp only [cand, Qi8 (Qkj N)]
lemma Qn1 (N : ℕ) (w : EF) : Adm (Qv N) N w ↔ Adm dd N w := by
 simp only [Adm, Qi8 (le_refl N)]
lemma dd_eq (N : ℕ) : dd N = next dd N := by
 classical
 simp only [dd, next, Qre]
 by_cases h : Adm dd N (cand dd N)
 . rw [dif_pos ((Qn1 N _).mpr h), dif_pos h]
 . rw [dif_neg (fun h' => h ((Qn1 N _).mp h')), dif_neg h]
lemma Qej (N : ℕ) : (Adm dd N (cand dd N) ∧ ∃ a, Qc6 (cand dd N * sig a) ∧ dd N = cand dd N * sig a)
   ∨ (¬ Adm dd N (cand dd N) ∧ dd N = 1) := by
 classical
 by_cases h : Adm dd N (cand dd N)
 . refine Or.inl ⟨h, Classical.choose h.2.2.2, Classical.choose_spec h.2.2.2, ?_⟩
   rw [dd_eq]; simp only [next, dif_pos h]
 . refine Or.inr ⟨h, ?_⟩
   rw [dd_eq]; simp only [next, dif_neg h]
lemma Ql7 (N : ℕ) : cand dd N ∈ Ot dd N := by
 simp only [cand]
 by_cases hc : Countable (Ot dd (Nat.unpair (Nat.unpair N).1).1)
 . have := (@exists_surjective_nat _ ⟨0⟩ hc).choose (Nat.unpair (Nat.unpair N).1).2
   simp only [enum, dif_pos hc]
   exact Qq dd (Qkj N) ((@exists_surjective_nat _ ⟨0⟩ hc).choose _).2
 . simp only [enum, dif_neg hc]; exact (Ot dd N).zero_mem
lemma hd_dd : ∀ t, dd t ∈ Ot dd t := by
 intro N
 rcases Qej N with ⟨-, a, -, he⟩ | ⟨-, he⟩
 . rw [he]; exact (Ot dd N).mul_mem (Ql7 N) (Subring.subset_closure (Or.inl (Or.inr ⟨a, rfl⟩)))
 . rw [he]; exact (Ot dd N).one_mem
lemma Qfm : ∀ t, dd t (fun _ => 1) = fun _ => 1 := by
 intro N
 rcases Qej N with ⟨hA, a, -, he⟩ | ⟨-, he⟩
 . rw [he, Module.End.mul_apply]; simp only [sig, LinearMap.coe_mk, AddHom.coe_mk]; exact hA.1
 . rw [he]; rfl
lemma Qkk {N : ℕ} (h : dd N ≠ 1) : Adm dd N (cand dd N) ∧ ∃ a, Qc6 (cand dd N * sig a) ∧
   dd N = cand dd N * sig a := by
 rcases Qej N with h1 | ⟨-, he⟩
 . exact h1
 . exact absurd he h
lemma Qp2 : ∀ t, dd t ≠ 1 -> Qc6 (dd t) := by
 intro N h
 obtain ⟨-, a, hn, he⟩ := Qkk h
 rw [he]; exact hn
lemma h0_dd : ∀ N, H0 (d := dd) N := by
 intro N h y hy g hEq
 obtain ⟨hA, a, -, he⟩ := Qkk h
 apply hA.2.2.1
 refine ⟨y, hy, a + g, ?_⟩
 rw [he, mul_assoc, Qc5] at hEq
 exact hEq
lemma Qp3 : ∀ t, ∃ e ∈ Ot dd t, ∀ f, Inv sX f -> (e * dd t) f = f := by
 intro N
 rcases Qej N with ⟨hA, a, -, he⟩ | ⟨-, he⟩
 . obtain ⟨e, heO, hEq⟩ := hA.2.1
   refine ⟨sig (-a) * e, (Ot dd N).mul_mem (Subring.subset_closure (Or.inl (Or.inr ⟨-a, rfl⟩))) heO,
     fun f hf => ?_⟩
   rw [he]
   have hc : ∀ g ∈ Os dd, ∀ g' ∈ Os dd, g * g' = g' * g := Qn hd_dd
   have hw : cand dd N ∈ Os dd := Qm dd N (Ql7 N)
   have hsa : ∀ b, sig b ∈ Os dd := fun b => Ql hd_dd b
   have e1 : sig (-a) * e * (cand dd N * sig a) = (e * cand dd N) * (sig (-a) * sig a) := by
     letI := osCR hd_dd
     set X : Os dd := ⟨sig (-a), hsa _⟩
     set Y : Os dd := ⟨e, Qm dd N heO⟩
     set Z : Os dd := ⟨cand dd N, hw⟩
     set W : Os dd := ⟨sig a, hsa _⟩
     exact congrArg Subtype.val (show X * Y * (Z * W) = (Y * Z) * (X * W) by ring)
   rw [e1, Qc5, neg_add_cancel, Qcg, mul_one]
   exact hEq f hf
 . exact ⟨1, (Ot dd N).one_mem, fun f _ => by rw [he, one_mul]; rfl⟩
lemma Qt5 (N : ℕ) : ∀ t, Qv N t ∈ Ot (Qv N) t := by
 intro t
 by_cases h : t < N
 . rw [Qds N t h, Qi8 h.le]; exact hd_dd t
 . rw [Qf8 N t (by omega)]; exact (Ot _ t).one_mem
lemma Qsp (N : ℕ) : ∀ t, Qv N t (fun _ => 1) = fun _ => 1 := by
 intro t
 by_cases h : t < N
 . rw [Qds N t h]; exact Qfm t
 . rw [Qf8 N t (by omega)]; rfl
lemma Qsq (N : ℕ) : ∀ t, Qv N t ≠ 1 -> Qc6 (Qv N t) := by
 intro t ht
 by_cases h : t < N
 . rw [Qds N t h] at ht ⊢; exact Qp2 t ht
 . exact absurd (Qf8 N t (by omega)) ht
lemma Ql8 {N : ℕ} {w : EF} (hw : w ∈ Ot dd N) (hw1 : w (fun _ => 1) = fun _ => 1) :
   ∃ a, Qc6 (w * sig a) := by
 have hwO : w ∈ Os (Qv N) := Qm _ N (by rw [Qi8 le_rfl]; exact hw)
 exact Qpw (Qt5 N) (Qsp N) (Qsq N) hwO hw1
lemma Ql9 (t : ℕ) : Countable (Ot dd t) := by
 haveI := Qd4 dd
 exact Function.Injective.countable (f := fun x : Ot dd t => (⟨x.1, Qm dd t x.2⟩ : Os dd))
   (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
lemma Qho {v w e : EF} (hv : v ∈ Os dd) (hw : w ∈ Os dd) (he : e ∈ Os dd) {g : Pt2}
   (h5 : EqI (v ^ 5) (w * sig g)) (hew : EqI (e * w) 1) :
   ∃ e' ∈ Os dd, EqI (e' * v) 1 := by
 have hsig : ∀ b, sig b ∈ Os dd := fun b => Ql hd_dd b
 refine ⟨v ^ 4 * (sig (-g) * e), (Os dd).mul_mem ((Os dd).pow_mem hv 4) ((Os dd).mul_mem (hsig _) he), ?_⟩
 have e1 : v ^ 4 * (sig (-g) * e) * v = v ^ 5 * (sig (-g) * e) := by
   letI := osCR hd_dd
   set V : Os dd := ⟨v, hv⟩
   set X : Os dd := ⟨sig (-g) * e, (Os dd).mul_mem (hsig _) he⟩
   exact congrArg Subtype.val (show V ^ 4 * X * V = V ^ 5 * X by ring)
 have e2 : w * sig g * (sig (-g) * e) = e * w := by
   letI := osCR hd_dd
   set W : Os dd := ⟨w, hw⟩
   set S : Os dd := ⟨sig g, hsig _⟩
   set S' : Os dd := ⟨sig (-g), hsig _⟩
   set E : Os dd := ⟨e, he⟩
   have h1 : S * S' = 1 := Subtype.ext (by simp [S, S', Qc5, Qcg])
   have := congrArg Subtype.val (show W * S * (S' * E) = E * W * (S * S') by ring)
   rw [h1, mul_one] at this
   exact this
 rw [e1]
 refine Qp (Qs hd_dd h5 ((Os dd).mul_mem (hsig _) he)) ?_
 rw [e2]; exact hew
lemma root5 {w : EF} (hw : w ∈ Os dd) (hw1 : w (fun _ => 1) = fun _ => 1)
   (he : ∃ e ∈ Os dd, EqI (e * w) 1) :
   ∃ v ∈ Os dd, v (fun _ => 1) = (fun _ => 1) ∧ (∃ e ∈ Os dd, EqI (e * v) 1) ∧
     ∃ g : Pt2, EqI (v ^ 5) (w * sig g) := by
 obtain ⟨t0, ht0⟩ := Qev hd_dd hw
 obtain ⟨e, heO, hEq⟩ := he
 obtain ⟨t1, ht1⟩ := Qev hd_dd heO
 obtain ⟨k, hk⟩ := Qp1 (Ql9 t0) ht0
 set N := Nat.pair (Nat.pair t0 k) t1 with hN
 have hcand : cand dd N = w := by simp only [cand, hN, Nat.unpair_pair, hk]
 have ht0N : t0 ≤ N := (Nat.left_le_pair t0 k).trans (Nat.left_le_pair _ t1)
 have ht1N : t1 ≤ N := Nat.right_le_pair _ t1
 by_cases hA : ∃ v ∈ Ot dd N, ∃ g : Pt2, EqI (v ^ 5) (w * sig g)
 . obtain ⟨v, hvN, g, hg⟩ := hA
   have hv : v ∈ Os dd := Qm dd N hvN
   obtain ⟨ε, hεΛ, hε1, -⟩ := Os_pz hd_dd Qfm v hv
   have hpow1 : ∀ j : ℕ, (v ^ j) (fun _ => 1) = (ε ^ j) • fun _ => (1 : Z5) := by
     intro j
     induction j with
     | zero => simp
     | succ j ih => rw [pow_succ, Module.End.mul_apply, hε1, map_smul, ih, smul_smul, pow_succ, mul_comm]
   have hε5 : ε ^ 5 = 1 := by
     have := hg (fun _ => 1) (fun _ _ _ => rfl)
     rw [hpow1 5, Module.End.mul_apply] at this
     simp only [sig, LinearMap.coe_mk, AddHom.coe_mk] at this
     rw [hw1] at this
     have := congrFun this ((0 : Pt2), (0 : Jx))
     simpa using this
   have hscal_pow : ∀ (a : Z5) (j : ℕ), scal a ^ j = scal (a ^ j) := by
     intro a j; simp [scal, smul_pow]
   set v' := scal (ε ^ 4) * v with hv'def
   have hv' : v' ∈ Os dd := (Os dd).mul_mem (Qc4 hd_dd Qfm (Coef.Lam.pow_mem hεΛ 4)) hv
   have hv'5 : v' ^ 5 = v ^ 5 := by
     rw [hv'def, (Commute.mul_pow (Qbg (ε ^ 4) v) 5), hscal_pow, <- pow_mul,
       show 4 * 5 = 5 * 4 by norm_num, pow_mul, hε5, one_pow]
     simp [scal]
   have hv'1 : v' (fun _ => 1) = fun _ => 1 := by
     rw [hv'def, Module.End.mul_apply, hε1]
     simp only [scal, LinearMap.smul_apply, Module.End.one_apply, smul_smul]
     rw [<- pow_succ, hε5, one_smul]
   have hg' : EqI (v' ^ 5) (w * sig g) := by rw [hv'5]; exact hg
   exact ⟨v', hv', hv'1, Qho hv' hw heO hg' hEq, g, hg'⟩
 . have hAdm : Adm dd N (cand dd N) := by
     rw [hcand]
     exact ⟨hw1, ⟨e, Qq dd ht1N ht1, hEq⟩, hA, Ql8 (Qq dd ht0N ht0) hw1⟩
   rcases Qej N with ⟨-, a, -, hda⟩ | ⟨hnA, -⟩
   . have h5 : EqI (Tsh dd N ^ 5) (w * sig a) := Q7 (by rw [Qfz hd_dd N, hda, hcand])
     exact ⟨Tsh dd N, Qbf hd_dd N, Qnq Qfm N,
       Qho (Qbf hd_dd N) hw heO h5 hEq, a, h5⟩
   . exact absurd hAdm hnA
lemma Qrf (a : ℕ) {w : EF} (hw : w ∈ Os dd) (hw1 : w (fun _ => 1) = fun _ => 1)
   (he : ∃ e ∈ Os dd, EqI (e * w) 1) :
   ∃ v ∈ Os dd, v (fun _ => 1) = (fun _ => 1) ∧ (∃ e ∈ Os dd, EqI (e * v) 1) ∧
     ∃ g : Pt2, EqI (v ^ (5 ^ a)) (w * sig g) := by
 have hsig : ∀ b, sig b ∈ Os dd := fun b => Ql hd_dd b
 induction a with
 | zero => exact ⟨w, hw, hw1, he, 0, by rw [pow_zero, pow_one, Qcg, mul_one]; exact Q7 rfl⟩
 | succ a ih =>
   obtain ⟨v, hv, hv1, hve, g, hg⟩ := ih
   obtain ⟨v', hv', hv'1, hv'e, h, hh⟩ := root5 hv hv1 hve
   refine ⟨v', hv', hv'1, hv'e, g + 5 ^ a • h, ?_⟩
   have e1 : v' ^ (5 ^ (a + 1)) = (v' ^ 5) ^ (5 ^ a) := by rw [<- pow_mul, pow_succ, mul_comm]
   rw [e1]
   have h1 := Qcl hd_dd ((Os dd).pow_mem hv' 5) ((Os dd).mul_mem hv (hsig h)) hh (5 ^ a)
   refine Qp h1 ?_
   have e2 : (v * sig h) ^ (5 ^ a) = v ^ (5 ^ a) * sig (5 ^ a • h) := by
     rw [Commute.mul_pow (Qn hd_dd _ hv _ (hsig h)), Qg6]
   rw [e2]
   refine Qp (Qs hd_dd hg (hsig _)) (Q7 ?_)
   rw [mul_assoc, Qc5]
lemma HR_dd
   (R3 : ∀ u ∈ Os dd, u (fun _ => 1) = (fun _ => 1) -> (∃ e ∈ Os dd, EqI (e * u) 1) →
     ∀ n : ℕ, 0 < n -> ¬ 5 ∣ n -> ∃ w ∈ Os dd, w (fun _ => 1) = (fun _ => 1) ∧
       (∃ e ∈ Os dd, EqI (e * w) 1) ∧ EqI (w ^ n) u) :
   ∀ u ∈ Os dd, u (fun _ => 1) = (fun _ => 1) -> (∃ e ∈ Os dd, EqI (e * u) 1) -> ∀ n : ℕ, 1 ≤ n →
     ∃ v ∈ Os dd, v (fun _ => 1) = (fun _ => 1) ∧ (∃ e ∈ Os dd, EqI (e * v) 1) ∧
       ∃ g : Pt2, EqI (v ^ n) (u * sig g) := by
 intro u hu hu1 hue n hn
 have hsig : ∀ b, sig b ∈ Os dd := fun b => Ql hd_dd b
 obtain ⟨a, n', hn'5, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 5 (by norm_num)
 have hn'0 : 0 < n' := by
   rcases Nat.eq_zero_or_pos n' with h | h
   . subst h; simp at hn
   . exact h
 obtain ⟨w, hw, hw1, hwe, hwu⟩ := R3 u hu hu1 hue n' hn'0 hn'5
 obtain ⟨v, hv, hv1, hve, g, hg⟩ := Qrf a hw hw1 hwe
 refine ⟨v, hv, hv1, hve, n' • g, ?_⟩
 rw [pow_mul]
 have h1 := Qcl hd_dd ((Os dd).pow_mem hv _) ((Os dd).mul_mem hw (hsig g)) hg n'
 refine Qp h1 ?_
 rw [Commute.mul_pow (Qn hd_dd _ hw _ (hsig g)), Qg6]
 exact Qs hd_dd hwu (hsig _)
end Book
namespace R3
open Template TemplateF TemplateM FinalX CC S2R Chars YS
def D5 (o : EF) : Prop := ∀ f, Inv sX f -> ∃ g : Fx, o f = (5 : Z5) • g
def Nil5 (o : EF) : Prop := ∃ R : ℕ, D5 (o ^ R)
lemma Qg7 : D5 0 := fun f _ => ⟨0, by simp⟩
lemma Qt6 {a b : EF} (ha : D5 a) (hb : D5 b) : D5 (a + b) := by
 intro f hf
 obtain ⟨g, hg⟩ := ha f hf; obtain ⟨g', hg'⟩ := hb f hf
 exact ⟨g + g', by rw [LinearMap.add_apply, hg, hg', smul_add]⟩
lemma Qe6 (o : EF) {a : EF} (ha : D5 a) : D5 (o * a) := by
 intro f hf
 obtain ⟨g, hg⟩ := ha f hf
 exact ⟨o g, by rw [Module.End.mul_apply, hg, map_smul]⟩
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
include hd
lemma Qg2 {a o : EF} (ha : D5 a) (ho : o ∈ Os d) : D5 (a * o) := by
 intro f hf
 obtain ⟨g, hg⟩ := ha (o f) (Qfi hd o ho f hf)
 exact ⟨g, by rw [Module.End.mul_apply, hg]⟩
lemma Qj0 {a b : EF} (ha : a ∈ Os d) (hb : b ∈ Os d) (h1 : Nil5 a) (h2 : Nil5 b) :
   Nil5 (a + b) := by
 obtain ⟨R, hR⟩ := h1; obtain ⟨S, hS⟩ := h2
 refine ⟨R + S, ?_⟩
 rw [(Commute.add_pow (Qn hd _ ha _ hb) (R + S))]
 have hsum : ∀ m ∈ Finset.range (R + S + 1), D5 (a ^ m * b ^ (R + S - m) * ((R + S).choose m : EF)) := by
   intro m hm
   have hcast : ((R + S).choose m : EF) ∈ Os d := natCast_mem (Os d) _
   by_cases hmR : R ≤ m
   . have e : a ^ m * b ^ (R + S - m) = a ^ (m - R) * b ^ (R + S - m) * a ^ R := by
       rw [show a ^ m = a ^ (m - R) * a ^ R by rw [<- pow_add, Nat.sub_add_cancel hmR]]
       rw [mul_assoc, mul_assoc, Commute.eq ((Commute.pow_pow (Qn hd _ ha _ hb) R (R + S - m)))]
     rw [e]
     exact Qg2 hd (Qe6 _ hR) hcast
   . have hS' : S ≤ R + S - m := by omega
     have e : a ^ m * b ^ (R + S - m) = a ^ m * b ^ (R + S - m - S) * b ^ S := by
       rw [mul_assoc, <- pow_add, Nat.sub_add_cancel hS']
     rw [e]
     exact Qg2 hd (Qe6 _ hS) hcast
 intro f hf
 have : ∀ s : Finset ℕ, (∀ m ∈ s, D5 (a ^ m * b ^ (R + S - m) * ((R + S).choose m : EF))) →
     D5 (∑ m ∈ s, a ^ m * b ^ (R + S - m) * ((R + S).choose m : EF)) := by
   intro s hs
   induction s using Finset.induction_on with
   | empty => simpa using Qg7
   | insert m s hm ih =>
     rw [Finset.sum_insert hm]
     exact Qt6 (hs m (Finset.mem_insert_self m s)) (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))
 exact this _ hsum f hf
lemma Qj1 {a b : EF} (ha : a ∈ Os d) (hb : b ∈ Os d) (h : Nil5 b) : Nil5 (a * b) := by
 obtain ⟨R, hR⟩ := h
 refine ⟨R, ?_⟩
 rw [Commute.mul_pow (Qn hd _ ha _ hb)]
 exact Qe6 _ hR
lemma Qoq {b : EF} {k : ℕ} (h : Nil5 (b ^ k)) : Nil5 b := by
 obtain ⟨R, hR⟩ := h; exact ⟨k * R, by rw [pow_mul]; exact hR⟩
omit hd in
lemma Qp4 {b : EF} (h : D5 b) : Nil5 b := ⟨1, by simpa using h⟩
def Qt7 : Subring (EF) where
 carrier := {x | x ∈ Os d ∧ PZ x ∧ Nil5 (x - scal (eps x))}
 mul_mem' := by
   rintro a b ⟨ha, hpa, hna⟩ ⟨hb, hpb, hnb⟩
   refine ⟨(Os d).mul_mem ha hb, (pzSub).mul_mem hpa hpb, ?_⟩
   have hab : eps (a * b) = eps a * eps b := by
     apply Qcw
     rw [Module.End.mul_apply, (Qbn hpb).2, map_smul, (Qbn hpa).2, smul_smul, mul_comm]
   have hsa : scal (eps a) ∈ Os d := Subring.subset_closure (Or.inl (Or.inl ⟨_, (Qbn hpa).1, rfl⟩))
   have hsb : scal (eps b) ∈ Os d := Subring.subset_closure (Or.inl (Or.inl ⟨_, (Qbn hpb).1, rfl⟩))
   have e : a * b - scal (eps (a * b)) = a * (b - scal (eps b)) + scal (eps b) * (a - scal (eps a)) := by
     rw [hab]; ext f x; simp [scal, mul_comm]; ring
   rw [e]
   exact Qj0 hd ((Os d).mul_mem ha ((Os d).sub_mem hb hsb)) ((Os d).mul_mem hsb ((Os d).sub_mem ha hsa))
     (Qj1 hd ha ((Os d).sub_mem hb hsb) hnb) (Qj1 hd hsb ((Os d).sub_mem ha hsa) hna)
 one_mem' := ⟨(Os d).one_mem, (pzSub).one_mem, ⟨1, by
   have : (1 : EF) - scal (eps 1) = 0 := by ext f x; simp [scal, YS.eps]
   rw [this, pow_one]; exact Qg7⟩⟩
 add_mem' := by
   rintro a b ⟨ha, hpa, hna⟩ ⟨hb, hpb, hnb⟩
   refine ⟨(Os d).add_mem ha hb, (pzSub).add_mem hpa hpb, ?_⟩
   have hsa : scal (eps a) ∈ Os d := Subring.subset_closure (Or.inl (Or.inl ⟨_, (Qbn hpa).1, rfl⟩))
   have hsb : scal (eps b) ∈ Os d := Subring.subset_closure (Or.inl (Or.inl ⟨_, (Qbn hpb).1, rfl⟩))
   have e : a + b - scal (eps (a + b)) = (a - scal (eps a)) + (b - scal (eps b)) := by
     have : eps (a + b) = eps a + eps b := rfl
     rw [this]; ext f x; simp [scal]; ring
   rw [e]
   exact Qj0 hd ((Os d).sub_mem ha hsa) ((Os d).sub_mem hb hsb) hna hnb
 zero_mem' := ⟨(Os d).zero_mem, (pzSub).zero_mem, ⟨1, by
   have : (0 : EF) - scal (eps 0) = 0 := by ext f x; simp [scal, YS.eps]
   rw [this, pow_one]; exact Qg7⟩⟩
 neg_mem' := by
   rintro a ⟨ha, hpa, hna⟩
   refine ⟨(Os d).neg_mem ha, (pzSub).neg_mem hpa, ?_⟩
   have e : -a - scal (eps (-a)) = -(a - scal (eps a)) := by
     have : eps (-a) = -eps a := rfl
     rw [this]; ext f x; simp [scal]; ring
   rw [e]
   have hsa : scal (eps a) ∈ Os d := Subring.subset_closure (Or.inl (Or.inl ⟨_, (Qbn hpa).1, rfl⟩))
   have h2 := Qj1 hd ((Os d).neg_mem (Os d).one_mem) ((Os d).sub_mem ha hsa) hna
   have e2 : (-1 : EF) * (a - scal (eps a)) = -(a - scal (eps a)) := by
     ext f x; simp
   rwa [e2] at h2
include hd1
lemma Qsr {x : EF} (hx : x ∈ Os d) : Nil5 (x - scal (eps x)) := by
 have h := Qpv hd (Qt7 hd)
   (fun c hc => ⟨Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩)),
     Os_pz hd hd1 _ (Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))), ⟨1, by
       have : scal c - scal (eps (scal c)) = 0 := by ext f p; simp [scal, YS.eps]
       rw [this, pow_one]; exact Qg7⟩⟩)
   (fun a => ⟨Ql hd a, Os_pz hd hd1 _ (Ql hd a), by
     obtain ⟨K, hK⟩ := Avg.Qf6 a
     letI := osCR hd
     set X : Os d := ⟨sig a, Ql hd a⟩
     obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq Nat.prime_five X (-1) K
     have he : eps (sig a) = 1 := Qjz a
     refine ⟨5 ^ K, fun f hf => ?_⟩
     have hodd : ((-1 : Os d)) ^ 5 ^ K = -1 := (((by decide : Odd 5).pow : Odd (5 ^ K))).neg_one_pow
     rw [hodd] at hr
     have hval := congrArg Subtype.val hr
     simp only [Subring.coe_pow, Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
       Subring.coe_natCast] at hval
     have hX : (X : EF) = sig a := rfl
     rw [hX] at hval
     have hs1 : scal 1 = (1 : EF) := by ext; simp [scal]
     rw [he, hs1, sub_eq_add_neg, hval]
     have hlat : (5 ^ K : ℕ) • a ∈ Gen.Lat := by
       rw [Q6]; intro i
       obtain ⟨A, hA⟩ := hK i
       refine ⟨A, ?_⟩
       have : coord i ((5 ^ K : ℕ) • a) = (5 ^ K : ℕ) * coord i a := by fin_cases i <;> simp [coord]
       rw [this]; push_cast; exact hA
     have hsigK : sig a ^ 5 ^ K = sig ((5 ^ K : ℕ) • a) := Qg6 a _
     have htriv : sig ((5 ^ K : ℕ) • a) f = f := by
       have := Qdm (g := (5 ^ K : ℕ) • a) (g' := 0) (by simpa using hlat) hf
       rw [this, Qcg]; rfl
     refine ⟨-(sig a ((r : EF) f)), ?_⟩
     rw [LinearMap.add_apply, LinearMap.add_apply, hsigK, htriv]
     simp only [LinearMap.neg_apply, Module.End.one_apply, Module.End.mul_apply, Module.End.natCast_apply,
       map_neg]
     rw [<- Nat.cast_smul_eq_nsmul Z5]
     push_cast
     abel_nf
     exact smul_comm _ _ _⟩)
   (fun t ht1 htS => by
     have hT : Qd t (d t) ∈ Os d := by
       rw [<- Qbc d ht1]; exact Subring.subset_closure (Or.inr ⟨t, rfl⟩)
     refine ⟨hT, Qhy t (hd1 t) htS.2.1, ?_⟩
     have he : eps (Qd t (d t)) = 1 := Qcw (by rw [one_smul]; exact Q8 t (hd1 t))
     have hed : eps (d t) = 1 := Qcw (by rw [one_smul]; exact hd1 t)
     have hs1 : scal 1 = (1 : EF) := by ext; simp [scal]
     rw [he, hs1]
     have hdO : d t ∈ Os d := Qm d t (hd t)
     have hnd : Nil5 (d t - 1) := by have := htS.2.2; rwa [hed, hs1] at this
     have hT5 : Qd t (d t) ^ 5 = d t := by
       have := Qfz hd t; rwa [Tsh, Qbc d ht1] at this
     letI := osCR hd
     set X : Os d := ⟨Qd t (d t), hT⟩
     obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq Nat.prime_five X (-1) 1
     have hodd : ((-1 : Os d)) ^ 5 ^ 1 = -1 := (((by decide : Odd 5).pow : Odd (5 ^ 1))).neg_one_pow
     rw [hodd] at hr
     have hval := congrArg Subtype.val hr
     simp only [Subring.coe_pow, Subring.coe_add, Subring.coe_mul, Subring.coe_neg, Subring.coe_one,
       Subring.coe_natCast, pow_one] at hval
     have hX : (X : EF) = Qd t (d t) := rfl
     rw [hX, hT5] at hval
     have hrO : (r : EF) ∈ Os d := r.2
     have hD : D5 (((5 : ℕ) : EF) * Qd t (d t) * -1 * (r : EF)) := by
       intro f _
       refine ⟨-(Qd t (d t) ((r : EF) f)), ?_⟩
       simp only [Module.End.mul_apply, Module.End.natCast_apply, LinearMap.neg_apply, Module.End.one_apply,
         map_neg]
       rw [<- Nat.cast_smul_eq_nsmul Z5, smul_neg]; push_cast; rfl
     have h5 : Nil5 ((Qd t (d t) - 1) ^ 5) := by
       rw [sub_eq_add_neg, hval, <- sub_eq_add_neg]
       have h5O : ((5 : ℕ) : EF) * Qd t (d t) * -1 * (r : EF) ∈ Os d :=
         (Os d).mul_mem ((Os d).mul_mem ((Os d).mul_mem (natCast_mem (Os d) 5) hT) ((Os d).neg_mem (Os d).one_mem)) hrO
       exact Qj0 hd ((Os d).sub_mem hdO (Os d).one_mem) h5O hnd (Qp4 hD)
     exact Qoq hd h5) hx
 exact h.2.2
end R3
namespace R3
open Template TemplateF TemplateM FinalX CC S2R Chars YS
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
abbrev F5 : EF := ((5 : ℕ) : EF)
def Cong (d : ℕ -> EF) (c : ℕ) (y : EF) : Prop :=
 ∃ w ∈ Os d, EqI y (1 + F5 ^ c * w)
lemma Qi9 : F5 ∈ Os d := natCast_mem (Os d) 5
include hd
lemma Qrg {c : ℕ} {y y' : EF} (hy' : y' ∈ Os d) (h : Cong d c y) (h' : Cong d c y') :
   Cong d c (y * y') := by
 obtain ⟨w, hw, hyw⟩ := h; obtain ⟨w', hw', hyw'⟩ := h'
 have hF := (Os d).pow_mem (Qi9 (d := d)) c
 refine ⟨w + w' + F5 ^ c * (w * w'), (Os d).add_mem ((Os d).add_mem hw hw')
   ((Os d).mul_mem hF ((Os d).mul_mem hw hw')), ?_⟩
 have h1 := Qs hd hyw hy'
 have h2 := Qeh hyw' (1 + F5 ^ c * w)
 refine Qp h1 (Qp h2 (Q7 ?_))
 letI := osCR hd
 set W : Os d := ⟨w, hw⟩; set W' : Os d := ⟨w', hw'⟩; set P : Os d := ⟨F5 ^ c, hF⟩
 exact congrArg Subtype.val (show (1 + P * W) * (1 + P * W') = 1 + P * (W + W' + P * (W * W')) by ring)
lemma cong_pow {c : ℕ} {y : EF} (hy : y ∈ Os d) (h : Cong d c y) : ∀ j, Cong d c (y ^ j) := by
 intro j
 induction j with
 | zero => exact ⟨0, (Os d).zero_mem, Q7 (by simp)⟩
 | succ j ih => rw [pow_succ]; exact Qrg hd hy ih h
lemma Qp5 {c : ℕ} {y : EF} (hy : y ∈ Os d) (h : Cong d (c + 1) y) :
   Cong d (c + 2) (y ^ 5) := by
 obtain ⟨w, hw, hyw⟩ := h
 have hF := Qi9 (d := d)
 have hP : ∀ k, F5 ^ k ∈ Os d := fun k => (Os d).pow_mem hF k
 set v := w + ((2 : ℕ) : EF) * F5 ^ (c + 1) * w ^ 2
   + ((2 : ℕ) : EF) * F5 ^ (2 * c + 2) * w ^ 3 + F5 ^ (3 * c + 3) * w ^ 4
   + F5 ^ (4 * c + 3) * w ^ 5 with hv
 have hvO : v ∈ Os d := by
   have h2 : ((2 : ℕ) : EF) ∈ Os d := natCast_mem (Os d) 2
   refine (Os d).add_mem ((Os d).add_mem ((Os d).add_mem ((Os d).add_mem hw ?_) ?_) ?_) ?_
   . exact (Os d).mul_mem ((Os d).mul_mem h2 (hP _)) ((Os d).pow_mem hw 2)
   . exact (Os d).mul_mem ((Os d).mul_mem h2 (hP _)) ((Os d).pow_mem hw 3)
   . exact (Os d).mul_mem (hP _) ((Os d).pow_mem hw 4)
   . exact (Os d).mul_mem (hP _) ((Os d).pow_mem hw 5)
 refine ⟨v, hvO, ?_⟩
 have h1 := Qcl hd hy ((Os d).add_mem (Os d).one_mem ((Os d).mul_mem (hP _) hw)) hyw 5
 refine Qp h1 (Q7 ?_)
 letI := osCR hd
 set W : Os d := ⟨w, hw⟩
 have e : (1 + ((5 : ℕ) : Os d) ^ (c + 1) * W) ^ 5 = 1 + ((5 : ℕ) : Os d) ^ (c + 2) * (W
     + ((2 : ℕ) : Os d) * ((5 : ℕ) : Os d) ^ (c + 1) * W ^ 2
     + ((2 : ℕ) : Os d) * ((5 : ℕ) : Os d) ^ (2 * c + 2) * W ^ 3 + ((5 : ℕ) : Os d) ^ (3 * c + 3) * W ^ 4
     + ((5 : ℕ) : Os d) ^ (4 * c + 3) * W ^ 5) := by
   push_cast; ring
 have := congrArg Subtype.val e
 simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_one, Subring.coe_natCast] at this
 rw [hv]; exact this
include hd1
lemma Qm9 {u : EF} (hu : u ∈ Os d) (hu1 : u (fun _ => 1) = fun _ => 1) :
   ∀ k, ∃ M : ℕ, Cong d (k + 1) (u ^ 5 ^ M) := by
 have he : eps u = 1 := Qcw (by rw [hu1, one_smul])
 have hs1 : scal 1 = (1 : EF) := by ext; simp [scal]
 obtain ⟨R, hR⟩ := Qsr hd hd1 hu
 rw [he, hs1] at hR
 have hx : u - 1 ∈ Os d := (Os d).sub_mem hu (Os d).one_mem
 obtain ⟨w0, hw0, hw0e⟩ := Qpl hd 1 ((Os d).pow_mem hx R) (fun z hz p => by
   obtain ⟨g, hg⟩ := hR z (Qde hz)
   exact ⟨g p, by rw [hg, pow_one]; rfl⟩)
 obtain ⟨M, hM⟩ : ∃ M : ℕ, R ≤ 5 ^ M := ⟨R, (Nat.lt_pow_self (by norm_num)).le⟩
 have hXR : EqI ((u - 1) ^ R) (F5 * w0) := by
   intro f hf
   rw [<- hw0e f hf, pow_one, Module.End.mul_apply, Module.End.natCast_apply, <- Nat.cast_smul_eq_nsmul Z5]
   norm_num
 have hbase : Cong d 1 (u ^ 5 ^ M) := by
   have hP := (Os d).pow_mem hx (5 ^ M - R)
   letI := osCR hd
   set X : Os d := ⟨u - 1, hx⟩
   obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq Nat.prime_five X 1 M
   set W0 : Os d := ⟨w0, hw0⟩
   set Q : Os d := ((5 : ℕ) : Os d)
   set Y : Os d := ⟨(u - 1) ^ (5 ^ M - R), hP⟩
   refine ⟨Y * W0 + X * r, (Y * W0 + X * r).2, ?_⟩
   have hsplit : X ^ 5 ^ M = Y * X ^ R := by
     have : X ^ 5 ^ M = X ^ (5 ^ M - R) * X ^ R := by rw [<- pow_add, Nat.sub_add_cancel hM]
     rw [this]; rfl
   have hu' : u ^ 5 ^ M = ((X + 1) ^ 5 ^ M : Os d) := by
     show u ^ 5 ^ M = ((u - 1 + 1) ^ 5 ^ M : EF)
     rw [sub_add_cancel]
   rw [hu', hr, hsplit]
   have step : EqI ((Y * X ^ R + 1 ^ 5 ^ M + (5 : ℕ) * X * 1 * r : Os d) : EF)
       ((Y * (Q * W0) + 1 + Q * X * r : Os d) : EF) := by
     intro f hf
     have e1 : ((Y * X ^ R + 1 ^ 5 ^ M + (5 : ℕ) * X * 1 * r : Os d) : EF)
         = (Y : EF) * (u - 1) ^ R + ((1 + (5 : ℕ) * X * 1 * r : Os d) : EF) := by
       simp only [one_pow, add_assoc]; rfl
     have e2 : ((Y * (Q * W0) + 1 + Q * X * r : Os d) : EF)
         = (Y : EF) * (F5 * w0) + ((1 + (5 : ℕ) * X * 1 * r : Os d) : EF) := by
       rw [mul_one, add_assoc]; rfl
     rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
       hXR f hf]
   refine Qp step (Q7 ?_)
   exact congrArg Subtype.val (show Y * (Q * W0) + 1 + Q * X * r = 1 + Q ^ 1 * (Y * W0 + X * r) by ring)
 intro k
 refine ⟨M + k, ?_⟩
 induction k with
 | zero => simpa using hbase
 | succ k ih =>
   have := Qp5 hd ((Os d).pow_mem hu _) ih
   rw [<- pow_mul, <- pow_succ] at this
   rwa [show k + 1 + 1 = k + 2 by omega, <- add_assoc]
end R3
namespace R3
open Template TemplateF TemplateM FinalX CC S2R Chars YS
lemma Qss {K : ℕ} {a b : ℚ} (ha : Lev K a) (hb : Lev K b) : Lev K (a - b) := by
 obtain ⟨A, hA⟩ := ha; obtain ⟨B, hB⟩ := hb
 exact ⟨A - B, by rw [mul_sub, hA, hB]; push_cast; ring⟩
def LevK (K : ℕ) (g : Pt2) : Prop := ∀ i, Lev K (coord i g)
lemma Qrh {K : ℕ} {a b : Pt2} (ha : LevK K a) (hb : LevK K b) : LevK K (a + b) := by
 intro i
 obtain ⟨A, hA⟩ := ha i; obtain ⟨B, hB⟩ := hb i
 refine ⟨A + B, ?_⟩
 have : coord i (a + b) = coord i a + coord i b := by fin_cases i <;> simp [coord]
 rw [this, mul_add, hA, hB]; push_cast; ring
lemma Qp6 {K K' : ℕ} (h : K ≤ K') {a : Pt2} (ha : LevK K a) : LevK K' a := fun i => Qi (ha i) h
variable (d : ℕ -> EF)
def gensK (K t : ℕ) : Set (EF) :=
 {o | ∃ c ∈ Coef.Lam, o = scal c} ∪ {o | ∃ a, LevK K a ∧ o = sig a} ∪ {o | ∃ s < t, o = tw d s}
def AK (K t : ℕ) : Subring (EF) := Subring.closure (gensK d K t)
def Qp7 (K N : ℕ) : Set (EF) :=
 {m | ∃ c ∈ Coef.Lam, ∃ g : Pt2, LevK K g ∧ ∃ e : ℕ -> ℕ, (∀ t, e t < 5) ∧ (∀ t, d t = 1 -> e t = 0) ∧
   m = scal c * (sig g * tm d e N)}
def Qcb (K N : ℕ) : AddSubgroup (EF) := AddSubgroup.closure (Qp7 d K N)
def Qma (K N : ℕ) : Subring (EF) where
 carrier := {m | ∀ x ∈ Qcb d K N, m * x ∈ Qcb d K N}
 mul_mem' := fun ha hb x hx => by rw [mul_assoc]; exact ha _ (hb x hx)
 one_mem' := fun x hx => by rwa [one_mul]
 add_mem' := fun ha hb x hx => by rw [add_mul]; exact AddSubgroup.add_mem _ (ha x hx) (hb x hx)
 zero_mem' := fun x _ => by rw [zero_mul]; exact AddSubgroup.zero_mem _
 neg_mem' := fun {m} ha x hx => by
   have e : -m * x = -(m * x) := by ext f; simp
   rw [e]; exact AddSubgroup.neg_mem _ (ha x hx)
lemma Qmb {K N : ℕ} {m : EF} (h : ∀ x ∈ Qp7 d K N, m * x ∈ Qcb d K N) :
   m ∈ Qma d K N := by
 intro x hx
 induction hx using AddSubgroup.closure_induction with
 | mem x hx => exact h x hx
 | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
 | add x y _ _ hx hy => rw [mul_add]; exact AddSubgroup.add_mem _ hx hy
 | neg x _ hx =>
   have e : m * -x = -(m * x) := by ext f; simp
   rw [e]; exact AddSubgroup.neg_mem _ hx
lemma Qst {K t t' : ℕ} (h : t ≤ t') : AK d K t ≤ AK d K t' := by
 apply Subring.closure_mono
 rintro o (ho | ⟨s, hs, rfl⟩)
 . exact Or.inl ho
 . exact Or.inr ⟨s, lt_of_lt_of_le hs h, rfl⟩
variable {d} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Qri {K : ℕ} (N : ℕ) (hK : ∀ s < N, d s ∈ AK d K s) : ∀ t ≤ N, AK d K t ≤ Qma d K N := by
 intro t
 induction t using Nat.strong_induction_on with
 | _ t ih =>
   intro htN
   apply Subring.closure_le.mpr
   rintro o ((⟨c', hc', rfl⟩ | ⟨a, ha, rfl⟩) | ⟨s, hs, rfl⟩) <;> apply Qmb <;>
     rintro x ⟨c, hc, g, hg, e, he, hz, rfl⟩
   . apply AddSubgroup.subset_closure
     exact ⟨c' * c, Coef.Lam.mul_mem hc' hc, g, hg, e, he, hz, by simp [scal, smul_smul, mul_comm]⟩
   . apply AddSubgroup.subset_closure
     refine ⟨c, hc, a + g, Qrh ha hg, e, he, hz, ?_⟩
     rw [<- mul_assoc, <- Qbg, mul_assoc, <- mul_assoc (sig a)]
     congr 2
     ext f x; simp only [sig, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 2; abel
   . by_cases hs1 : d s = 1
     . rw [Qbx d hs1, one_mul]; exact AddSubgroup.subset_closure ⟨c, hc, g, hg, e, he, hz, rfl⟩
     have hcomm : Tsh d s * (scal c * (sig g * tm d e N)) = scal c * (sig g * (Tsh d s * tm d e N)) := by
       rw [<- mul_assoc, Qn hd _ (Qbf hd s) _ (Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))),
         mul_assoc, <- mul_assoc (Tsh d s), Qn hd _ (Qbf hd s) _ (Ql hd g), mul_assoc]
     change Tsh d s * _ ∈ _
     rw [hcomm]
     by_cases h4 : e s = 4
     . rw [Qhh hd e (by omega) h4]
       have hdlm : d s ∈ Qma d K N := ih s hs (by omega) (hK s (by omega))
       have hx : scal c * (sig g * tm d (Function.update e s 0) N) ∈ Qcb d K N :=
         AddSubgroup.subset_closure ⟨c, hc, g, hg, _, fun t => by
           rw [Function.update_apply]; split_ifs
           . omega
           . exact he t, fun t ht => by
           rw [Function.update_apply]; split_ifs
           . rfl
           . exact hz t ht, rfl⟩
       have := hdlm _ hx
       rwa [<- mul_assoc, Qn hd _ (hd s |> Qm d s) _
           (Subring.subset_closure (Or.inl (Or.inl ⟨c, hc, rfl⟩))), mul_assoc, <- mul_assoc (d s),
         Qn hd _ (hd s |> Qm d s) _ (Ql hd g), mul_assoc] at this
     . apply AddSubgroup.subset_closure
       refine ⟨c, hc, g, hg, _, fun t => ?_, fun t ht1 => ?_, by rw [Qiq hd e N s (by omega)]⟩
       . rw [Function.update_apply]; split_ifs with ht
         . subst ht; have := he t; omega
         . exact he t
       . rw [Function.update_apply]; split_ifs with ht
         . subst ht; exact absurd ht1 hs1
         . exact hz t ht1
omit hd in
lemma Qj2 (K N : ℕ) : (1 : EF) ∈ Qcb d K N := by
 apply AddSubgroup.subset_closure
 refine ⟨1, Coef.Lam.one_mem, 0, fun i => ⟨0, by fin_cases i <;> simp [coord]⟩, 0, fun _ => by norm_num,
   fun _ _ => rfl, ?_⟩
 have h0 : ∀ N, tm d 0 N = 1 := by
   intro N; induction N with
   | zero => rfl
   | succ N ih => simp [tm, ih]
 rw [h0]; ext f x; simp [scal, sig]
lemma Qrj {K N : ℕ} (hK : ∀ s < N, d s ∈ AK d K s) {o : EF} (ho : o ∈ AK d K N) :
   o ∈ Qcb d K N := by
 have := Qri hd N hK N le_rfl ho 1 (Qj2 K N)
 rwa [mul_one] at this
omit hd in
lemma Qfn {K N : ℕ} {o : EF} (ho : o ∈ Qcb d K N) :
   ∃ F : Key →₀ Z5, (∀ k, F k ∈ Coef.Lam) ∧
     (∀ k ∈ F.support, LevK K k.1 ∧ (∀ t, k.2 t < 5) ∧ ∀ t, d t = 1 -> k.2 t = 0) ∧
     o = F.sum (fun k c => scal c * mono d N k) := by
 classical
 induction ho using AddSubgroup.closure_induction with
 | mem o ho =>
   obtain ⟨c, hc, g, hg, e, he, hz, rfl⟩ := ho
   refine ⟨Finsupp.single (g, e) c, fun k => ?_, fun k hk => ?_, ?_⟩
   . rw [Finsupp.single_apply]; split_ifs
     . exact hc
     . exact Coef.Lam.zero_mem
   . have := Finsupp.support_single_subset hk
     rw [Finset.mem_singleton] at this; rw [this]; exact ⟨hg, he, hz⟩
   . rw [Finsupp.sum_single_index (by rw [Qbq, zero_mul])]; rfl
 | zero => exact ⟨0, fun _ => Coef.Lam.zero_mem, by simp, by simp⟩
 | add a b _ _ ha hb =>
   obtain ⟨F, hF, hFs, rfl⟩ := ha
   obtain ⟨G, hG, hGs, rfl⟩ := hb
   refine ⟨F + G, fun k => Coef.Lam.add_mem (hF k) (hG k), fun k hk => ?_, ?_⟩
   . rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
     . exact hFs k h
     . exact hGs k h
   . rw [Finsupp.sum_add_index' (by intro; rw [Qbq, zero_mul])
       (by intros; rw [Qh0, add_mul])]
 | neg a _ ha =>
   obtain ⟨F, hF, hFs, rfl⟩ := ha
   refine ⟨-F, fun k => by simpa using Coef.Lam.neg_mem (hF k), fun k hk => hFs k (by simpa using hk), ?_⟩
   rw [Finsupp.sum_neg_index (by intro; rw [Qbq, zero_mul])]
   have hn : ∀ (c : Z5) (m : EF), scal (-c) * m = -(scal c * m) := by
     intro c m; ext f x; simp [scal]
   simp only [Finsupp.sum, hn, Finset.sum_neg_distrib]
omit hd in
lemma Qmc {K K' t : ℕ} (h : K ≤ K') : AK d K t ≤ AK d K' t := by
 apply Subring.closure_mono
 rintro o ((h1 | ⟨a, ha, rfl⟩) | h3)
 . exact Or.inl (Or.inl h1)
 . exact Or.inl (Or.inr ⟨a, Qp6 h ha, rfl⟩)
 . exact Or.inr h3
omit hd in
lemma tm_AK (K : ℕ) (e : ℕ -> ℕ) : ∀ t, tm d e t ∈ AK d K t
 | 0 => (AK d K 0).one_mem
 | t + 1 => (AK d K (t + 1)).mul_mem (Qst d (Nat.le_succ t) (tm_AK K e t))
     ((AK d K (t + 1)).pow_mem (Subring.subset_closure (Or.inr ⟨t, Nat.lt_succ_self t, rfl⟩)) _)
lemma Qmd {t : ℕ} {o : EF} (ho : o ∈ Ot d t) : ∃ K, o ∈ AK d K t := by
 classical
 have hM : o ∈ Mspan d t := by
   have := Qhz hd t t le_rfl ho 1 (Qdk hd t); rwa [mul_one] at this
 obtain ⟨F, hFΛ, -, rfl⟩ := Qdl d hM
 obtain ⟨K, hK⟩ := Qct (F.support.image Prod.fst)
 refine ⟨K, (AK d K t).sum_mem fun k hk => ?_⟩
 refine (AK d K t).mul_mem (Subring.subset_closure (Or.inl (Or.inl ⟨_, hFΛ k, rfl⟩)))
   ((AK d K t).mul_mem (Subring.subset_closure (Or.inl (Or.inr ⟨k.1, fun i => hK _
     (Finset.mem_image_of_mem _ hk) i, rfl⟩))) (tm_AK K k.2 t))
lemma Qme {N : ℕ} {o : EF} (ho : o ∈ Ot d N) :
   ∃ K, (∀ s < N, d s ∈ AK d K s) ∧ o ∈ AK d K N := by
 classical
 have hs : ∀ s, ∃ K, d s ∈ AK d K s := fun s => Qmd hd (hd s)
 choose Ks hKs using hs
 obtain ⟨Ko, hKo⟩ := Qmd hd ho
 set K := max Ko ((Finset.range N).sup Ks)
 refine ⟨K, fun s hsN => Qmc (le_trans (Finset.le_sup (Finset.mem_range.mpr hsN)) (le_max_right _ _))
   (hKs s), Qmc (le_max_left _ _) hKo⟩
def Qdg (K N : ℕ) (o : EF) (k0 : Key) : Z5 :=
 o (tau (K + 1) (-(S2R.norm N k0).1) (hpt (K + 1)) N (Esh (fun _ => 4) N - Esh (S2R.norm N k0).2 N))
   ((0 : Pt2), Esh (fun _ => 4) N)
omit hd in
lemma Qor (K N : ℕ) (o o' : EF) (k0 : Key) :
   Qdg K N (o - o') k0 = Qdg K N o k0 - Qdg K N o' k0 := rfl
omit hd in
lemma Qh7 {K : ℕ} {g : Pt2} (hg : LevK K g) : LevK K (QuotientAddGroup.mk g : Gen.Torus).out := by
 intro i
 obtain ⟨n, hn⟩ := Q6.mp (Qe3 g) i
 obtain ⟨A, hA⟩ := hg i
 refine ⟨A - 5 ^ K * n, ?_⟩
 have e : coord i (QuotientAddGroup.mk g : Gen.Torus).out = coord i g - n := by
   rw [<- hn, Qz]; ring
 rw [e, mul_sub, hA]; push_cast; ring
lemma Qja {K N : ℕ} (F : Key →₀ Z5)
   (hF : ∀ k ∈ F.support, LevK K k.1 ∧ (∀ t, k.2 t < 5) ∧ ∀ t, d t = 1 -> k.2 t = 0)
   {k0 : Key} (hk0 : LevK K k0.1) (hk05 : ∀ t, k0.2 t < 5) :
   Qdg K N (F.sum (fun k c => scal c * mono d N k)) k0 = (F.mapDomain (S2R.norm N)) (S2R.norm N k0) := by
 classical
 simp only [Qdg, Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, scal,
   LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
 rw [Finsupp.mapDomain, Finsupp.sum, Finset.sum_apply']
 refine Finset.sum_congr rfl fun k hk => ?_
 obtain ⟨hkK, hk5, hkz⟩ := hF k hk
 have hτ := Qde (Qjq (K + 1) (-(S2R.norm N k0).1) (hpt (K + 1)) N
   (Esh (fun _ => 4) N - Esh (S2R.norm N k0).2 N))
 rw [<- Qka hd k hτ]
 have hlev : ∀ i, Lev K (coord i ((S2R.norm N k0).1 - (S2R.norm N k).1)) := by
   intro i; rw [Qz]
   exact Qss (Qh7 hk0 i) (Qh7 hkK i)
 rw [Qh2 hd N K k k0 hk5 hk05 hkz hlev, Finsupp.single_apply]
 split_ifs <;> simp
omit hd in
def KS (d : ℕ -> EF) (K N : ℕ) : Finset Key := by
 classical
 haveI : NeZero (5 ^ K) := ⟨by positivity⟩
 exact (Finset.univ.image (fun p : (Fin 2 -> ZMod (5 ^ K)) × (Fin N -> Fin 5) =>
   S2R.norm N (ptK K p.1, fun t => if h : t < N then ((p.2 ⟨t, h⟩ : Fin 5) : ℕ) else 0))).filter
   (fun k => ∀ t, d t = 1 -> k.2 t = 0)
omit hd in
lemma Qrk (K : ℕ) (x : Fin 2 -> ZMod (5 ^ K)) : LevK K (ptK K x) := by
 intro i
 refine ⟨((x i).val : ℤ), ?_⟩
 rw [Avg.Qbh]; field_simp; push_cast; ring
omit hd in
lemma Qp8 (N : ℕ) (k : Key) : S2R.norm N (S2R.norm N k) = S2R.norm N k := by
 simp only [S2R.norm]
 congr 1
 . rw [QuotientAddGroup.out_eq']
 . funext t; split_ifs <;> rfl
omit hd in
lemma Qna {K N : ℕ} {k : Key} (hk : LevK K k.1) (hk5 : ∀ t, k.2 t < 5)
   (hkz : ∀ t, d t = 1 -> k.2 t = 0) : S2R.norm N k ∈ KS d K N := by
 classical
 haveI : NeZero (5 ^ K) := ⟨by positivity⟩
 simp only [KS, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
 refine ⟨?_, fun t ht => by simp only [S2R.norm]; split_ifs <;> simp [hkz t ht]⟩
 refine ⟨(cls K k.1, fun t => ⟨k.2 t, hk5 t⟩), ?_⟩
 simp only [S2R.norm]
 congr 1
 . congr 1
   apply QuotientAddGroup.eq.mpr
   have h := Qc9 hk
   have e : -ptK K (cls K k.1) + k.1 = k.1 - ptK K (cls K k.1) := by abel
   rw [e]; exact h
 . funext t; split_ifs with h <;> rfl
omit hd in
lemma Qj3 {K N : ℕ} {k0 : Key} (h : k0 ∈ KS d K N) :
   S2R.norm N k0 = k0 ∧ LevK K k0.1 ∧ (∀ t, k0.2 t < 5) ∧ ∀ t, d t = 1 -> k0.2 t = 0 := by
 classical
 haveI : NeZero (5 ^ K) := ⟨by positivity⟩
 simp only [KS, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at h
 obtain ⟨⟨p, rfl⟩, hz⟩ := h
 refine ⟨Qp8 N _, Qh7 (Qrk K p.1), fun t => ?_, hz⟩
 simp only [S2R.norm]; split_ifs with h1
 . exact (p.2 ⟨t, h1⟩).2
 . omega
lemma Qp9 {K N : ℕ} {o : EF} (ho : o ∈ Qcb d K N) :
   EqI o (∑ k0 ∈ KS d K N, scal (Qdg K N o k0) * mono d N k0) := by
 classical
 obtain ⟨F, -, hFs, rfl⟩ := Qfn ho
 intro f hf
 rw [Qh1 hd (N := N) F hf]
 have hsupp : (F.mapDomain (S2R.norm N)).support ⊆ KS d K N := by
   intro k hk
   obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hk)
   exact Qna (hFs k' hk').1 (hFs k' hk').2.1 (hFs k' hk').2.2
 simp only [Finsupp.sum, LinearMap.sum_apply]
 rw [Finset.sum_subset hsupp (fun k _ hk => by
   rw [Finsupp.notMem_support_iff.mp hk, Qbq, zero_mul]; rfl)]
 refine Finset.sum_congr rfl fun k0 hk0 => ?_
 obtain ⟨hn, hK, h5, -⟩ := Qj3 hk0
 have := Qja hd (N := N) F hFs hK h5
 rw [hn] at this
 simp only [Finsupp.sum] at this
 rw [this]
lemma Qos {K N : ℕ} {o : EF} (ho : o ∈ Qcb d K N) {k0 : Key} (hk0 : k0 ∈ KS d K N) :
   Qdg K N o k0 ∈ Coef.Lam := by
 classical
 obtain ⟨F, hFΛ, hFs, rfl⟩ := Qfn ho
 obtain ⟨hn, hK, h5, -⟩ := Qj3 hk0
 rw [Qja hd F hFs hK h5]
 exact GenAux.Qc2 F hFΛ _ _
end R3
namespace R3
open Template TemplateF TemplateM FinalX CC S2R Chars YS Filter Topology
lemma Qdn (m : ℕ) (c : Z5) : ‖(5 : Z5) ^ m * c‖ ≤ (1 / 5 : ℝ) ^ m := by
 rw [norm_mul, norm_pow]
 have h5 : ‖(5 : Z5)‖ = (1 / 5 : ℝ) := by
   have := PadicInt.norm_p (p := 5); simpa using this
 rw [h5]
 calc (1 / 5 : ℝ) ^ m * ‖c‖ ≤ (1 / 5 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
   _ = _ := mul_one _
lemma Qnb (z : Z5) (h : ∀ m : ℕ, ∃ c, z = (5 : Z5) ^ m * c) : z = 0 := by
 have hle : ∀ m : ℕ, ‖z‖ ≤ (1 / 5 : ℝ) ^ m := fun m => by obtain ⟨c, rfl⟩ := h m; exact Qdn m c
 have ht : Tendsto (fun m : ℕ => (1 / 5 : ℝ) ^ m) atTop (𝓝 0) :=
   tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
 have : ‖z‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hle)
 exact norm_le_zero_iff.mp this
lemma Qg3 (h : Fx) (hh : ∀ m : ℕ, ∃ g : Fx, h = (5 : Z5) ^ m • g) : h = 0 := by
 funext x
 exact Qnb _ fun m => by obtain ⟨g, hg⟩ := hh m; exact ⟨g x, by rw [hg]; rfl⟩
lemma Qbs (m : ℕ) (g : Fx) : (F5 ^ m) g = (5 : Z5) ^ m • g := by
 rw [show F5 ^ m = ((5 ^ m : ℕ) : EF) by simp [F5], Module.End.natCast_apply,
   <- Nat.cast_smul_eq_nsmul Z5]
 push_cast; rfl
lemma Qnc {x : Z5} {j : ℕ} (h : ‖x‖ ≤ (1 / 5 : ℝ) ^ j) : ∃ c, x = (5 : Z5) ^ j * c := by
 have h' : ‖x‖ ≤ ((5 : ℕ) : ℝ) ^ (-(j : ℤ)) := by
   rw [zpow_neg, zpow_natCast]; simpa [one_div, inv_pow] using h
 have := (PadicInt.norm_le_pow_iff_mem_span_pow x j).mp h'
 obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp this
 exact ⟨c, by rw [<- hc]; push_cast; ring⟩
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
include hd hd1
lemma exps {u : EF} (hu : u ∈ Os d) (hu1 : u (fun _ => 1) = fun _ => 1) :
   ∃ M : ℕ -> ℕ, Monotone M ∧ (∀ j, 1 ≤ M j) ∧ ∀ j, Cong d (j + 1) (u ^ 5 ^ M j) := by
 choose Mk hMk using Qm9 hd hd1 hu hu1
 refine ⟨fun j => 1 + (Finset.range (j + 1)).sup Mk, fun a b hab => ?_, fun j => Nat.le_add_right 1 _, fun j => ?_⟩
 . exact Nat.add_le_add_left (Finset.sup_mono (Finset.range_subset_range.mpr (by omega))) 1
 . have hle : Mk j ≤ 1 + (Finset.range (j + 1)).sup Mk :=
     le_trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self j))) (Nat.le_add_left _ _)
   have e : u ^ 5 ^ (1 + (Finset.range (j + 1)).sup Mk) = (u ^ 5 ^ Mk j) ^ 5 ^ (1 + (Finset.range (j + 1)).sup Mk - Mk j) := by
     rw [<- pow_mul, <- pow_add, Nat.add_sub_cancel' hle]
   rw [e]; exact cong_pow hd ((Os d).pow_mem hu _) (hMk j) _
omit hd hd1 in
lemma Qj4 {n M : ℕ} (hM : 1 ≤ M) (hc : Nat.Coprime n (5 ^ M)) :
   ∃ t, n * ((n : ZMod (5 ^ M))⁻¹).val = 1 + 5 ^ M * t := by
 haveI : NeZero (5 ^ M) := ⟨by positivity⟩
 have hq : 1 < 5 ^ M := Nat.one_lt_pow (by omega) (by norm_num)
 haveI : Fact (1 < 5 ^ M) := ⟨hq⟩
 set x := ((n : ZMod (5 ^ M))⁻¹).val
 have h1 : ((n * x : ℕ) : ZMod (5 ^ M)) = 1 := by
   push_cast; simp only [x, ZMod.natCast_val, ZMod.cast_id', id]; exact ZMod.coe_mul_inv_eq_one n hc
 have h2 : (n * x) % 5 ^ M = 1 := by
   have := congrArg ZMod.val h1
   rwa [ZMod.val_natCast, ZMod.val_one] at this
 refine ⟨n * x / 5 ^ M, ?_⟩
 have := Nat.div_add_mod (n * x) (5 ^ M)
 rw [h2] at this; omega
omit hd hd1 in
lemma Qj5 {n M M' : ℕ} (hM : 1 ≤ M) (hMM : M ≤ M') (hc : ∀ k, Nat.Coprime n (5 ^ k)) :
   ((n : ZMod (5 ^ M'))⁻¹).val ≡ ((n : ZMod (5 ^ M))⁻¹).val [MOD 5 ^ M] := by
 obtain ⟨t, ht⟩ := Qj4 hM (hc M)
 obtain ⟨t', ht'⟩ := Qj4 (le_trans hM hMM) (hc M')
 apply Nat.ModEq.cancel_left_of_coprime (c := n) (Nat.Coprime.symm (hc M)).gcd_eq_one
 rw [ht, ht']
 have : 5 ^ M' = 5 ^ M * 5 ^ (M' - M) := by rw [<- pow_add, Nat.add_sub_cancel' hMM]
 rw [this, Nat.ModEq, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
lemma factA {u : EF} (hu : u ∈ Os d) {c : ℕ} {M n b t : ℕ}
   (hC : Cong d c (u ^ 5 ^ M)) (hb : n * b = 1 + 5 ^ M * t) :
   ∃ w ∈ Os d, ∀ f, Inv sX f -> ((u ^ b) ^ n) f = u f + (5 : Z5) ^ c • w f := by
 obtain ⟨w, hw, hwe⟩ := cong_pow hd ((Os d).pow_mem hu _) hC t
 refine ⟨u * w, (Os d).mul_mem hu hw, fun f hf => ?_⟩
 rw [<- pow_mul, mul_comm b n, hb, pow_add, pow_one, pow_mul, Module.End.mul_apply, hwe f hf,
   LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, Qbs, map_add, map_smul,
   Module.End.mul_apply]
lemma factB {u : EF} (hu : u ∈ Os d) {c M b b' : ℕ}
   (hC : Cong d c (u ^ 5 ^ M)) (hbb : b' ≡ b [MOD 5 ^ M]) :
   ∃ w ∈ Os d, ∀ f, Inv sX f -> (u ^ b' - u ^ b) f = (5 : Z5) ^ c • w f := by
 rcases le_total b b' with h | h
 . obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' h).mp hbb.symm
   obtain ⟨w, hw, hwe⟩ := cong_pow hd ((Os d).pow_mem hu _) hC s
   refine ⟨u ^ b * w, (Os d).mul_mem ((Os d).pow_mem hu _) hw, fun f hf => ?_⟩
   have e : u ^ b' = u ^ b * (u ^ 5 ^ M) ^ s := by rw [<- pow_mul, <- pow_add, <- hs, Nat.add_sub_cancel' h]
   rw [e, LinearMap.sub_apply, Module.End.mul_apply, hwe f hf, LinearMap.add_apply, Module.End.one_apply,
     Module.End.mul_apply, Qbs, map_add, map_smul, Module.End.mul_apply, add_sub_cancel_left]
 . obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' h).mp hbb
   obtain ⟨w, hw, hwe⟩ := cong_pow hd ((Os d).pow_mem hu _) hC s
   refine ⟨-(u ^ b' * w), (Os d).neg_mem ((Os d).mul_mem ((Os d).pow_mem hu _) hw), fun f hf => ?_⟩
   have e : u ^ b = u ^ b' * (u ^ 5 ^ M) ^ s := by rw [<- pow_mul, <- pow_add, <- hs, Nat.add_sub_cancel' h]
   rw [e, LinearMap.sub_apply, Module.End.mul_apply, hwe f hf, LinearMap.add_apply, Module.End.one_apply,
     Module.End.mul_apply, Qbs, map_add, map_smul, LinearMap.neg_apply,
     Module.End.mul_apply, smul_neg]
   abel
lemma Qnd {u : EF} (hu1 : u (fun _ => 1) = fun _ => 1) :
   ∀ m : ℕ, (u ^ m) (fun _ => 1) = fun _ => 1 := by
 intro m; induction m with
 | zero => rfl
 | succ m ih => rw [pow_succ, Module.End.mul_apply, hu1, ih]
lemma Qrl {u : EF} (hu : u ∈ Os d) (hu1 : u (fun _ => 1) = fun _ => 1)
   {n : ℕ} (hn5 : ¬ 5 ∣ n) :
   ∃ K N0 : ℕ, u ∈ Ot d N0 ∧ (∀ s < N0, d s ∈ AK d K s) ∧ ∃ G : Key -> Z5,
     EqI ((∑ k0 ∈ KS d K N0, scal (G k0) * mono d N0 k0) ^ n) u ∧
     (∑ k0 ∈ KS d K N0, scal (G k0) * mono d N0 k0) (fun _ => 1) = (fun _ => 1) ∧
     ∀ j : ℕ, ∃ y ∈ Ot d N0, ∃ w ∈ Os d, ∃ a : Key -> Z5, (∀ k, k ∈ KS d K N0 -> a k ∈ Coef.Lam) ∧
       (∀ k, ∃ c, G k = a k + (5 : Z5) ^ j * c) ∧
       EqI y (∑ k0 ∈ KS d K N0, scal (a k0) * mono d N0 k0) ∧ EqI (y ^ n) (u + F5 ^ j * w) := by
 classical
 have hc : ∀ k, Nat.Coprime n (5 ^ k) := fun k =>
   Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hn5).symm
 obtain ⟨M, hMm, hM1, hMC⟩ := exps hd hd1 hu hu1
 set b : ℕ -> ℕ := fun j => ((n : ZMod (5 ^ M j))⁻¹).val with hbdef
 have hbt : ∀ j, ∃ t, n * b j = 1 + 5 ^ M j * t := fun j => Qj4 (hM1 j) (hc _)
 have hbb : ∀ j, b (j + 1) ≡ b j [MOD 5 ^ M j] := fun j => Qj5 (hM1 j) (hMm (Nat.le_succ j)) hc
 obtain ⟨N0, hN0⟩ := Qev hd hu
 obtain ⟨K, hK, huK⟩ := Qme hd hN0
 have hvK : ∀ j, u ^ b j ∈ Qcb d K N0 := fun j => Qrj hd hK ((AK d K N0).pow_mem huK _)
 have hvO : ∀ j, u ^ b j ∈ Os d := fun j => (Os d).pow_mem hu _
 set τ : Key -> Fx := fun k0 => tau (K + 1) (-(S2R.norm N0 k0).1) (hpt (K + 1)) N0
   (Esh (fun _ => 4) N0 - Esh (S2R.norm N0 k0).2 N0)
 have hτ : ∀ k0, Inv sX (τ k0) := fun k0 => Qde (Qjq _ _ _ _ _)
 set a : ℕ -> Key -> Z5 := fun j k0 => Qdg K N0 (u ^ b j) k0
 have hdiff : ∀ j k0, ∃ c, a (j + 1) k0 - a j k0 = (5 : Z5) ^ (j + 1) * c := by
   intro j k0
   obtain ⟨w, -, hwe⟩ := factB hd hd1 hu (hMC j) (hbb j)
   refine ⟨w (τ k0) ((0 : Pt2), Esh (fun _ => 4) N0), ?_⟩
   have := congrFun (hwe (τ k0) (hτ k0)) ((0 : Pt2), Esh (fun _ => 4) N0)
   simp only [a, <- Qor]
   exact this
 have hgeo : ∀ k0 j, dist (a j k0) (a (j + 1) k0) ≤ 1 * (1 / 5 : ℝ) ^ j := by
   intro k0 j
   obtain ⟨c, hc⟩ := hdiff j k0
   rw [dist_comm, dist_eq_norm, hc, one_mul]
   exact (Qdn _ c).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j))
 have hlim : ∀ k0, ∃ L, Tendsto (fun j => a j k0) atTop (𝓝 L) := fun k0 =>
   cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 5) 1 (by norm_num) (hgeo k0))
 choose G hG using hlim
 have hclose : ∀ j k0, ∃ c, a (j + 1) k0 - G k0 = (5 : Z5) ^ j * c := by
   intro j k0
   have h1 := dist_le_of_le_geometric_of_tendsto (1 / 5) 1 (by norm_num) (hgeo k0) (hG k0) (j + 1)
   rw [dist_eq_norm] at h1
   apply Qnc
   refine h1.trans ?_
   rw [pow_succ]; norm_num
   rw [div_le_iff₀ (by norm_num)]; nlinarith [pow_pos (show (0 : ℝ) < 1 / 5 by norm_num) j]
 choose c hcc using hclose
 set v := ∑ k0 ∈ KS d K N0, scal (G k0) * mono d N0 k0 with hvdef
 have hmono : ∀ k0, mono d N0 k0 ∈ Os d := fun k0 => (Os d).mul_mem (Ql hd _) (Qfj hd _ _)
 have hvclose : ∀ j f, Inv sX f -> ∃ g, (v - u ^ b (j + 1)) f = (5 : Z5) ^ j • g := by
   intro j f hf
   refine ⟨∑ k0 ∈ KS d K N0, (-c j k0) • mono d N0 k0 f, ?_⟩
   rw [LinearMap.sub_apply, Qp9 hd (hvK (j + 1)) f hf, hvdef]
   simp only [LinearMap.sum_apply, Module.End.mul_apply, scal, LinearMap.smul_apply, Module.End.one_apply,
     <- Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
   refine Finset.sum_congr rfl fun k0 _ => ?_
   rw [<- sub_smul]
   congr 1
   have := hcc j k0
   simp only [a] at this
   linear_combination (-1 : Z5) * this
 have hcomm : ∀ x ∈ Os d, v * x = x * v := by
   intro x hx
   rw [hvdef, Finset.sum_mul, Finset.mul_sum]
   refine Finset.sum_congr rfl fun k0 _ => ?_
   rw [mul_assoc, Qn hd _ (hmono k0) _ hx, <- mul_assoc, Qbg, mul_assoc]
 refine ⟨K, N0, hN0, hK, G, fun f hf => ?_, ?_, fun j => ?_⟩
 . apply sub_eq_zero.mp
   apply Qg3
   intro j
   obtain ⟨g, hg⟩ := hvclose j f hf
   obtain ⟨t, ht⟩ := hbt (j + 1)
   obtain ⟨w, -, hwe⟩ := factA hd hd1 hu (hMC (j + 1)) ht
   set y := u ^ b (j + 1)
   have hgeom := (Commute.geom_sum₂_mul (show Commute v y from hcomm y (hvO _)) n)
   set S := ∑ i ∈ Finset.range n, v ^ i * y ^ (n - 1 - i)
   refine ⟨S g + (5 : Z5) ^ 2 • w f, ?_⟩
   have e1 : (v ^ n) f - u f = ((v ^ n - y ^ n) f) + ((y ^ n) f - u f) := by
     rw [LinearMap.sub_apply]; abel
   rw [e1, <- hgeom, Module.End.mul_apply, hg, map_smul, hwe f hf, add_sub_cancel_left, smul_add, smul_smul,
     <- pow_add]
 . apply sub_eq_zero.mp
   apply Qg3
   intro j
   obtain ⟨g, hg⟩ := hvclose j (fun _ => (1 : Z5)) (fun _ _ _ => rfl)
   refine ⟨g, ?_⟩
   rw [LinearMap.sub_apply, Qnd hd hd1 hu1] at hg
   exact hg
 . obtain ⟨t, ht⟩ := hbt (j + 1)
   obtain ⟨w, hw, hwe⟩ := factA hd hd1 hu (hMC (j + 1)) ht
   refine ⟨u ^ b (j + 1), (Ot d N0).pow_mem hN0 _, F5 ^ 2 * w, (Os d).mul_mem ((Os d).pow_mem Qi9 2) hw, a (j + 1),
     fun k hk => Qos hd (hvK (j + 1)) hk, fun k => ⟨-c j k, by linear_combination (-1 : Z5) * hcc j k⟩,
     Qp9 hd (hvK (j + 1)), fun f hf => ?_⟩
   rw [hwe f hf, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Qbs, Qbs,
     smul_smul, <- pow_add]
end R3
namespace R3
open Template TemplateF TemplateM FinalX CC S2R Chars YS BL Small
lemma Qjb {z : Ω5} (h : ∀ N : ℕ, ∃ w : Ω5, IsIntegral Z5 w ∧ z = (5 : Ω5) ^ N * w) :
   z = 0 := by
 set L := IntermediateField.adjoin Q5 {z}
 have hzI : IsIntegral Q5 z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
 have : FiniteDimensional Q5 L := IntermediateField.adjoin.finiteDimensional hzI
 have hzL : z ∈ L := IntermediateField.mem_adjoin_simple_self Q5 z
 set zL : L := ⟨z, hzL⟩
 set d := Module.finrank Q5 L
 have hd : 0 < d := Module.finrank_pos
 have hb : ∀ N : ℕ, ‖Algebra.norm Q5 zL‖ ≤ (5 : ℝ)⁻¹ ^ N := by
   intro N
   obtain ⟨w, hw, hzw⟩ := h N
   have h5 : (5 : Ω5) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
   have hwL : w ∈ L := by
     have : w = ((5 : Ω5) ^ N)⁻¹ * z := by rw [hzw, <- mul_assoc, inv_mul_cancel₀ h5, one_mul]
     rw [this]
     have h5L : (5 : Ω5) ∈ L := by
       have := L.algebraMap_mem (5 : Q5); rwa [map_ofNat] at this
     exact L.mul_mem (L.inv_mem (pow_mem h5L N)) hzL
   set wL : L := ⟨w, hwL⟩
   have hwLI : IsIntegral Z5 wL := by
     exact (isIntegral_algHom_iff ((IsScalarTower.toAlgHom Q5 L Ω5).restrictScalars Z5)
       Subtype.val_injective).mp hw
   have hnI := Algebra.isIntegral_norm (R := Z5) Q5 hwLI
   obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
   have hzwL : zL = algebraMap Q5 L ((5 : Q5) ^ N) * wL := by
     apply Subtype.ext; simp [zL, wL, hzw]; left; rw [map_ofNat]
   rw [hzwL, map_mul, Algebra.norm_algebraMap, <- hc, norm_mul, <- pow_mul]
   have hn5 : ‖(5 : Q5)‖ = (5 : ℝ)⁻¹ := by
     have := Padic.norm_p (p := 5); simpa using this
   rw [norm_pow, hn5]
   have hc1 : ‖(c : Q5)‖ ≤ 1 := c.2
   calc ((5 : ℝ)⁻¹) ^ (N * d) * ‖(algebraMap Z5 Q5 c)‖ ≤ ((5 : ℝ)⁻¹) ^ (N * d) * 1 :=
         mul_le_mul_of_nonneg_left hc1 (by positivity)
     _ = ((5 : ℝ)⁻¹) ^ (N * d) := mul_one _
     _ ≤ (5 : ℝ)⁻¹ ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num)
         (Nat.le_mul_of_pos_right N hd)
 have hn0 : Algebra.norm Q5 zL = 0 := by
   by_contra hne
   have hpos : 0 < ‖Algebra.norm Q5 zL‖ := norm_pos_iff.mpr hne
   obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (5 : ℝ)⁻¹ < 1)
   exact absurd (hb N) (not_le.mpr hN)
 have : zL = 0 := Algebra.norm_eq_zero_iff.mp hn0
 exact congrArg Subtype.val this
lemma int_nat (n : ℕ) : IsIntegral ℤ (n : Ω5) := by
 simpa using (isIntegral_algebraMap (R := ℤ) (A := Ω5) (x := (n : ℤ)))
def OI : Subring Ω5 where
 carrier := {y | ∃ m : ℕ, ¬ 3 ∣ m ∧ IsIntegral ℤ ((m : Ω5) * y)}
 one_mem' := ⟨1, by norm_num, by simpa using (isIntegral_one : IsIntegral ℤ (1 : Ω5))⟩
 zero_mem' := ⟨1, by norm_num, by simpa using (isIntegral_zero : IsIntegral ℤ (0 : Ω5))⟩
 add_mem' := by
   rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
   refine ⟨m * n, fun h => (Nat.Prime.dvd_mul Nat.prime_three).mp h |>.elim hm hn, ?_⟩
   have e : ((m * n : ℕ) : Ω5) * (a + b) = (n : Ω5) * ((m : Ω5) * a) + (m : Ω5) * ((n : Ω5) * b) := by
     push_cast; ring
   rw [e]
   exact ((int_nat n).mul ha).add ((int_nat m).mul hb)
 mul_mem' := by
   rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
   refine ⟨m * n, fun h => (Nat.Prime.dvd_mul Nat.prime_three).mp h |>.elim hm hn, ?_⟩
   have e : ((m * n : ℕ) : Ω5) * (a * b) = ((m : Ω5) * a) * ((n : Ω5) * b) := by push_cast; ring
   rw [e]; exact ha.mul hb
 neg_mem' := by
   rintro a ⟨m, hm, ha⟩
   exact ⟨m, hm, by rw [mul_neg]; exact ha.neg⟩
lemma Qn2 : (5 : Ω5)⁻¹ ∈ OI :=
 ⟨5, by norm_num, by
   have : ((5 : ℕ) : Ω5) * (5 : Ω5)⁻¹ = 1 := by push_cast; exact mul_inv_cancel₀ (by norm_num)
   rw [this]; exact isIntegral_one⟩
lemma Qfo {y : Ω5} {n : ℕ} (hn : 0 < n) (h : y ^ n ∈ OI) : y ∈ OI := by
 obtain ⟨m, hm, hi⟩ := h
 refine ⟨m, hm, IsIntegral.of_pow hn ?_⟩
 obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
 have e : ((m : Ω5) * y) ^ (k + 1) = (m : Ω5) ^ k * ((m : Ω5) * y ^ (k + 1)) := by ring
 rw [e]
 have := (int_nat (m ^ k)).mul hi
 simpa using this
lemma Qt8 {c : Z5} (hc : c ∈ Coef.Lam) : algebraMap Q5 Ω5 (c : Q5) ∈ OI := by
 obtain ⟨m, hm, hi⟩ := hc
 refine ⟨m, hm, ?_⟩
 have e : (m : Ω5) * algebraMap Q5 Ω5 (c : Q5) = algebraMap Q5 Ω5 ((m : Q5) * c) := by
   rw [map_mul, map_natCast]
 rw [e]; exact hi.map ((Algebra.ofId Q5 Ω5).restrictScalars ℤ)
lemma Qqa {c : Z5} (h : algebraMap Q5 Ω5 (c : Q5) ∈ OI) : c ∈ Coef.Lam := by
 obtain ⟨m, hm, hi⟩ := h
 refine ⟨m, hm, ?_⟩
 have e : (m : Ω5) * algebraMap Q5 Ω5 (c : Q5) = algebraMap Q5 Ω5 ((m : Q5) * c) := by
   rw [map_mul, map_natCast]
 rw [e] at hi
 exact (isIntegral_algHom_iff ((Algebra.ofId Q5 Ω5).restrictScalars ℤ)
   (algebraMap Q5 Ω5).injective).mp hi
def oiSub (G : Xs -> Ω5) : Subring (EF) where
 carrier := {o | ∃ ho : Qa o, ∃ l : Ω5, ext o ho G = l • G ∧ l ∈ OI}
 one_mem' := ⟨Qj, 1, by rw [Qb5, one_smul], OI.one_mem⟩
 zero_mem' := ⟨Qbm, 0, by rw [Qf2, zero_smul], OI.zero_mem⟩
 add_mem' := by
   rintro a b ⟨ha, l, hl, hlO⟩ ⟨hb, l', hl', hlO'⟩
   exact ⟨Q4 ha hb, l + l', by rw [Qdv ha hb, hl, hl', add_smul], OI.add_mem hlO hlO'⟩
 neg_mem' := by
   rintro a ⟨ha, l, hl, hlO⟩
   exact ⟨Qu ha, -l, by rw [Qdw ha, hl, neg_smul], OI.neg_mem hlO⟩
 mul_mem' := by
   rintro a b ⟨ha, l, hl, hlO⟩ ⟨hb, l', hl', hlO'⟩
   exact ⟨Qbi ha hb, l * l', by rw [Qdu ha hb, hl', Qee, hl, smul_smul, mul_comm],
     OI.mul_mem hlO hlO'⟩
lemma Qt9 (a : ℤ × ℤ) (g : Pt2) : chi a g ∈ OI := by
 obtain ⟨s, hs⟩ := Qh4 a g
 exact Qfo (by positivity : 0 < 5 ^ s) (by rw [hs]; exact OI.one_mem)
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t)
include hd
lemma Ot_OI {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) :
   ∀ t ≤ N, Ot d t ≤ oiSub (Fe a θ N) := by
 intro t
 induction t using Nat.strong_induction_on with
 | _ t ih =>
   intro htN
   apply Subring.closure_le.mpr
   rintro o ((⟨c, hc, rfl⟩ | ⟨b, rfl⟩) | ⟨s, hs, rfl⟩)
   . exact ⟨Q1 hc, algebraMap Q5 Ω5 (c : Q5), by rw [Qed hc, algebraMap_smul], Qt8 hc⟩
   . obtain ⟨hf, hev⟩ := Qjx a θ N b
     exact ⟨hf, chi a (-b), hev, Qt9 a (-b)⟩
   . refine Qbp d fun hs1 => ?_
     obtain ⟨hf, l, hl, hlO⟩ := ih s hs (by omega) (hd s)
     have hθ5 : θ s ^ 5 = l := by
       obtain ⟨ho, hev⟩ := hg.2 s (by omega)
       exact Qx (Qk hd hg) ⟨ho, hev⟩ ⟨hf, hl⟩
     have hEVT : EV (Qd s (d s)) (Fe a θ N) (θ s) := by
       have := EV_T hd hg (show s < N by omega) hs1
       rwa [Tsh, Qbc d hs1] at this
     obtain ⟨hfT, hevT⟩ := hEVT
     exact ⟨hfT, θ s, hevT, Qfo (by norm_num : 0 < 5) (by rw [hθ5]; exact hlO)⟩
lemma EV_OI {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) {o : EF}
   (ho : o ∈ Ot d N) {l : Ω5} (hl : EV o (Fe a θ N) l) : l ∈ OI := by
 obtain ⟨hf, l', hl', hlO⟩ := Ot_OI hd hg N le_rfl ho
 rw [Qx (Qk hd hg) hl ⟨hf, hl'⟩]; exact hlO
lemma EV_tm {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) (e : ℕ -> ℕ)
   (hz : ∀ t, d t = 1 -> e t = 0) : ∀ M ≤ N, EV (tm d e M) (Fe a θ N) (∏ t ∈ Finset.range M, θ t ^ e t) := by
 intro M
 induction M with
 | zero => intro _; simpa [tm] using Qgw (Fe a θ N)
 | succ M ih =>
   intro hM
   rw [Finset.prod_range_succ]
   refine Qb9 (ih (by omega)) ?_
   by_cases h1 : d M = 1
   . rw [hz M h1, pow_zero, pow_zero]; exact Qgw _
   . exact Qgx (EV_T hd hg (by omega) h1) _
lemma Qsu {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) (k : Key)
   (hz : ∀ t, d t = 1 -> k.2 t = 0) :
   EV (mono d N k) (Fe a θ N) (chi a (-k.1) * ∏ t ∈ Finset.range N, θ t ^ k.2 t) :=
 Qb9 (Qjx a θ N k.1) (EV_tm hd hg k.2 hz N le_rfl)
omit hd in
lemma Qn3 (a : ℤ × ℤ) (g : Pt2) : IsIntegral Z5 (chi a g) := by
 obtain ⟨s, hs⟩ := Qh4 a g
 exact IsIntegral.of_pow (by positivity : 0 < 5 ^ s) (by rw [hs]; exact isIntegral_one)
omit hd in
lemma Qne {o : EF} (ho : Qa o) {G : Xs -> Ω5}
   (hG : ∀ y, IsIntegral Z5 (G y)) (x : Xs) : IsIntegral Z5 (ext o ho G x) := by
 simp only [Chars.ext, Finsupp.sum]
 exact IsIntegral.sum _ fun y _ => by
   rw [Algebra.smul_def]; exact (Qbz _).mul (hG y)
omit hd in
lemma Qot (j : ℕ) : F5 ^ j = scal ((5 : Z5) ^ j) := by
 ext f x; rw [Qbs]; simp [scal]
variable (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1) (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f)
include hd1 hdu
lemma Qkl {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) {t : ℕ} (ht : t < N) :
   IsIntegral Z5 (θ t) ∧ IsIntegral Z5 (θ t)⁻¹ := by
 obtain ⟨ho, hev⟩ := hg.2 t ht
 obtain ⟨hf, l, q, hl, -, hli, -⟩ := Qdx hd hd1 hg t ht.le (hd t)
 have h5 : θ t ^ 5 = l := Qx (Qk hd hg) ⟨ho, hev⟩ ⟨hf, hl⟩
 have hθi : IsIntegral Z5 (θ t) := IsIntegral.of_pow (n := 5) (by norm_num) (by rw [h5]; exact hli)
 refine ⟨hθi, ?_⟩
 obtain ⟨e, he, hed⟩ := hdu t
 have heN : e ∈ Ot d N := Qq d ht.le he
 obtain ⟨hfe, le, q', hle, -, hlei, -⟩ := Qdx hd hd1 hg N le_rfl heN
 have h1 : le * θ t ^ 5 = 1 := by
   have hm := Qb9 ⟨hfe, hle⟩ ⟨ho, hev⟩
   obtain ⟨hfm, hm⟩ := hm
   have h2 : ext (e * d t) hfm (Fe a θ N) = ext 1 Qj (Fe a θ N) :=
     Qw hfm Qj (fun f hf => by rw [hed f hf]; rfl) (Qcv a θ N)
   rw [hm, Qb5] at h2
   by_contra hne
   apply Qk hd hg
   have : (le * θ t ^ 5 - 1) • Fe a θ N = 0 := by rw [sub_smul, h2, one_smul, sub_self]
   exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
 have hθ0 : θ t ≠ 0 := hg.1 t ht
 have e1 : (θ t)⁻¹ = θ t ^ 4 * le := by
   have h2 : θ t ^ 4 * le * θ t = 1 := by linear_combination h1
   exact (eq_inv_of_mul_eq_one_left h2).symm
 rw [e1]; exact (hθi.pow 4).mul hlei
lemma Qua {a : ℤ × ℤ} {θ : ℕ -> Ω5} {N : ℕ} (hg : Good (d := d) a θ N) (x : Xs) :
   IsIntegral Z5 (Fe a θ N x) := by
 simp only [Fe]
 exact (Qn3 a _).mul (IsIntegral.prod _ fun t ht =>
   (Qkl hd hd1 hdu hg (Finset.mem_range.mp ht)).2.pow _)
omit hd hd1 hdu in
lemma Qsv (a : ℤ × ℤ) (θ : ℕ -> Ω5) (N : ℕ) : Fe a θ N ((0 : Pt2), (0 : Jx)) = 1 := by
 simp [Fe, Qln]
lemma Qsw {u : EF} {K N0 n : ℕ} (hn : 0 < n) (hu : u ∈ Ot d N0) {G : Key -> Z5}
   (hj : ∀ j : ℕ, ∃ y ∈ Ot d N0, ∃ w ∈ Os d, ∃ a : Key -> Z5, (∀ k, k ∈ KS d K N0 -> a k ∈ Coef.Lam) ∧
       (∀ k, ∃ c, G k = a k + (5 : Z5) ^ j * c) ∧
       EqI y (∑ k0 ∈ KS d K N0, scal (a k0) * mono d N0 k0) ∧ EqI (y ^ n) (u + F5 ^ j * w))
   {a : ℤ × ℤ} {θ : ℕ -> Ω5} (hg : Good (d := d) a θ N0) :
   (∑ k ∈ KS d K N0, algebraMap Q5 Ω5 (G k : Q5) *
     (chi a (-k.1) * ∏ t ∈ Finset.range N0, θ t ^ k.2 t)) ∈ OI := by
 set lk : Key -> Ω5 := fun k => chi a (-k.1) * ∏ t ∈ Finset.range N0, θ t ^ k.2 t
 have hlk : ∀ k, IsIntegral Z5 (lk k) := fun k =>
   (Qn3 a _).mul (IsIntegral.prod _ fun t ht => (Qkl hd hd1 hdu hg (Finset.mem_range.mp ht)).1.pow _)
 obtain ⟨hfu, lu, hlu⟩ := Qby hd hg hu
 set lv := ∑ k ∈ KS d K N0, algebraMap Q5 Ω5 (G k : Q5) * lk k
 have key : lv ^ n = lu := by
   apply sub_eq_zero.mp
   apply Qjb
   intro j
   obtain ⟨y, hy, w, hw, aa, haΛ, hG, hyE, hyn⟩ := hj j
   choose c hc using hG
   set ly := ∑ k ∈ KS d K N0, algebraMap Q5 Ω5 (aa k : Q5) * lk k
   have hEVs : EV (∑ k ∈ KS d K N0, scal (aa k) * mono d N0 k) (Fe a θ N0) ly :=
     Qiv _ fun k hk => Qb9 (Qnv (haΛ k hk) _) (Qsu hd hg k (Qj3 hk).2.2.2)
   obtain ⟨hfs, hs⟩ := hEVs
   have hfy : Qa y := Qdd hd y (Qm d N0 hy)
   have hEVy : ext y hfy (Fe a θ N0) = ly • Fe a θ N0 := by
     rw [Qw hfy hfs hyE (Qcv a θ N0), hs]
   have hfn : Qa (y ^ n + -u) := Qdd hd _ ((Os d).add_mem ((Os d).pow_mem (Qm d N0 hy) n)
     ((Os d).neg_mem (Qm d N0 hu)))
   have hfw : Qa (F5 ^ j * w) := Qdd hd _ ((Os d).mul_mem ((Os d).pow_mem Qi9 j) hw)
   have hfwo : Qa w := Qdd hd w hw
   have e1 : ext (y ^ n + -u) hfn (Fe a θ N0) = (ly ^ n - lu) • Fe a θ N0 := by
     obtain ⟨hfp, hp⟩ := Qgx ⟨hfy, hEVy⟩ n
     rw [Qw hfn (Q4 hfp (Qu hfu)) (fun f _ => rfl) (Qcv a θ N0),
       Qdv hfp (Qu hfu), Qdw hfu, hp, hlu, sub_smul, sub_eq_add_neg]
   have e2 : ext (y ^ n + -u) hfn (Fe a θ N0) = ext (F5 ^ j * w) hfw (Fe a θ N0) :=
     Qw hfn hfw (fun f hf => by
       rw [LinearMap.add_apply, LinearMap.neg_apply, hyn f hf, LinearMap.add_apply]; abel) (Qcv a θ N0)
   have h5j : (5 : Z5) ^ j ∈ Coef.Lam := Coef.Lam.pow_mem (Coef.Qdt 5) j
   have e3 : ext (F5 ^ j * w) hfw (Fe a θ N0) = ((5 : Q5) ^ j) • ext w hfwo (Fe a θ N0) := by
     have hsc : F5 ^ j * w = scal ((5 : Z5) ^ j) * w := by rw [Qot]
     have := Qdu (Q1 h5j) hfwo (Fe a θ N0)
     rw [Qw hfw (Qbi (Q1 h5j) hfwo) (fun f _ => by rw [hsc])
       (Qcv a θ N0), this, Qed h5j]
     push_cast; rfl
   have hdiff : ly ^ n - lu = (5 : Ω5) ^ j * ext w hfwo (Fe a θ N0) ((0 : Pt2), (0 : Jx)) := by
     have := congrFun (e1.symm.trans (e2.trans e3)) ((0 : Pt2), (0 : Jx))
     rw [Pi.smul_apply, Pi.smul_apply, Qsv, smul_eq_mul, mul_one, Algebra.smul_def] at this
     rw [this, map_pow, map_ofNat]
   set X := ∑ k ∈ KS d K N0, algebraMap Q5 Ω5 (c k : Q5) * lk k
   have hlv : lv = ly + (5 : Ω5) ^ j * X := by
     simp only [lv, ly, X, Finset.mul_sum, <- Finset.sum_add_distrib]
     refine Finset.sum_congr rfl fun k _ => ?_
     rw [hc k, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, map_add, map_mul, map_pow]
     have : algebraMap Q5 Ω5 ((5 : Z5) : Q5) = 5 := by
       rw [show ((5 : Z5) : Q5) = 5 from Coef.coe5]; exact map_ofNat _ 5
     rw [this]; ring
   have hgeom := Commute.geom_sum₂_mul (Commute.all lv ly) n
   set S := ∑ i ∈ Finset.range n, lv ^ i * ly ^ (n - 1 - i)
   have hX : IsIntegral Z5 X := IsIntegral.sum _ fun k _ => (Qbz _).mul (hlk k)
   have hly : IsIntegral Z5 ly := IsIntegral.sum _ fun k _ => (Qbz _).mul (hlk k)
   have h5i : IsIntegral Z5 (5 : Ω5) := by
     have := isIntegral_algebraMap (R := Z5) (A := Ω5) (x := (5 : Z5))
     rwa [map_ofNat] at this
   have hlvi : IsIntegral Z5 lv := by rw [hlv]; exact hly.add ((h5i.pow j).mul hX)
   have hS : IsIntegral Z5 S := IsIntegral.sum _ fun i _ => (hlvi.pow _).mul (hly.pow _)
   have hW := Qne hfwo (Qua hd hd1 hdu hg) ((0 : Pt2), (0 : Jx))
   refine ⟨S * X + ext w hfwo (Fe a θ N0) ((0 : Pt2), (0 : Jx)), (hS.mul hX).add hW, ?_⟩
   have e4 : lv ^ n - lu = (lv ^ n - ly ^ n) + (ly ^ n - lu) := by ring
   rw [e4, <- hgeom, hdiff, hlv]; ring
 have hlu' : lu ∈ OI := EV_OI hd hg hu ⟨hfu, hlu⟩
 exact Qfo hn (by rw [key]; exact hlu')
end R3
namespace R3
open Template TemplateF TemplateM FinalX CC S2R Chars YS BL Small
lemma ez_OI {m : ℕ} {ξ : Ω5} (h1 : ξ ^ m = 1) (hm : 0 < m) (z : ZMod m) : K1.ez ξ z ∈ OI := by
 simp only [K1.ez]
 refine OI.pow_mem ?_ _
 exact Qfo hm (by rw [h1]; exact OI.one_mem)
lemma Qou (k : ℕ) : (((5 ^ k : ℕ) : Ω5))⁻¹ ∈ OI := by
 push_cast; rw [<- inv_pow]; exact OI.pow_mem Qn2 k
lemma Qov {K : ℕ} (A : (Fin 2 -> ZMod (5 ^ K)) -> Ω5)
   (h : ∀ b, ∑ x, A x * K1.ez (zz K) (K1.dot b x) ∈ OI) : ∀ x, A x ∈ OI := by
 classical
 haveI : NeZero (5 ^ K) := ⟨by positivity⟩
 intro x0
 have hξ := Qbr K
 have h1 : (zz K) ^ (5 ^ K) = 1 := hξ.pow_eq_one
 have key : ∑ b : Fin 2 -> ZMod (5 ^ K), K1.ez (zz K) (-(K1.dot b x0)) * ∑ x, A x * K1.ez (zz K) (K1.dot b x)
     = ((5 ^ K : ℕ) : Ω5) ^ 2 * A x0 := by
   simp only [Finset.mul_sum]
   rw [Finset.sum_comm]
   have e : ∀ x, ∑ b : Fin 2 -> ZMod (5 ^ K), K1.ez (zz K) (-(K1.dot b x0)) * (A x * K1.ez (zz K) (K1.dot b x))
       = A x * ∑ b, K1.ez (zz K) (K1.dot b (x - x0)) := by
     intro x; rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun b _ => ?_
     rw [<- K1.Qjs, sub_eq_add_neg, K1.Qea h1]; ring
   simp_rw [e, K1.Qf1 hξ, sub_eq_zero]
   simp [mul_comm]
 have hL : ∑ b : Fin 2 -> ZMod (5 ^ K), K1.ez (zz K) (-(K1.dot b x0)) * ∑ x, A x * K1.ez (zz K) (K1.dot b x) ∈ OI :=
   OI.sum_mem fun b _ => OI.mul_mem (ez_OI h1 (by positivity) _) (h b)
 rw [key] at hL
 have e2 : A x0 = ((((5 ^ K : ℕ) : Ω5))⁻¹) ^ 2 * (((5 ^ K : ℕ) : Ω5) ^ 2 * A x0) := by
   have h5 : ((5 ^ K : ℕ) : Ω5) ≠ 0 := by exact_mod_cast (show (5 ^ K : ℕ) ≠ 0 by positivity)
   field_simp
 rw [e2]; exact OI.mul_mem (OI.pow_mem (Qou K) 2) hL
lemma Qsx (B : ℕ -> Ω5) {ω : Ω5} (hω : ω ≠ 0) (hωi : ω⁻¹ ∈ OI)
   (h : ∀ c : ZMod 5, ∑ k ∈ Finset.range 5, B k * (ω * zz 1 ^ c.val) ^ k ∈ OI) : ∀ i < 5, B i ∈ OI := by
 intro i hi5
 set ζ := zz 1
 have hζ : IsPrimitiveRoot ζ 5 := by simpa using Qbr 1
 have hS : ∀ c : ZMod 5, ∑ k ∈ Finset.range 5, B k * ω ^ k * K1.ez ζ (c * (k : ZMod 5)) ∈ OI := by
   intro c
   have e : ∑ k ∈ Finset.range 5, B k * ω ^ k * K1.ez ζ (c * (k : ZMod 5))
       = ∑ k ∈ Finset.range 5, B k * (ω * ζ ^ c.val) ^ k := by
     refine Finset.sum_congr rfl fun k hk => ?_
     simp only [mul_pow, K1.ez]
     rw [ZMod.val_mul, <- pow_mul, <- pow_eq_pow_mod _ hζ.pow_eq_one]
     have hk5 : (k : ZMod 5).val = k := ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
     rw [hk5]; ring
   rw [e]; exact h c
 have h5 : (5 : Ω5) * (B i * ω ^ i) = ∑ c : ZMod 5, K1.ez ζ (-(c * (i : ZMod 5))) *
     (∑ k ∈ Finset.range 5, B k * ω ^ k * K1.ez ζ (c * (k : ZMod 5))) := by
   simp only [Finset.mul_sum]
   rw [Finset.sum_comm]
   have e2 : ∀ k ∈ Finset.range 5, ∑ c : ZMod 5, K1.ez ζ (-(c * (i : ZMod 5))) *
       (B k * ω ^ k * K1.ez ζ (c * (k : ZMod 5)))
       = B k * ω ^ k * ∑ c : ZMod 5, K1.ez ζ (c * ((k : ZMod 5) - (i : ZMod 5))) := by
     intro k _
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun c _ => ?_
     rw [mul_sub, sub_eq_add_neg, K1.Qea hζ.pow_eq_one]; ring
   rw [Finset.sum_congr rfl e2]
   simp_rw [K1.Qlm hζ]
   rw [Finset.sum_eq_single i]
   . simp; ring
   . intro k hk hki
     rw [if_neg]; · ring
     intro hh
     apply hki
     have := sub_eq_zero.mp hh
     have hk5 := Finset.mem_range.mp hk
     have := congrArg ZMod.val this
     rwa [ZMod.val_natCast_of_lt hk5, ZMod.val_natCast_of_lt hi5] at this
   . intro hh; exact absurd (Finset.mem_range.mpr hi5) hh
 have hL : (5 : Ω5) * (B i * ω ^ i) ∈ OI := by
   rw [h5]; exact OI.sum_mem fun c _ => OI.mul_mem (ez_OI hζ.pow_eq_one (by norm_num) _) (hS c)
 have e3 : B i = (5 : Ω5)⁻¹ * (ω⁻¹) ^ i * ((5 : Ω5) * (B i * ω ^ i)) := by
   rw [inv_pow]; field_simp
 rw [e3]; exact OI.mul_mem (OI.mul_mem Qn2 (OI.pow_mem hωi i)) hL
lemma Qow (a : ℤ × ℤ) (p : Pt2) : chi (-a) (-p) = chi a p := by
 simp [chi]
lemma Qqb {N : ℕ} (θ : ℕ -> Ω5) (F : (Fin (N + 1) -> Fin 5) -> Ω5) :
   ∑ e : Fin (N + 1) -> Fin 5, F e * ∏ t : Fin (N + 1), θ t ^ ((e t : Fin 5) : ℕ)
     = ∑ i : Fin 5, θ N ^ (i : ℕ) * ∑ e' : Fin N -> Fin 5, F (Fin.snoc e' i) * ∏ t : Fin N, θ t ^ ((e' t : Fin 5) : ℕ) := by
 rw [<- Fintype.sum_equiv (Fin.snocEquiv (fun _ => Fin 5)) (fun p => F (Fin.snocEquiv (fun _ => Fin 5) p) *
   ∏ t : Fin (N + 1), θ t ^ (((Fin.snocEquiv (fun _ => Fin 5) p) t : Fin 5) : ℕ)) _ (fun p => rfl),
   Fintype.sum_prod_type]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun e' _ => ?_
 simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
 rw [Fin.prod_univ_castSucc]
 simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]
 ring
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
 (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f)
include hd hd1 hdu
lemma Qub (K : ℕ) : ∀ N (D : (Fin 2 -> ZMod (5 ^ K)) -> (Fin N -> Fin 5) -> Ω5),
   (∀ x e (t : Fin N), d t = 1 -> e t ≠ 0 -> D x e = 0) →
   (∀ a θ, Good (d := d) a θ N →
     ∑ x, ∑ e, D x e * (chi a (-ptK K x) * ∏ t : Fin N, θ t ^ ((e t : Fin 5) : ℕ)) ∈ OI) →
   ∀ x e, D x e ∈ OI := by
 intro N
 induction N with
 | zero =>
   intro D _ hD x e
   have hsub : ∀ e' : Fin 0 -> Fin 5, e' = e := fun e' => Subsingleton.elim _ _
   apply Qov (fun x => D x e) (fun b => ?_) x
   have := hD (-bvec b) (fun _ => 1) (good_zero hd _ _)
   rw [Finset.sum_congr rfl (fun x _ => Fintype.sum_unique _)] at this
   simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Qow, Qnu] at this
   convert this using 5
 | succ N ih =>
   intro D hz hD x e
   rw [<- Fin.snoc_init_self e]
   set e' := Fin.init e
   set i := e (Fin.last N)
   have hzi : ∀ j : Fin 5, ∀ x e'' (t : Fin N), d t = 1 -> e'' t ≠ 0 -> D x (Fin.snoc e'' j) = 0 :=
     fun j x e'' t ht he => hz x _ (Fin.castSucc t) (by simpa using ht) (by simpa using he)
   have hsplit : ∀ (a : ℤ × ℤ) (θ : ℕ -> Ω5), ∑ x, ∑ e, D x e * (chi a (-ptK K x) * ∏ t : Fin (N + 1), θ t ^ ((e t : Fin 5) : ℕ))
       = ∑ j : Fin 5, θ N ^ (j : ℕ) * ∑ x, ∑ e'', D x (Fin.snoc e'' j) *
         (chi a (-ptK K x) * ∏ t : Fin N, θ t ^ ((e'' t : Fin 5) : ℕ)) := by
     intro a θ
     have h1 : ∀ x, ∑ e, D x e * (chi a (-ptK K x) * ∏ t : Fin (N + 1), θ t ^ ((e t : Fin 5) : ℕ))
         = ∑ j : Fin 5, θ N ^ (j : ℕ) * ∑ e'', D x (Fin.snoc e'' j) *
           (chi a (-ptK K x) * ∏ t : Fin N, θ t ^ ((e'' t : Fin 5) : ℕ)) := by
       intro x
       have := Qqb θ (fun e => D x e * chi a (-ptK K x))
       simp only [mul_assoc] at this ⊢
       exact this
     simp only [h1]
     rw [Finset.sum_comm]
     refine Finset.sum_congr rfl fun j _ => ?_
     rw [Finset.mul_sum]
   by_cases hN1 : d N = 1
   ·
     by_cases hi : i = 0
     . rw [hi]
       refine ih (fun x e'' => D x (Fin.snoc e'' 0)) (hzi 0) (fun a θ hg => ?_) x e'
       have hl1 : ∃ ho : Qa (d N), ext (d N) ho (Fe a θ N) = (1 : Ω5) • Fe a θ N := by
         obtain ⟨hfN, -, -⟩ := eig hd hg (hd N)
         exact ⟨hfN, by rw [Qkc hN1 hfN Qj, Qb5, one_smul]⟩
       have hg' := Qck hd hg hl1 (one_pow 5) one_ne_zero
       have := hD a _ hg'
       rw [hsplit] at this
       rw [Fin.sum_univ_succ] at this
       simp only [Function.update_self, one_pow, one_mul, Fin.val_zero] at this
       have hrest : ∀ j : Fin 4, ∑ x, ∑ e'' : Fin N -> Fin 5, D x (Fin.snoc e'' j.succ) *
           (chi a (-ptK K x) * ∏ t : Fin N, Function.update θ N 1 t ^ ((e'' t : Fin 5) : ℕ)) = 0 :=
         fun j => Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun e'' _ => by
           rw [hz x _ (Fin.last N) (by simpa using hN1) (by simp [Fin.succ_ne_zero]), zero_mul]
       simp only [hrest, mul_zero, Finset.sum_const_zero, add_zero] at this
       have hθ : ∀ t : Fin N, Function.update θ N 1 t = θ t := fun t => Function.update_of_ne (by omega) _ _
       simp only [hθ] at this
       exact this
     . rw [hz x _ (Fin.last N) (by simpa using hN1) (by simpa using hi)]; exact OI.zero_mem
   ·
     refine ih (fun x e'' => D x (Fin.snoc e'' i)) (hzi i) (fun a θ hg => ?_) x e'
     obtain ⟨hfN, l, hl⟩ := Qby hd hg (hd N)
     obtain ⟨ee, hee, hed⟩ := hdu N
     have hl0 : l ≠ 0 := Qf4 hd hg (Qq d (le_refl N) hee) hed ⟨hfN, hl⟩
     have hlO : l ∈ OI := EV_OI hd hg (hd N) ⟨hfN, hl⟩
     obtain ⟨hfe, le, hle⟩ := Qby hd hg (Qq d (le_refl N) hee)
     have hleO : le ∈ OI := EV_OI hd hg (Qq d (le_refl N) hee) ⟨hfe, hle⟩
     have hlel : le * l = 1 := by
       obtain ⟨hfm, hm⟩ := Qb9 ⟨hfe, hle⟩ ⟨hfN, hl⟩
       have h2 : ext (ee * d N) hfm (Fe a θ N) = ext 1 Qj (Fe a θ N) :=
         Qw hfm Qj (fun f hf => by rw [hed f hf]; rfl) (Qcv a θ N)
       rw [hm, Qb5] at h2
       by_contra hne
       apply Qk hd hg
       have : (le * l - 1) • Fe a θ N = 0 := by rw [sub_smul, h2, one_smul, sub_self]
       exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
     obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq l (by norm_num : 0 < 5)
     have hω0 : ω ≠ 0 := by rintro rfl; apply hl0; rw [<- hω]; norm_num
     have hωi : ω⁻¹ ∈ OI := by
       have e : ω⁻¹ = ω ^ 4 * le := by
         have h2 : ω ^ 4 * le * ω = 1 := by rw [<- hlel, <- hω]; ring
         exact (eq_inv_of_mul_eq_one_left h2).symm
       rw [e]
       exact OI.mul_mem (OI.pow_mem (Qfo (by norm_num : 0 < 5) (by rw [hω]; exact hlO)) 4) hleO
     set ζ := zz 1
     have hζ : IsPrimitiveRoot ζ 5 := by simpa using Qbr 1
     set B : Fin 5 -> Ω5 := fun j => ∑ x, ∑ e'' : Fin N -> Fin 5, D x (Fin.snoc e'' j) *
       (chi a (-ptK K x) * ∏ t : Fin N, θ t ^ ((e'' t : Fin 5) : ℕ))
     have hB : ∀ c : ZMod 5, ∑ k ∈ Finset.range 5,
         (fun k => if h : k < 5 then B ⟨k, h⟩ else 0) k * (ω * ζ ^ c.val) ^ k ∈ OI := by
       intro c
       have hζc : (ζ ^ c.val) ^ 5 = 1 := by rw [<- pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
       have hω' : (ω * ζ ^ c.val) ^ 5 = l := by rw [mul_pow, hζc, mul_one, hω]
       have hω'0 : ω * ζ ^ c.val ≠ 0 := mul_ne_zero hω0 (pow_ne_zero _ (hζ.ne_zero (by norm_num)))
       have hg' := Qck hd hg ⟨hfN, hl⟩ hω' hω'0
       have := hD a _ hg'
       rw [hsplit] at this
       have hθ : ∀ t : Fin N, Function.update θ N (ω * ζ ^ c.val) t = θ t :=
         fun t => Function.update_of_ne (by omega) _ _
       simp only [hθ, Function.update_self] at this
       rw [<- Fin.sum_univ_eq_sum_range]
       simp only [Fin.is_lt, dite_true]
       convert this using 2 with j
       rw [mul_comm]
     have := Qsx _ hω0 hωi hB i i.2
     simpa using this
end R3
namespace R3
open Template TemplateF TemplateM FinalX CC S2R Chars YS BL Small
def keyOf (K N : ℕ) (p : (Fin 2 -> ZMod (5 ^ K)) × (Fin N -> Fin 5)) : Key :=
 S2R.norm N (ptK K p.1, fun t => if h : t < N then ((p.2 ⟨t, h⟩ : Fin 5) : ℕ) else 0)
lemma Qsy {K : ℕ} {x x' : Fin 2 -> ZMod (5 ^ K)} (h : ptK K x - ptK K x' ∈ Gen.Lat) : x = x' := by
 haveI : NeZero (5 ^ K) := ⟨by positivity⟩
 funext i
 obtain ⟨n, hn⟩ := Q6.mp h i
 rw [Qz, Avg.Qbh, Avg.Qbh] at hn
 have h5 : (5 : ℚ) ^ K ≠ 0 := by positivity
 have e : (((x i).val : ℤ) - (x' i).val : ℚ) = (5 : ℚ) ^ K * n := by
   field_simp at hn; push_cast; linarith
 have e' : ((x i).val : ℤ) - (x' i).val = 5 ^ K * n := by exact_mod_cast e
 have h1 : (((x i).val : ℕ) : ℤ) < (5 : ℤ) ^ K := by exact_mod_cast ZMod.val_lt (x i)
 have h2 : (((x' i).val : ℕ) : ℤ) < (5 : ℤ) ^ K := by exact_mod_cast ZMod.val_lt (x' i)
 have h1' : (0 : ℤ) ≤ (((x i).val : ℕ) : ℤ) := Int.natCast_nonneg _
 have h2' : (0 : ℤ) ≤ (((x' i).val : ℕ) : ℤ) := Int.natCast_nonneg _
 have hP : (0 : ℤ) < (5 : ℤ) ^ K := pow_pos (by norm_num) K
 have hn0 : n = 0 := by
   rcases lt_trichotomy n 0 with hlt | heq | hgt
   . have : (5 : ℤ) ^ K * n ≤ -(5 ^ K) := by nlinarith
     linarith
   . exact heq
   . have : (5 : ℤ) ^ K * n ≥ 5 ^ K := by nlinarith
     linarith
 rw [hn0, mul_zero, sub_eq_zero] at e'
 exact ZMod.val_injective _ (by exact_mod_cast e')
lemma Qqc {K N : ℕ} : Function.Injective (keyOf K N) := by
 rintro ⟨x, e⟩ ⟨x', e'⟩ h
 simp only [keyOf, S2R.norm, Prod.mk.injEq] at h
 obtain ⟨h1, h2⟩ := h
 have hx : x = x' := by
   apply Qsy
   have := Quotient.out_inj.mp h1
   have h3 := QuotientAddGroup.eq.mp this
   have e3 : ptK K x - ptK K x' = -(-ptK K x + ptK K x') := by abel
   rw [e3]; exact Gen.Lat.neg_mem h3
 subst hx
 refine Prod.ext rfl (funext fun t => Fin.ext ?_)
 have := congrFun h2 t
 simp only [t.2, dif_pos, if_true] at this
 exact this
variable {d : ℕ -> EF} (hd : ∀ t, d t ∈ Ot d t) (hd1 : ∀ t, d t (fun _ => 1) = fun _ => 1)
 (hdu : ∀ t, ∃ e ∈ Ot d t, ∀ f, Inv sX f -> (e * d t) f = f)
include hd hd1 hdu
lemma Qsz {u : EF} (hu : u ∈ Os d) (hu1 : u (fun _ => 1) = fun _ => 1)
   (hue : ∃ e ∈ Os d, EqI (e * u) 1) {n : ℕ} (hn : 0 < n) (hn5 : ¬ 5 ∣ n) :
   ∃ w ∈ Os d, w (fun _ => 1) = (fun _ => 1) ∧ (∃ e ∈ Os d, EqI (e * w) 1) ∧ EqI (w ^ n) u := by
 classical
 obtain ⟨K, N0, hu0, -, G, hpow, hv1, hj⟩ := Qrl hd hd1 hu hu1 hn5
 haveI : NeZero (5 ^ K) := ⟨by positivity⟩
 set P : Key -> Prop := fun k => ∀ t, d t = 1 -> k.2 t = 0
 set D : (Fin 2 -> ZMod (5 ^ K)) -> (Fin N0 -> Fin 5) -> Ω5 := fun x e =>
   if P (keyOf K N0 (x, e)) then algebraMap Q5 Ω5 (G (keyOf K N0 (x, e)) : Q5) else 0
 have hKS : KS d K N0 = (Finset.univ.image (keyOf K N0)).filter P := rfl
 have hsum : ∀ F : Key -> Ω5, ∑ k ∈ KS d K N0, F k
     = ∑ x, ∑ e, if P (keyOf K N0 (x, e)) then F (keyOf K N0 (x, e)) else 0 := by
   intro F
   rw [hKS, Finset.sum_filter, Finset.sum_image (fun a _ b _ h => Qqc h), <- Finset.univ_product_univ,
     Finset.sum_product]
 have hlam : ∀ (a : ℤ × ℤ) (θ : ℕ -> Ω5) (x : Fin 2 -> ZMod (5 ^ K)) (e : Fin N0 -> Fin 5),
     chi a (-(keyOf K N0 (x, e)).1) * ∏ t ∈ Finset.range N0, θ t ^ (keyOf K N0 (x, e)).2 t
       = chi a (-ptK K x) * ∏ t : Fin N0, θ t ^ ((e t : Fin 5) : ℕ) := by
   intro a θ x e
   congr 1
   . have hl : -(keyOf K N0 (x, e)).1 - -ptK K x ∈ Gen.Lat := by
       have := Qe3 (ptK K x)
       have e2 : -(keyOf K N0 (x, e)).1 - -ptK K x = ptK K x - (QuotientAddGroup.mk (ptK K x) : Gen.Torus).out := by
         simp only [keyOf, S2R.norm]; abel
       rw [e2]; exact this
     have := Qjv a hl (-ptK K x)
     rw [show -ptK K x + (-(keyOf K N0 (x, e)).1 - -ptK K x) = -(keyOf K N0 (x, e)).1 by abel] at this
     exact this
   . rw [<- Fin.prod_univ_eq_prod_range]
     refine Finset.prod_congr rfl fun t _ => ?_
     simp [keyOf, S2R.norm, t.2]
 have hDO : ∀ x e, D x e ∈ OI := by
   apply Qub hd hd1 hdu K N0 D
   . intro x e t ht he
     simp only [D]
     rw [if_neg]
     intro hP
     apply he
     have := hP t ht
     simp only [keyOf, S2R.norm, t.2, dif_pos, if_true] at this
     exact Fin.ext this
   . intro a θ hg
     have := Qsw hd hd1 hdu hn hu0 hj hg
     rw [hsum] at this
     convert this using 3 with x _ e _
     simp only [D]
     split_ifs <;> simp [hlam]
 have hGΛ : ∀ k ∈ KS d K N0, G k ∈ Coef.Lam := by
   intro k hk
   rw [hKS, Finset.mem_filter, Finset.mem_image] at hk
   obtain ⟨⟨⟨x, e⟩, -, rfl⟩, hP⟩ := hk
   have := hDO x e
   simp only [D, if_pos hP] at this
   exact Qqa this
 set w := ∑ k ∈ KS d K N0, scal (G k) * mono d N0 k
 have hmono : ∀ k, mono d N0 k ∈ Os d := fun k => (Os d).mul_mem (Ql hd _) (Qfj hd _ _)
 have hw : w ∈ Os d := (Os d).sum_mem fun k hk =>
   (Os d).mul_mem (Subring.subset_closure (Or.inl (Or.inl ⟨_, hGΛ k hk, rfl⟩))) (hmono k)
 obtain ⟨e, he, hEq⟩ := hue
 refine ⟨w, hw, hv1, ⟨w ^ (n - 1) * e, (Os d).mul_mem ((Os d).pow_mem hw _) he, fun f hf => ?_⟩, hpow⟩
 have e1 : w ^ (n - 1) * e * w = e * w ^ n := by
   obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
   rw [Nat.add_sub_cancel]
   letI := osCR hd
   exact congrArg Subtype.val (show (⟨w, hw⟩ : Os d) ^ m * ⟨e, he⟩ * ⟨w, hw⟩ = ⟨e, he⟩ * (⟨w, hw⟩ : Os d) ^ (m + 1)
     by ring)
 rw [e1, Module.End.mul_apply, hpow f hf, <- Module.End.mul_apply]
 exact hEq f hf
end R3
namespace Top
open S2R Chars YS Book
lemma Qmf
   (R3 : ∀ u ∈ Os dd, u (fun _ => 1) = (fun _ => 1) -> (∃ e ∈ Os dd, EqI (e * u) 1) →
     ∀ n : ℕ, 0 < n -> ¬ 5 ∣ n -> ∃ w ∈ Os dd, w (fun _ => 1) = (fun _ => 1) ∧
       (∃ e ∈ Os dd, EqI (e * w) 1) ∧ EqI (w ^ n) u) :
   ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* Multiplicative ℝ) :=
 Inst.Qi7 hd_dd Qfm Qp3 h0_dd Qp2 (HR_dd R3)
end Top
namespace Top
open S2R Chars YS Book
lemma Quc :
   ∃ (G : Type) (_ : Group G), Nonempty (MulAut G ≃* Multiplicative ℝ) :=
 Qmf (fun _u hu hu1 hue _n hn hn5 => R3.Qsz hd_dd Qfm Qp3 hu hu1 hue hn hn5)
end Top

end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3925067.main) := by
 intro h
 obtain ⟨G, hG, hi⟩ := Top.Quc
 exact h ⟨G, hG, hi⟩
