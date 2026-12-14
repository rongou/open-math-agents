import OMAStatements.S_mo_106551
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.Partrec
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/- Proof developed from the project statement for MO 106551. Apache-2.0. -/
open Set Filter
open scoped Topology
namespace RadixProjection
theorem leftCut (S : Set ℝ) (closed : IsClosed S)
   (unbounded : ∀ x : ℝ, ∃ e ∈ S, e ≤ x) {x : ℝ} (hx : x ∉ S) :
   ∃ e ∈ S, e < x ∧ Disjoint (Ioc e x) S := by
 let T := S ∩ Iic x
 have ht : T.Nonempty := by
   obtain ⟨e, he, hle⟩ := unbounded x
   exact ⟨e, he, hle⟩
 have hb : BddAbove T := ⟨x, fun y hy => hy.2⟩
 have hc : IsClosed T := closed.inter isClosed_Iic
 have he : sSup T ∈ T := hc.csSup_mem ht hb
 refine ⟨sSup T, he.1, lt_of_le_of_ne he.2 (fun h => hx (h ▸ he.1)), ?_⟩
 rw [Set.disjoint_left]
 intro y hy hys
 exact (not_le_of_gt hy.1) (le_csSup hb ⟨hys,hy.2⟩)
end RadixProjection
namespace RadixProjection
def locus (p : ℕ) (hp : 0 < p) : AddSubgroup ℝ where
 carrier := {x | ∃ z : ℤ, ∃ k : ℕ, x = (z : ℝ) / (p:ℝ)^k}
 zero_mem' := ⟨0,0,by simp⟩
 add_mem' := by
   rintro x y ⟨z,k,rfl⟩ ⟨w,l,rfl⟩
   refine ⟨z*(p:ℤ)^l+w*(p:ℤ)^k,k+l,?_⟩
   push_cast
   rw [pow_add]
   have h1 : (p:ℝ)^k ≠ 0 := by positivity
   have h2 : (p:ℝ)^l ≠ 0 := by positivity
   field_simp
 neg_mem' := by
   rintro x ⟨z,k,rfl⟩
   exact ⟨-z,k,by simp [neg_div]⟩
lemma mem_locus_iff (p : ℕ) (hp : 0 < p) (x : ℝ) :
   x ∈ locus p hp ↔ ∃ z : ℤ, ∃ k : ℕ, x = (z : ℝ) / (p:ℝ)^k := Iff.rfl
lemma int_mem (p : ℕ) (hp : 0 < p) (z : ℤ) :
   (z : ℝ) ∈ locus p hp := ⟨z,0, by simp⟩
lemma pow_div_mem (p : ℕ) (hp : 0 < p) {x : ℝ} (hx : x ∈ locus p hp) (h : ℕ) :
   x / (p:ℝ)^h ∈ locus p hp := by
 obtain ⟨z,k,rfl⟩ := (mem_locus_iff p hp x).mp hx
 exact ⟨z,k+h,by rw [pow_add,div_div]⟩
lemma mul_nat_mem (p : ℕ) (hp : 0 < p) {x : ℝ} (hx : x ∈ locus p hp) (h : ℕ) :
   (h : ℝ) * x ∈ locus p hp := by
 simpa [nsmul_eq_mul] using (locus p hp).nsmul_mem hx h
theorem bounded_residue (p : ℕ) (hp : p.Prime)
   (d : ℕ) (hd : 0 < d) {x : ℝ} (hx : x ∈ locus p hp.pos) :
   ∃ j : ℕ, 0 < j ∧ j ≤ d ∧
     ∃ w ∈ locus p hp.pos, x - j = (d:ℝ) * w := by
 induction d using Nat.strong_induction_on generalizing x with
 | h d ih =>
   by_cases dvd : p ∣ d
   · obtain ⟨j,hj,hjd,w,hw,eq⟩ := ih (d/p) (Nat.div_lt_self hd hp.one_lt)
         (Nat.div_pos (Nat.le_of_dvd hd dvd) hp.pos) hx
     refine ⟨j,hj,hjd.trans (Nat.div_le_self _ _),w/(p:ℝ),?_,?_⟩
     · simpa using pow_div_mem p hp.pos hw 1
     · have hddiv := Nat.mul_div_cancel' dvd
       have fd : (p:ℝ) * ((d/p:ℕ):ℝ) = d := by exact_mod_cast hddiv
       rw [eq, ←fd]
       have hpn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
       field_simp
   · obtain ⟨z,k,rfl⟩ := (mem_locus_iff p hp.pos x).mp hx
     let q := p^k
     have hq : 0 < q := Nat.pow_pos hp.pos
     have hc : q.Coprime d := ((hp.coprime_iff_not_dvd).mpr dvd).pow_left k
     let u := Int.gcdA (q:ℤ) (d:ℤ)
     let v := Int.gcdB (q:ℤ) (d:ℤ)
     have bez : (1:ℤ) = ↑q*u+↑d*v := by
       have xg := Int.gcd_eq_gcd_ab (q:ℤ) (d:ℤ)
       rw [Int.gcd_natCast_natCast, show q.gcd d = 1 from hc] at xg
       exact xg
     let r : ℤ := (z*u-1) % (d:ℤ)
     let j : ℕ := r.toNat+1
     have hdn : (d:ℤ) ≠ 0 := by positivity
     have r0 : 0 ≤ r := Int.emod_nonneg _ hdn
     have rd : r < (d:ℤ) := Int.emod_lt_of_pos _ (by positivity)
     have jj : (j:ℤ) = r+1 := by simp [j,Int.toNat_of_nonneg r0]
     have bde : r + (d:ℤ) * ((z*u-1) / (d:ℤ)) = z*u-1 := Int.emod_add_mul_ediv _ _
     let W : ℤ := (z*u-1)/(d:ℤ)*(q:ℤ)+z*v
     have id : z - (j:ℤ)*(q:ℤ) = (d:ℤ)*W := by
       rw [jj]
       linear_combination z*bez - (q:ℤ)*bde
     refine ⟨j,by positivity,by omega,(W:ℝ)/(q:ℝ),⟨W,k,?_⟩,?_⟩
     · simp [q]
     · have qeq : (q:ℝ) = (p:ℝ)^k := by simp [q]
       rw [←qeq]
       have hqn : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
       have idr : (z:ℝ)-(j:ℝ)*(q:ℝ)=(d:ℝ)*(W:ℝ) := by exact_mod_cast id
       field_simp
       linear_combination idr
end RadixProjection
namespace RadixProjection
inductive CutFormula : Type where
 | atom : (ℝ → (ℕ → ℤ) → Prop) → CutFormula
 | not : CutFormula → CutFormula
 | and : CutFormula → CutFormula → CutFormula
 | existsInt : CutFormula → CutFormula
def CutFormula.holds : CutFormula → ℝ → (ℕ → ℤ) → Prop
 | .atom A, x, z => A x z
 | .not F, x, z => ¬ F.holds x z
 | .and F G, x, z => F.holds x z ∧ G.holds x z
 | .existsInt F, x, z => ∃ n : ℤ, F.holds x (fun i => Nat.casesOn i n z)
def CutFormula.atomsStable (E : ℝ → ℝ → Prop) : CutFormula → Prop
 | .atom A => ∀ x y, E x y → ∀ z, A x z ↔ A y z
 | .not F => F.atomsStable E
 | .and F G => F.atomsStable E ∧ G.atomsStable E
 | .existsInt F => F.atomsStable E
theorem sameComparison {S : Set ℝ} {e x y c : ℝ} (he : e < y)
   (hyx : y ≤ x) (dis : Disjoint (Ioc e x) S) (hc : c ∈ S) :
   (x < c ↔ y < c) ∧ (x = c ↔ y = c) := by
 rw [Set.disjoint_left] at dis
 have hnot : c ∉ Ioc e x := fun h => dis h hc
 refine ⟨⟨fun hx => hyx.trans_lt hx, ?_⟩, ?_⟩
 · intro hy
   by_contra! cx
   exact hnot ⟨he.trans hy,cx⟩
 · constructor
   · intro h
     exact (hnot ⟨h ▸ he.trans_le hyx,h ▸ le_rfl⟩).elim
   · intro h
     exact (hnot ⟨h ▸ he,h ▸ hyx⟩).elim
end RadixProjection
namespace RadixProjection
def mulHom (M : ℕ) : ℝ →+ ℝ where
 toFun x := (M : ℝ) * x
 map_zero' := mul_zero _
 map_add' := mul_add _
def mulLocus (p : ℕ) (hp : p.Prime) (M : ℕ) : AddSubgroup ℝ :=
 (locus p hp.pos).map (mulHom M)
lemma mulLocus_le (p : ℕ) (hp : p.Prime) (M : ℕ) :
   mulLocus p hp M ≤ locus p hp.pos := by
 rintro _ ⟨u,hu,rfl⟩
 exact mul_nat_mem p hp.pos hu M
theorem localization_congruence (p : ℕ) (hp : p.Prime) (a M : ℕ)
   (ha : 0<a) (hM : 0<M) {e x : ℝ}
   (he : (a:ℝ)*e ∈ locus p hp.pos) (hx : x ∈ locus p hp.pos) (h : ℕ) :
   ∃ j : ℕ, 0<j ∧ j≤a*M ∧ e+(j:ℝ)/((a:ℝ)*(p:ℝ)^h)-x ∈ mulLocus p hp M := by
 have hx' : (a:ℝ)*x-(a:ℝ)*e ∈ locus p hp.pos :=
   (locus p hp.pos).sub_mem (mul_nat_mem p hp.pos hx a) he
 have hpower : ((p:ℝ)^h)*((a:ℝ)*x-(a:ℝ)*e) ∈ locus p hp.pos := by
   simpa only [Nat.cast_pow] using mul_nat_mem p hp.pos hx' (p^h)
 obtain ⟨j,hj,hjd,w,hw,eq⟩ :=
   bounded_residue p hp (a*M) (Nat.mul_pos ha hM) hpower
 refine ⟨j,hj,hjd, -(w/(p:ℝ)^h), (locus p hp.pos).neg_mem (pow_div_mem p hp.pos hw h), ?_⟩
 change (M:ℝ)*(-(w/(p:ℝ)^h)) = e+(j:ℝ)/((a:ℝ)*(p:ℝ)^h)-x
 rw [Nat.cast_mul] at eq
 have hpn : (p:ℝ)^h ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
 have han : (a:ℝ) ≠ 0 := by positivity
 field_simp
 linear_combination eq
end RadixProjection
open Set Filter
open scoped Pointwise Topology
namespace RadixCuts
def decay (p : ℝ) : Set ℝ := insert 0 (range fun k : ℕ => (p⁻¹)^k)
theorem compact_decay (p : ℝ) (hp : 1<p) : IsCompact (decay p) := by
 have hq : |p⁻¹| < 1 := by
   rw [abs_of_pos (inv_pos.mpr (by linarith))]
   exact (inv_lt_one₀ (by linarith)).2 hp
 exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).isCompact_insert_range
def offsets (p : ℝ) : List ℤ → Set ℝ
 | [] => {0}
 | c :: cs => ((fun u : ℝ => (c:ℝ)*u) '' decay p) + offsets p cs
theorem offsets_compact (p : ℝ) (hp : 1<p) (l : List ℤ) :
   IsCompact (offsets p l) := by
 induction l with
 | nil => exact isCompact_singleton
 | cons c l ih =>
   exact ((compact_decay p hp).image (continuous_const.mul continuous_id)).add ih
def integerPoints : Set ℝ := range ((↑) : ℤ → ℝ)
def threshold (p : ℝ) (L a : ℝ) (l : List ℤ) : Set ℝ :=
 (fun x : ℝ => (L+x)/a) '' (offsets p l + integerPoints)
theorem threshold_closed (p L a : ℝ) (hp : 1<p) (ha : a ≠ 0) (l : List ℤ) :
   IsClosed (threshold p L a l) := by
 have closedZ : IsClosed integerPoints := Int.isClosedEmbedding_coe_real.isClosed_range
 have closedB : IsClosed (offsets p l + integerPoints) :=
   closedZ.vadd_left_of_isCompact (offsets_compact p hp l)
 let f : ℝ ≃ₜ ℝ := {
   toFun := fun x => (L+x)/a
   invFun := fun y => a*y-L
   left_inv := by
     intro x
     dsimp
     field_simp
     ring
   right_inv := by
     intro y
     dsimp
     field_simp
     ring
   continuous_toFun := by fun_prop
   continuous_invFun := by fun_prop
 }
 exact f.isClosedMap _ closedB
end RadixCuts
open scoped Pointwise Topology
namespace RadixCuts
open RadixProjection
theorem power_sum_split (p : ℕ) (L : List (ℤ × ℤ)) :
   ∃ n : ℤ, ∃ f ∈ offsets (p:ℝ) (L.map Prod.fst),
     (L.map (fun t => (t.1:ℝ)*(p:ℝ)^t.2)).sum = (n:ℝ) + f := by
 induction L with
 | nil => exact ⟨0,0,by simp [offsets],by simp⟩
 | cons t L ih =>
   obtain ⟨n,f,hf,eq⟩ := ih
   obtain ⟨c,z⟩ := t
   by_cases hz : 0≤z
   · let k := z.toNat
     have he : (k:ℤ)=z := Int.toNat_of_nonneg hz
     have member : f ∈ offsets (p:ℝ) (((c,z)::L).map Prod.fst) := by
       have hz₀ : (0:ℝ) ∈ (fun u : ℝ => (c:ℝ)*u) '' decay (p:ℝ) :=
         ⟨0,by simp [decay],by simp⟩
       have H := Set.add_mem_add hz₀ hf
       simpa only [zero_add,List.map_cons,offsets] using H
     refine ⟨n+c*(p:ℤ)^k,f,member,?_⟩
     simp only [List.map_cons,List.sum_cons]
     rw [eq,←he,zpow_natCast]
     push_cast
     ring
   · let k := (-z).toNat
     have he : (k:ℤ)= -z := Int.toNat_of_nonneg (by omega)
     have hzz : z = -(k:ℤ) := by omega
     have hv : (p:ℝ)^z ∈ decay (p:ℝ) := by
       apply Or.inr
       refine ⟨k,?_⟩
       change ((p:ℝ)⁻¹)^k = (p:ℝ)^z
       rw [hzz,zpow_neg,zpow_natCast,inv_pow]
     have hb : (c:ℝ)*(p:ℝ)^z ∈ (fun u : ℝ => (c:ℝ)*u) '' decay (p:ℝ) :=
       ⟨_,hv,rfl⟩
     refine ⟨n,(c:ℝ)*(p:ℝ)^z+f,Set.add_mem_add hb hf,?_⟩
     simp only [List.map_cons,List.sum_cons]
     rw [eq]
     ring
theorem threshold_covers (p : ℕ) (L a : ℝ) (l : List (ℤ × ℤ)) (m : ℤ) :
   (L+(m:ℝ)+(l.map (fun t => (t.1:ℝ)*(p:ℝ)^t.2)).sum)/a ∈
     threshold (p:ℝ) L a (l.map Prod.fst) := by
 obtain ⟨n,f,hf,eq⟩ := power_sum_split p l
 have hn : ((m+n:ℤ):ℝ) ∈ integerPoints := ⟨m+n,rfl⟩
 refine ⟨f+((m+n:ℤ):ℝ),Set.add_mem_add hf hn,?_⟩
 rw [eq]
 push_cast
 congr 1
 ring
theorem offsets_locus (p : ℕ) (hp : p.Prime) (l : List ℤ) :
   offsets (p:ℝ) l ⊆ locus p hp.pos := by
 induction l with
 | nil =>
   rintro v (rfl : v = 0)
   exact (locus p hp.pos).zero_mem
 | cons c l IH =>
   intro v hv
   change v ∈ ((fun u : ℝ => (c:ℝ)*u) '' decay (p:ℝ)) + offsets (p:ℝ) l at hv
   obtain ⟨g,hg,f,hf,rfl⟩ := Set.mem_add.mp hv
   change ∃ u ∈ decay (p:ℝ), (c:ℝ)*u = g at hg
   obtain ⟨u,hu,rfl⟩ := hg
   have hD : u ∈ locus p hp.pos := by
     rcases Set.mem_insert_iff.mp hu with hu0 | hu
     · rw [hu0]; exact (locus p hp.pos).zero_mem
     · change ∃ k : ℕ, ((p:ℝ)⁻¹)^k = u at hu
       obtain ⟨k,hk⟩ := hu
       rw [←hk]
       exact ⟨1,k,by rw [inv_pow]; simp⟩
   apply (locus p hp.pos).add_mem _ (IH hf)
   simpa [zsmul_eq_mul] using (locus p hp.pos).zsmul_mem hD c
theorem threshold_denom (p : ℕ) (hp : p.Prime) {L : ℝ} (hL : L ∈ locus p hp.pos)
   (a : ℕ) (ha : 0<a) (l : List ℤ) :
   ∀ e ∈ threshold (p:ℝ) L (a:ℝ) l, (a:ℝ)*e ∈ locus p hp.pos := by
 intro e he
 change ∃ v ∈ offsets (p:ℝ) l + integerPoints, (L+v)/(a:ℝ) = e at he
 obtain ⟨v,hv,rfl⟩ := he
 obtain ⟨f,hf,n,hn,rfl⟩ := Set.mem_add.mp hv
 change ∃ m : ℤ, (m:ℝ) = n at hn
 obtain ⟨m,rfl⟩ := hn
 have a0 : (a:ℝ) ≠ 0 := by positivity
 have eq : (a:ℝ) * ((L+(f+(m:ℝ)))/(a:ℝ)) = L+(f+(m:ℝ)) := by field_simp
 rw [eq]
 exact (locus p hp.pos).add_mem hL
   ((locus p hp.pos).add_mem (offsets_locus p hp l hf) (int_mem p hp.pos m))
end RadixCuts
namespace RadixProjection
theorem mulLocus_mono (p : ℕ) (hp : p.Prime) {m M : ℕ} (d : m ∣ M) :
   mulLocus p hp M ≤ mulLocus p hp m := by
 obtain ⟨k,rfl⟩ := d
 rintro _ ⟨u,hu,rfl⟩
 refine ⟨(k:ℝ)*u,mul_nat_mem p hp.pos hu k,?_⟩
 change (m:ℝ)*((k:ℝ)*u) = ((m*k:ℕ):ℝ)*u
 push_cast
 ring
def SameGap (p : ℕ) (hp : p.Prime) (M : ℕ) (S : Set ℝ) (x y : ℝ) : Prop :=
 ∃ e : ℝ, e < y ∧ y ≤ x ∧ Disjoint (Ioc e x) S ∧ y-x ∈ mulLocus p hp M
theorem congruence_atom_stable (p : ℕ) (hp : p.Prime) (M : ℕ) (S : Set ℝ)
   (m : ℕ) (hm : m ∣ M) (a : ℤ) (rhs : (ℕ → ℤ) → ℝ) :
   (CutFormula.atom (fun x z => (a:ℝ)*x+rhs z ∈ mulLocus p hp m)).atomsStable
     (SameGap p hp M S) :=
 fun x y ⟨_,_,_,_,hr⟩ z => by
   let H := mulLocus p hp m
   have hr' : y-x ∈ H := mulLocus_mono p hp hm hr
   have hg : (a:ℝ)*y+rhs z-((a:ℝ)*x+rhs z) ∈ H := by
     have eq : (a:ℝ)*y+rhs z-((a:ℝ)*x+rhs z) = (a:ℝ)*(y-x) := by ring
     rw [eq]
     simpa [zsmul_eq_mul] using H.zsmul_mem hr' a
   constructor
   · intro hx
     change (a:ℝ)*y+rhs z ∈ H
     have eq : (a:ℝ)*y+rhs z-((a:ℝ)*x+rhs z)+((a:ℝ)*x+rhs z) = (a:ℝ)*y+rhs z := by ring
     rw [←eq]; exact H.add_mem hg hx
   · intro hy
     change (a:ℝ)*x+rhs z ∈ H
     have eq : (a:ℝ)*y+rhs z-((a:ℝ)*y+rhs z-((a:ℝ)*x+rhs z)) = (a:ℝ)*x+rhs z := by ring
     rw [←eq]; exact H.sub_mem hy hg
end RadixProjection
namespace RadixCuts
open RadixProjection
structure Spec (p : ℕ) (hp : p.Prime) where
 center : ℝ
 center_mem : center ∈ locus p hp.pos
 denominator : ℕ
 den_pos : 0 < denominator
 coeffs : List ℤ
def Spec.set (s : Spec p hp) : Set ℝ :=
 threshold (p:ℝ) s.center (s.denominator:ℝ) s.coeffs
end RadixCuts
namespace RadixLowering
open RadixProjection
def denominatorShift (L : List (ℤ × ℤ)) : ℕ :=
 (L.map (fun u => (-u.2).toNat)).sum
def numerator (p : ℕ) (L : List (ℤ × ℤ)) (s : ℕ) : ℤ :=
 (L.map (fun u => u.1 * (p : ℤ)^((s : ℤ) + u.2).toNat)).sum
noncomputable def eval (p : ℕ) (L : List (ℤ × ℤ)) : ℝ :=
 (L.map (fun u => (u.1 : ℝ) * (p : ℝ) ^ u.2)).sum
lemma shift_bound {L : List (ℤ × ℤ)} {u : ℤ × ℤ} (hu : u ∈ L) :
   0 ≤ (denominatorShift L : ℤ) + u.2 := by
 have hm : (-u.2).toNat ∈ L.map (fun v => (-v.2).toNat) := List.mem_map_of_mem hu
 have hb : (-u.2).toNat ≤ denominatorShift L := List.le_sum_of_mem hm
 omega
theorem numerator_cast (p : ℕ) (hp : 0 < p) (L : List (ℤ × ℤ)) (s : ℕ)
   (h : ∀ u ∈ L, 0 ≤ (s : ℤ) + u.2) :
   (numerator p L s : ℝ) = (p : ℝ)^s * eval p L := by
 induction L with
 | nil => simp [numerator, eval]
 | cons u L ih =>
   have hh := h u (by simp)
   have hi := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
   have hp0 : (p : ℝ) ≠ 0 := by positivity
   rw [show numerator p (u :: L) s =
     u.1 * (p : ℤ)^((s : ℤ) + u.2).toNat + numerator p L s by rfl,
     show eval p (u :: L) = (u.1 : ℝ) * (p : ℝ)^u.2 + eval p L by rfl]
   push_cast
   rw [hi, mul_add, add_left_inj, ← zpow_natCast, Int.toNat_of_nonneg hh,
     zpow_add₀ hp0, zpow_natCast]
   ring
theorem sign_lower (p : ℕ) (hp : 0 < p) (L : List (ℤ × ℤ)) :
   (eval p L < 0 ↔ numerator p L (denominatorShift L) < 0) ∧
   (eval p L = 0 ↔ numerator p L (denominatorShift L) = 0) := by
 let s := denominatorShift L
 have hc := numerator_cast p hp L s (fun _ hu => shift_bound hu)
 have hpos : 0 < (p : ℝ)^s := by positivity
 constructor
 · change eval p L < 0 ↔ numerator p L s < 0
   rw [← Int.cast_lt_zero (R := ℝ), hc]
   constructor
   · exact mul_neg_of_pos_of_neg hpos
   · intro hh
     by_contra hn
     exact (not_lt_of_ge (mul_nonneg hpos.le (le_of_not_gt hn))) hh
 · change eval p L = 0 ↔ numerator p L s = 0
   rw [← Int.cast_eq_zero (α := ℝ), hc, mul_eq_zero]
   simp [hpos.ne']
theorem cast_mem_mulLocus (p : ℕ) (hp : p.Prime) (M : ℕ) (z : ℤ)
   (hc : Nat.Coprime M p) :
   (z : ℝ) ∈ mulLocus p hp M ↔ (M : ℤ) ∣ z := by
 constructor
 · rintro ⟨y, ⟨a,k,rfl⟩,eq⟩
   change (M : ℝ) * ((a : ℝ) / (p : ℝ)^k) = (z : ℝ) at eq
   rw [← mul_div_assoc, div_eq_iff (pow_ne_zero _ (by exact_mod_cast hp.ne_zero) : (p : ℝ)^k ≠ 0)] at eq
   have hi : (M : ℤ)*a = z * (p : ℤ)^k := by exact_mod_cast eq
   have hcop : IsCoprime (M : ℤ) (p : ℤ) :=
     Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_natCast_natCast] using hc.gcd_eq_one)
   exact (hcop.pow_right (n:=k)).dvd_of_dvd_mul_right ⟨a,hi.symm⟩
 · rintro ⟨a,rfl⟩
   exact ⟨(a : ℝ), int_mem p hp.pos a, by simp [mulHom]⟩
theorem scaled_mem (p : ℕ) (hp : p.Prime) (M s : ℕ) (x : ℝ) :
   (p : ℝ)^s * x ∈ mulLocus p hp M ↔ x ∈ mulLocus p hp M := by
 have hne : (p : ℝ)^s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
 constructor
 · rintro ⟨y,hy,eq⟩
   refine ⟨y/(p : ℝ)^s, pow_div_mem p hp.pos hy s, ?_⟩
   change (M : ℝ) * (y / (p : ℝ)^s) = x
   change (M : ℝ) * y = (p : ℝ)^s * x at eq
   rw [← mul_div_assoc, div_eq_iff hne, mul_comm x]
   exact eq
 · rintro ⟨y,hy,rfl⟩
   refine ⟨(p : ℝ)^s * y, ?_, ?_⟩
   · change (p : ℝ)^s * y ∈ locus p hp.pos
     simpa only [Nat.cast_pow] using mul_nat_mem p hp.pos hy (p^s)
   · simp [mulHom]; ring
theorem strip_p_part (p : ℕ) (hp : p.Prime) (M : ℕ) (x : ℝ) :
   x ∈ mulLocus p hp M ↔ x ∈ mulLocus p hp (ordCompl[p] M) := by
 let q := ordCompl[p] M
 let k := M.factorization p
 have he : (p : ℝ)^k * (q : ℝ) = (M : ℝ) := by
   exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self M p
 constructor
 · rintro ⟨y,hy,rfl⟩
   refine ⟨(p : ℝ)^k * y, ?_, ?_⟩
   · change (p : ℝ)^k * y ∈ locus p hp.pos
     simpa only [Nat.cast_pow] using mul_nat_mem p hp.pos hy (p^k)
   · simp [mulHom]
     rw [mul_left_comm, ← mul_assoc, he]
 · rintro ⟨y,hy,rfl⟩
   refine ⟨y/(p : ℝ)^k, pow_div_mem p hp.pos hy k, ?_⟩
   simp [mulHom]
   rw [← mul_div_assoc, div_eq_iff (pow_ne_zero _ (by exact_mod_cast hp.ne_zero) : (p : ℝ)^k ≠ 0)]
   rw [← he]
   ring
theorem congruence_lower (p : ℕ) (hp : p.Prime) (M : ℕ) (hM : M ≠ 0)
   (L : List (ℤ × ℤ)) :
   eval p L ∈ mulLocus p hp M ↔
     ((ordCompl[p] M : ℕ) : ℤ) ∣ numerator p L (denominatorShift L) := by
 let s := denominatorShift L
 have h := numerator_cast p hp.pos L s (fun _ hu => shift_bound hu)
 rw [← scaled_mem p hp M s, ← h, strip_p_part p hp,
   cast_mem_mulLocus p hp _ _ (Nat.coprime_ordCompl hp hM).symm]
end RadixLowering
namespace RadixLowering
open RadixProjection
def budget (L : List (ℤ × ℤ)) : ℕ :=
 (L.map (fun u => u.1.natAbs)).sum
theorem abs_eval_le_budget (p : ℕ) (hp : 0 < p) (L : List (ℤ × ℤ))
   (h : ∀ u ∈ L, u.2 ≤ 0) : |eval p L| ≤ (budget L : ℝ) := by
 induction L with
 | nil => simp [eval,budget]
 | cons u L ih =>
   have hu := h u (by simp)
   have hL := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
   have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
   have hp'' : 0 ≤ (p : ℝ) ^ u.2 := zpow_nonneg (by positivity) _
   have hh : |(u.1 : ℝ) * (p : ℝ) ^ u.2| ≤ (u.1.natAbs : ℝ) := by
     rw [abs_mul, abs_of_nonneg hp'', ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
     exact mul_le_of_le_one_right (by positivity) (zpow_le_one_of_nonpos₀ hp' hu)
   change |(u.1 : ℝ) * (p : ℝ) ^ u.2 + eval p L| ≤ ((u.1.natAbs + budget L : ℕ) : ℝ)
   push_cast
   exact (abs_add_le _ _).trans (add_le_add hh hL)
lemma eval_cons_zero (p : ℕ) (r : ℤ) (L : List (ℤ × ℤ)) :
   eval p ((r,0)::L) = (r : ℝ) + eval p L := by simp [eval]
theorem affine_sign_bound (p : ℕ) (hp : 0 < p) (z : ℤ) (L : List (ℤ × ℤ))
   (B : ℕ) (h : |eval p L| ≤ (B : ℝ)) :
   ( (z : ℝ) + eval p L < 0 ↔
       z < -(B : ℤ) ∨
       ∃ r : ℤ, -(B : ℤ) ≤ r ∧ r ≤ B ∧ z = r ∧
         numerator p ((r,0)::L) (denominatorShift ((r,0)::L)) < 0) ∧
   ( (z : ℝ) + eval p L = 0 ↔
       ∃ r : ℤ, -(B : ℤ) ≤ r ∧ r ≤ B ∧ z = r ∧
         numerator p ((r,0)::L) (denominatorShift ((r,0)::L)) = 0) := by
 obtain ⟨hl,hu⟩ := abs_le.mp h
 have hs (r : ℤ) :
     ((r : ℝ) + eval p L < 0 ↔ numerator p ((r,0)::L) (denominatorShift ((r,0)::L)) < 0) ∧
     ((r : ℝ) + eval p L = 0 ↔ numerator p ((r,0)::L) (denominatorShift ((r,0)::L)) = 0) := by
   simpa only [eval_cons_zero] using sign_lower p hp ((r,0)::L)
 constructor
 · constructor
   · intro hh
     by_cases hz : z < -(B : ℤ)
     · exact Or.inl hz
     · have hb : z ≤ (B : ℤ) := by
         by_contra he
         have hr : (B : ℝ) < (z : ℝ) := by exact_mod_cast lt_of_not_ge he
         linarith
       exact Or.inr ⟨z,le_of_not_gt hz,hb,rfl,(hs z).1.mp hh⟩
   · rintro (hz | ⟨r,_,_,rfl,hr⟩)
     · have hr : (z : ℝ) < -(B : ℝ) := by exact_mod_cast hz
       linarith
     · exact (hs _).1.mpr hr
 · constructor
   · intro hh
     have hb : (z : ℝ) ≤ (B : ℝ) := by linarith
     have hb' : -(B : ℝ) ≤ (z : ℝ) := by linarith
     exact ⟨z, by exact_mod_cast hb', by exact_mod_cast hb,rfl,(hs z).2.mp hh⟩
   · rintro ⟨r,_,_,rfl,hr⟩
     exact (hs _).2.mpr hr
theorem affine_congruence_lower (p : ℕ) (hp : p.Prime) (M : ℕ) (hM : M ≠ 0)
   (z : ℤ) (L : List (ℤ × ℤ)) :
   let q : ℤ := (ordCompl[p] M : ℕ)
   (z : ℝ) + eval p L ∈ mulLocus p hp M ↔
     ∃ r : ℤ, 0 ≤ r ∧ r < q ∧ q ∣ z-r ∧
       q ∣ numerator p ((r,0)::L) (denominatorShift ((r,0)::L)) := by
 let q : ℤ := (ordCompl[p] M : ℕ)
 have hq : 0 < q := by
   dsimp [q]
   exact_mod_cast Nat.ordCompl_pos p hM
 change (z : ℝ) + eval p L ∈ mulLocus p hp M ↔ _
 have hh (r : ℤ) (hr : q ∣ z - r) :
     ((z : ℝ) + eval p L ∈ mulLocus p hp M ↔
      q ∣ numerator p ((r,0)::L) (denominatorShift ((r,0)::L))) := by
   have hz : ((z-r : ℤ) : ℝ) ∈ mulLocus p hp (ordCompl[p] M) :=
     (cast_mem_mulLocus p hp _ _ (Nat.coprime_ordCompl hp hM).symm).mpr hr
   rw [← strip_p_part p hp M] at hz
   have hshift : (z : ℝ) + eval p L = (((z-r : ℤ) : ℝ) + eval p ((r,0)::L)) := by
     rw [eval_cons_zero]; push_cast; ring
   rw [hshift, ((mulLocus p hp M).add_mem_cancel_left hz), congruence_lower p hp M hM]
 constructor
 · intro h
   let r := z % q
   have hd : q ∣ z-r := by
     refine ⟨z/q,?_⟩
     have hz := Int.emod_add_mul_ediv z q
     dsimp [r]; omega
   exact ⟨r,Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq,hd,(hh r hd).mp h⟩
 · rintro ⟨r,_,_,hr,h⟩
   exact (hh r hr).mpr h
end RadixLowering
namespace RadixLowering
def negative (L : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
 L.filter (fun u => decide (u.2 < 0))
def integral (p : ℕ) (L : List (ℤ × ℤ)) : ℤ :=
 ((L.filter (fun u => decide (0 ≤ u.2))).map
     (fun u => u.1 * (p : ℤ)^u.2.toNat)).sum
theorem split_signs (p : ℕ) (L : List (ℤ × ℤ)) :
   eval p L = (integral p L : ℝ) + eval p (negative L) := by
 induction L with
 | nil => simp [eval,integral,negative]
 | cons u L ih =>
   rw [show eval p (u::L) = (u.1 : ℝ) * (p : ℝ)^u.2 + eval p L by rfl, ih]
   by_cases h : u.2 < 0
   · have nh : ¬ 0 ≤ u.2 := not_le.mpr h
     simp only [integral,negative,List.filter_cons,decide_eq_false nh,
       decide_eq_true h, Bool.false_eq_true, ↓reduceIte]
     have hc (v : ℤ × ℤ) (s : List (ℤ × ℤ)) :
         eval p (v::s) = (v.1 : ℝ) * (p : ℝ)^v.2 + eval p s := rfl
     rw [hc]
     ring
   · have nh : 0 ≤ u.2 := le_of_not_gt h
     simp only [integral,negative,List.filter_cons,decide_eq_true nh,
       decide_eq_false h, Bool.false_eq_true, ↓reduceIte,List.map_cons,List.sum_cons,
       Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
     have he : (u.2.toNat : ℤ) = u.2 := Int.toNat_of_nonneg nh
     rw [← zpow_natCast (p : ℝ), he]
     ring
lemma negative_nonpos {L : List (ℤ × ℤ)} {u : ℤ × ℤ} (hu : u ∈ negative L) :
   u.2 ≤ 0 := by
 have hh := (List.mem_filter.mp hu).2
 exact le_of_lt (of_decide_eq_true hh)
end RadixLowering
namespace RadixCompiler
open RadixLowering RadixProjection
inductive Term where
 | literal : ℤ → Term
 | var : ℕ → Term
 | add : Term → Term → Term
 | scale : ℤ → Term → Term
 | power : Term → Term
 | ifNonnegative : Term → Term → Term → Term
def Term.val (p : ℕ) (ρ : ℕ → ℤ) : Term → ℤ
 | .literal c => c
 | .var k => ρ k
 | .add a b => a.val p ρ + b.val p ρ
 | .scale c a => c * a.val p ρ
 | .power a => (p : ℤ) ^ (a.val p ρ).toNat
 | .ifNonnegative a b c => if 0 ≤ a.val p ρ then b.val p ρ else c.val p ρ
inductive Test where
 | lt : Term → Term → Test
 | eq : Term → Term → Test
 | dvd : ℕ → Term → Test
 | and : Test → Test → Test
 | or : Test → Test → Test
 | never : Test
def Test.holds (p : ℕ) (ρ : ℕ → ℤ) : Test → Prop
 | .lt a b => a.val p ρ < b.val p ρ
 | .eq a b => a.val p ρ = b.val p ρ
 | .dvd m a => (m : ℤ) ∣ a.val p ρ
 | .and A B => A.holds p ρ ∧ B.holds p ρ
 | .or A B => A.holds p ρ ∨ B.holds p ρ
 | .never => False
def any (L : List ℤ) (f : ℤ → Test) : Test :=
 L.foldr (fun r A => .or (f r) A) .never
theorem any_holds (p : ℕ) (ρ : ℕ → ℤ) (L : List ℤ) (f : ℤ → Test) :
   (any L f).holds p ρ ↔ ∃ r ∈ L, (f r).holds p ρ := by
 induction L with
 | nil => simp [any,Test.holds]
 | cons r L ih =>
   simp only [any,List.foldr_cons,Test.holds,List.mem_cons]
   constructor
   · rintro (hr | h)
     · exact ⟨r,Or.inl rfl,hr⟩
     · obtain ⟨j,hj,hj'⟩ := ih.mp h
       exact ⟨j,Or.inr hj,hj'⟩
   · rintro ⟨j,(rfl|hj),h⟩
     · exact Or.inl h
     · exact Or.inr (ih.mpr ⟨j,hj,h⟩)
def model (ρ : ℕ → ℤ) (p : ℕ) (L : List (ℤ × Term)) : List (ℤ × ℤ) :=
 L.map (fun t => (t.1,t.2.val p ρ))
def sumTerm (L : List Term) : Term :=
 L.foldr .add (.literal 0)
def whole (L : List (ℤ × Term)) : Term :=
 sumTerm (L.map (fun t => .ifNonnegative t.2 (.scale t.1 (.power t.2)) (.literal 0)))
def shift (L : List (ℤ × Term)) : Term :=
 sumTerm (L.map (fun t => .ifNonnegative t.2 (.literal 0) (.scale (-1) t.2)))
def shiftedTail (L : List (ℤ × Term)) (s : Term) : Term :=
 sumTerm (L.map (fun t =>
   .ifNonnegative t.2 (.literal 0) (.scale t.1 (.power (.add s t.2)))))
def trial (L : List (ℤ × Term)) (r : ℤ) : Term :=
 .add (.scale r (.power (shift L))) (shiftedTail L (shift L))
theorem whole_val (p : ℕ) (ρ : ℕ → ℤ) (L : List (ℤ × Term)) :
   (whole L).val p ρ = integral p (model ρ p L) := by
 induction L with
 | nil => rfl
 | cons t L ih =>
   change (Term.ifNonnegative t.2 (.scale t.1 (.power t.2)) (.literal 0)).val p ρ +
     (whole L).val p ρ = integral p ((t.1,t.2.val p ρ) :: model ρ p L)
   rw [ih]
   by_cases h : 0 ≤ t.2.val p ρ <;> simp [Term.val, h, integral]
theorem shift_val (p : ℕ) (ρ : ℕ → ℤ) (L : List (ℤ × Term)) :
   (shift L).val p ρ = (denominatorShift (negative (model ρ p L)) : ℤ) := by
 induction L with
 | nil => rfl
 | cons t L ih =>
   change (Term.ifNonnegative t.2 (.literal 0) (.scale (-1) t.2)).val p ρ +
     (shift L).val p ρ = (denominatorShift (negative ((t.1,t.2.val p ρ) :: model ρ p L)) : ℤ)
   rw [ih]
   by_cases h : 0 ≤ t.2.val p ρ
   · simp [Term.val,h,not_lt.mpr h,negative]
   · have h' : t.2.val p ρ < 0 := lt_of_not_ge h
     have h'' : ((-t.2.val p ρ).toNat : ℤ) = -t.2.val p ρ := Int.toNat_of_nonneg (by omega)
     simp [Term.val,h,h',negative,denominatorShift,h'']
theorem shiftedTail_val (p : ℕ) (ρ : ℕ → ℤ) (L : List (ℤ × Term))
   (s : Term) (n : ℕ) (hn : s.val p ρ = n) :
   (shiftedTail L s).val p ρ = numerator p (negative (model ρ p L)) n := by
 induction L with
 | nil => rfl
 | cons t L ih =>
   change (Term.ifNonnegative t.2 (.literal 0) (.scale t.1 (.power (.add s t.2)))).val p ρ +
     (shiftedTail L s).val p ρ = numerator p (negative ((t.1,t.2.val p ρ) :: model ρ p L)) n
   rw [ih]
   by_cases h : 0 ≤ t.2.val p ρ
   · simp [Term.val,h,not_lt.mpr h,negative]
   · simp [Term.val,h,lt_of_not_ge h,hn,negative,numerator]
theorem trial_val (p : ℕ) (ρ : ℕ → ℤ) (L : List (ℤ × Term)) (r : ℤ) :
   (trial L r).val p ρ =
     numerator p ((r,0)::negative (model ρ p L))
       (denominatorShift ((r,0)::negative (model ρ p L))) := by
 unfold trial
 simp only [Term.val, shift_val, Int.toNat_natCast]
 rw [shiftedTail_val p ρ L (shift L) _ (shift_val p ρ L)]
 have he : denominatorShift ((r,0)::negative (model ρ p L)) =
     denominatorShift (negative (model ρ p L)) := by
   simp only [denominatorShift, List.map_cons, List.sum_cons, Int.neg_zero, Int.toNat_zero, Nat.zero_add]
 rw [he]
 rfl
def allBudget (L : List (ℤ × Term)) : ℕ := (L.map (fun t => t.1.natAbs)).sum
theorem budget_le (p : ℕ) (ρ : ℕ → ℤ) (L : List (ℤ × Term)) :
   budget (negative (model ρ p L)) ≤ allBudget L := by
 induction L with
 | nil => simp [budget,negative,model,allBudget]
 | cons t L ih =>
   by_cases h : t.2.val p ρ < 0
   · simpa only [model,List.map_cons,negative,List.filter_cons,decide_eq_true h, ↓reduceIte,
       budget,List.sum_cons,allBudget,Nat.add_le_add_iff_left] using ih
   · have hm : budget (negative (model ρ p (t::L))) = budget (negative (model ρ p L)) := by
       simp [model,negative,h]
     rw [hm]
     exact ih.trans (Nat.le_add_left ..)
def rangeInt (a : ℤ) (n : ℕ) : List ℤ :=
 (List.range n).map (fun i : ℕ => a+(i:ℤ))
theorem mem_rangeInt (r a : ℤ) (n : ℕ) :
   r ∈ rangeInt a n ↔ a ≤ r ∧ r < a + (n : ℤ) := by
 unfold rangeInt
 constructor
 · intro hr
   obtain ⟨i,hi,eq⟩ := List.mem_map.mp hr
   have h := List.mem_range.mp hi
   omega
 · rintro ⟨hl,hu⟩
   apply List.mem_map.mpr
   refine ⟨(r-a).toNat,List.mem_range.mpr ?_,?_⟩ <;> omega
def offsets (L : List (ℤ × Term)) : List ℤ :=
 rangeInt (-(allBudget L : ℤ)) (2*allBudget L+1)
theorem mem_offsets (r : ℤ) (L : List (ℤ × Term)) :
   r ∈ offsets L ↔ -(allBudget L : ℤ) ≤ r ∧ r ≤ allBudget L := by
 rw [offsets,mem_rangeInt]
 omega
def lowerLt (a : Term) (L : List (ℤ × Term)) : Test :=
 let z := .add a (whole L)
 .or (.lt z (.literal (-(allBudget L : ℤ))))
   (any (offsets L) (fun r => .and (.eq z (.literal r)) (.lt (trial L r) (.literal 0))))
def lowerEq (a : Term) (L : List (ℤ × Term)) : Test :=
 let z := .add a (whole L)
 any (offsets L) (fun r => .and (.eq z (.literal r)) (.eq (trial L r) (.literal 0)))
def lowerDvd (p M : ℕ) (a : Term) (L : List (ℤ × Term)) : Test :=
 let z := .add a (whole L)
 let q := ordCompl[p] M
 any (rangeInt 0 q) (fun r => .and (.dvd q (.add z (.literal (-r)))) (.dvd q (trial L r)))
theorem lower_order_correct (p : ℕ) (hp : 0 < p) (ρ : ℕ → ℤ)
   (a : Term) (L : List (ℤ × Term)) :
   ((lowerLt a L).holds p ρ ↔ (a.val p ρ : ℝ) + eval p (model ρ p L) < 0) ∧
   ((lowerEq a L).holds p ρ ↔ (a.val p ρ : ℝ) + eval p (model ρ p L) = 0) := by
 let K := model ρ p L
 have hf := abs_eval_le_budget p hp (negative K) (fun _ hu => negative_nonpos hu)
 have hB : |eval p (negative K)| ≤ (allBudget L : ℝ) :=
   hf.trans (by exact_mod_cast budget_le p ρ L)
 have h := affine_sign_bound p hp (a.val p ρ + integral p K) (negative K) (allBudget L) hB
 have he : (a.val p ρ : ℝ) + eval p K =
     ((a.val p ρ + integral p K : ℤ) : ℝ) + eval p (negative K) := by
   rw [split_signs]; push_cast; ring
 change ((_ ↔ (a.val p ρ : ℝ) + eval p K < 0) ∧ (_ ↔ (a.val p ρ : ℝ) + eval p K = 0))
 rw [he, h.1, h.2]
 simp only [lowerLt,lowerEq,Test.holds, Term.val, any_holds, mem_offsets, whole_val, trial_val, and_assoc]
 exact ⟨Iff.rfl,Iff.rfl⟩
theorem lower_congruence_correct (p : ℕ) (hp : p.Prime) (M : ℕ) (hM : M ≠ 0)
   (ρ : ℕ → ℤ) (a : Term) (L : List (ℤ × Term)) :
   (lowerDvd p M a L).holds p ρ ↔ (a.val p ρ : ℝ) + eval p (model ρ p L) ∈ mulLocus p hp M := by
 let K := model ρ p L
 have he : (a.val p ρ : ℝ) + eval p K =
     ((a.val p ρ + integral p K : ℤ) : ℝ) + eval p (negative K) := by
   rw [split_signs]; push_cast; ring
 change (lowerDvd p M a L).holds p ρ ↔ (a.val p ρ : ℝ) + eval p K ∈ mulLocus p hp M
 have hh := affine_congruence_lower p hp M hM (a.val p ρ + integral p K) (negative K)
 dsimp only at hh
 rw [he,hh]
 simp only [lowerDvd, any_holds, mem_rangeInt, zero_add, Test.holds, Term.val, whole_val, trial_val,
   sub_eq_add_neg,and_assoc]
 exact Iff.rfl
end RadixCompiler
namespace OMA.S_mo_106551
lemma right_lt_pair_of_pos (a b : ℕ) (ha : 0 < a) : b < Nat.pair a b := by
 unfold Nat.pair
 split
 · have hb : 1 ≤ b := by omega
   have he : b ≤ b*b := by simpa using Nat.mul_le_mul_right b hb
   omega
 · omega
def Term.read (n : ℕ) : ℕ → ℕ → Option (Term n)
 | 0, _ => none
 | fuel+1, c =>
   let (tag,body) := Nat.unpair c
   match tag with
   | 0 => if h : body < n then some (.var ⟨body,h⟩) else none
   | 1 => if body = 0 then some .zero else none
   | 2 => if body = 0 then some .one else none
   | 3 => do
     let (x,y) := Nat.unpair body
     return .add (← read n fuel x) (← read n fuel y)
   | _ => none
theorem Term.read_code {n : ℕ} (t : Term n) (fuel : ℕ) (h : t.code < fuel) :
   Term.read n fuel t.code = some t := by
 induction t generalizing fuel with
 | var i =>
   cases fuel with
   | zero => omega
   | succ fuel => simp [Term.read,Term.code,Nat.unpair_pair,i.isLt]
 | zero =>
   cases fuel with
   | zero => omega
   | succ fuel => simp [Term.read,Term.code,Nat.unpair_pair]
 | one =>
   cases fuel with
   | zero => omega
   | succ fuel => simp [Term.read,Term.code,Nat.unpair_pair]
 | add x y hx hy =>
   cases fuel with
   | zero => omega
   | succ fuel =>
     have hb : Nat.pair x.code y.code < Nat.pair 3 (Nat.pair x.code y.code) :=
       right_lt_pair_of_pos 3 _ (by decide)
     change Nat.pair 3 (Nat.pair x.code y.code) < fuel+1 at h
     have hx' := Nat.left_le_pair x.code y.code
     have hy' := Nat.right_le_pair x.code y.code
     simp [Term.read,Term.code,Nat.unpair_pair,hx fuel (by omega),hy fuel (by omega)]
def Formula.read (n : ℕ) : ℕ → ℕ → Option (Formula n)
 | 0, _ => none
 | fuel+1, c =>
   let (tag,body) := Nat.unpair c
   match tag with
   | 0 => do
     let (x,y) := Nat.unpair body
     return .eq (← Term.read n (fuel+1) x) (← Term.read n (fuel+1) y)
   | 1 => do
     let (x,y) := Nat.unpair body
     return .lt (← Term.read n (fuel+1) x) (← Term.read n (fuel+1) y)
   | 2 => return .isInteger (← Term.read n (fuel+1) body)
   | 3 => do
     let (x,y) := Nat.unpair body
     return .powerGraph (← Term.read n (fuel+1) x) (← Term.read n (fuel+1) y)
   | 4 => return .neg (← read n fuel body)
   | 5 => do
     let (φ,ψ) := Nat.unpair body
     return .conj (← read n fuel φ) (← read n fuel ψ)
   | 6 => return .all (← read (n+1) fuel body)
   | _ => none
private theorem descendants_lt (tag x y fuel : ℕ)
   (h : Nat.pair tag (Nat.pair x y) < fuel) : x < fuel ∧ y < fuel := by
 exact ⟨(Nat.left_le_pair x y).trans_lt
   ((Nat.right_le_pair tag (Nat.pair x y)).trans_lt h),
   (Nat.right_le_pair x y).trans_lt ((Nat.right_le_pair tag (Nat.pair x y)).trans_lt h)⟩
theorem Formula.read_code {n : ℕ} (φ : Formula n) (fuel : ℕ) (h : φ.code < fuel) :
   Formula.read n fuel φ.code = some φ := by
 induction φ generalizing fuel with
 | eq x y =>
   cases fuel with
   | zero => omega
   | succ fuel =>
     obtain ⟨hx,hy⟩ := descendants_lt 0 x.code y.code _ h
     simp [Formula.read,Formula.code,Nat.unpair_pair,Term.read_code x _ hx,Term.read_code y _ hy]
 | lt x y =>
   cases fuel with
   | zero => omega
   | succ fuel =>
     obtain ⟨hx,hy⟩ := descendants_lt 1 x.code y.code _ h
     simp [Formula.read,Formula.code,Nat.unpair_pair,Term.read_code x _ hx,Term.read_code y _ hy]
 | isInteger x =>
   cases fuel with
   | zero => omega
   | succ fuel =>
     have hx := (Nat.right_le_pair 2 x.code).trans_lt h
     simp [Formula.read,Formula.code,Nat.unpair_pair,Term.read_code x _ hx]
 | powerGraph x y =>
   cases fuel with
   | zero => omega
   | succ fuel =>
     obtain ⟨hx,hy⟩ := descendants_lt 3 x.code y.code _ h
     simp [Formula.read,Formula.code,Nat.unpair_pair,Term.read_code x _ hx,Term.read_code y _ hy]
 | neg f ih =>
   cases fuel with
   | zero => omega
   | succ fuel =>
     have h₁ := right_lt_pair_of_pos 4 f.code (by decide)
     change Nat.pair 4 f.code < fuel+1 at h
     simp [Formula.read,Formula.code,Nat.unpair_pair,ih fuel (by omega)]
 | conj f g ihf ihg =>
   cases fuel with
   | zero => omega
   | succ fuel =>
     have h₁ := right_lt_pair_of_pos 5 (Nat.pair f.code g.code) (by decide)
     change Nat.pair 5 (Nat.pair f.code g.code) < fuel+1 at h
     have hg : Nat.pair 5 (Nat.pair f.code g.code) ≤ fuel := by omega
     have hres : Nat.pair f.code g.code < fuel := h₁.trans_le hg
     have hf := (Nat.left_le_pair f.code g.code).trans_lt hres
     have hg := (Nat.right_le_pair f.code g.code).trans_lt hres
     simp [Formula.read,Formula.code,Nat.unpair_pair,ihf fuel hf,ihg fuel hg]
 | all f ih =>
   cases fuel with
   | zero => omega
   | succ fuel =>
     have h₁ := right_lt_pair_of_pos 6 f.code (by decide)
     change Nat.pair 6 f.code < fuel+1 at h
     simp [Formula.read,Formula.code,Nat.unpair_pair,ih fuel (by omega)]
def Formula.decode (n c : ℕ) : Option (Formula n) := read n (c+1) c
theorem Formula.decode_code {n : ℕ} (φ : Formula n) :
   Formula.decode n φ.code = some φ :=
 Formula.read_code φ _ (Nat.lt_succ_self _)
end OMA.S_mo_106551
namespace OMA.S_mo_106551
open RadixProjection
inductive MixedTerm (n m : ℕ) where
 | loc : Fin n → MixedTerm n m
 | int : Fin m → MixedTerm n m
 | power : Fin m → MixedTerm n m
 | const : ℤ → MixedTerm n m
 | plus : MixedTerm n m → MixedTerm n m → MixedTerm n m
 | minus : MixedTerm n m → MixedTerm n m → MixedTerm n m
noncomputable def MixedTerm.eval (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) : MixedTerm n m → ℝ
 | .loc i => v i
 | .int i => (z i : ℝ)
 | .power i => (p : ℝ) ^ z i
 | .const c => (c : ℝ)
 | .plus x y => x.eval p v z + y.eval p v z
 | .minus x y => x.eval p v z - y.eval p v z
def Term.prepare (m : ℕ) : Term n → MixedTerm n m
 | .var i => .loc i
 | .zero => .const 0
 | .one => .const 1
 | .add x y => .plus (x.prepare m) (y.prepare m)
theorem Term.eval_prepare (p : ℕ) (v : Fin n → ℚ) (z : Fin m → ℤ) (t : Term n) :
   (t.prepare m).eval p (fun i => (v i : ℝ)) z = (t.eval v : ℝ) := by
 induction t <;> simp_all [Term.prepare,Term.eval,MixedTerm.eval,Rat.cast_add]
inductive Mixed : ℕ → ℕ → Type where
 | eqZero : MixedTerm n m → Mixed n m
 | ltZero : MixedTerm n m → Mixed n m
 | not : Mixed n m → Mixed n m
 | and : Mixed n m → Mixed n m → Mixed n m
 | allLoc : Mixed (n+1) m → Mixed n m
 | someInt : Mixed n (m+1) → Mixed n m
def Mixed.realize (p : ℕ) (hp : 0 < p) :
   {n m : ℕ} → Mixed n m → (Fin n → ℝ) → (Fin m → ℤ) → Prop
 | _, _, .eqZero t, v,z => t.eval p v z = 0
 | _, _, .ltZero t, v,z => t.eval p v z < 0
 | _, _, .not f, v,z => ¬ f.realize p hp v z
 | _, _, .and f g, v,z => f.realize p hp v z ∧ g.realize p hp v z
 | _, _, .allLoc f, v,z => ∀ x : ℝ, x ∈ locus p hp → f.realize p hp (Fin.snoc v x) z
 | _, _, .someInt f, v,z => ∃ x : ℤ, f.realize p hp v (Fin.snoc z x)
def Formula.prepare {n : ℕ} (m : ℕ) : Formula n → Mixed n m
 | .eq s t => .eqZero (.minus (s.prepare m) (t.prepare m))
 | .lt s t => .ltZero (.minus (s.prepare m) (t.prepare m))
 | .isInteger t => .someInt (.eqZero (.minus (t.prepare (m+1)) (.int (Fin.last m))))
 | .powerGraph s t => .someInt (.and
     (.eqZero (.minus (s.prepare (m+1)) (.int (Fin.last m))))
     (.eqZero (.minus (t.prepare (m+1)) (.power (Fin.last m)))))
 | .neg f => .not (f.prepare m)
 | .conj f g => .and (f.prepare m) (g.prepare m)
 | .all f => .allLoc (f.prepare m)
lemma rational_locus (p : ℕ) (hp : 0 < p) (x : ℚ) :
   (x : ℝ) ∈ locus p hp ↔ InLocalization p x := by
 constructor
 · rintro ⟨a,k,eq⟩
   refine ⟨a,k,?_⟩
   exact_mod_cast eq
 · rintro ⟨a,k,rfl⟩
   refine ⟨a,k,?_⟩
   push_cast
   rfl
lemma locus_has_rational (p : ℕ) (hp : 0 < p) (x : ℝ) (h : x ∈ locus p hp) :
   ∃ q : ℚ, InLocalization p q ∧ (q : ℝ) = x := by
 obtain ⟨a,k,rfl⟩ := h
 exact ⟨(a:ℚ)/(p:ℚ)^k,⟨a,k,rfl⟩,by push_cast; rfl⟩
lemma cast_snoc (v : Fin n → ℚ) (q : ℚ) :
   (fun i => ((@Fin.snoc n (fun _ => ℚ) v q i : ℚ) : ℝ)) = @Fin.snoc n (fun _ => ℝ) (fun i => (v i : ℝ)) (q:ℝ) := by
 funext i
 refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
theorem Formula.prepare_realize (p : ℕ) (hp : 0 < p) {n : ℕ} (f : Formula n)
   {m : ℕ} (v : Fin n → ℚ) (z : Fin m → ℤ) :
   (f.prepare m).realize p hp (fun i => (v i : ℝ)) z ↔ f.realize p v := by
 induction f with
 | eq s t =>
   simp [Formula.prepare,Mixed.realize, MixedTerm.eval, Term.eval_prepare, sub_eq_zero,
     Formula.realize]
 | lt s t =>
   simp [Formula.prepare,Mixed.realize,MixedTerm.eval,Term.eval_prepare,sub_neg,Formula.realize]
 | isInteger t =>
   have h (q : ℚ) (a : ℤ) : (q : ℝ) = (a : ℝ) ↔ q = (a : ℚ) := by
     rw [← Rat.cast_intCast (α := ℝ) a, Rat.cast_inj]
   simp [Formula.prepare,Mixed.realize,MixedTerm.eval,Term.eval_prepare,sub_eq_zero,
     Formula.realize,h]
 | powerGraph s t =>
   have h (q : ℚ) (a : ℤ) : (q : ℝ) = (a : ℝ) ↔ q = (a : ℚ) := by
     rw [← Rat.cast_intCast (α := ℝ) a, Rat.cast_inj]
   have h' (q : ℚ) (a : ℤ) : (q : ℝ) = (p : ℝ)^a ↔ q = (p : ℚ)^a := by
     rw [← Rat.cast_natCast (α := ℝ) p, ← Rat.cast_zpow (α := ℝ) (p:ℚ) a, Rat.cast_inj]
   simp [Formula.prepare,Mixed.realize,MixedTerm.eval,Term.eval_prepare,sub_eq_zero,
     Formula.realize,h,h']
 | neg f ih =>
   exact not_congr (ih v)
 | conj f g ihf ihg =>
   exact and_congr (ihf v) (ihg v)
 | all f ih =>
   constructor
   · intro h q hq
     have hu := h (q:ℝ) ((rational_locus p hp q).mpr hq)
     rw [← cast_snoc v q] at hu
     exact (ih (Fin.snoc v q)).mp hu
   · intro h x hx
     obtain ⟨q,hq,rfl⟩ := locus_has_rational p hp x hx
     rw [← cast_snoc v q]
     exact (ih (Fin.snoc v q)).mpr (h q hq)
end OMA.S_mo_106551
namespace OMA.S_mo_106551.MixedTerm
inductive Leaf (n m : ℕ) where
 | loc : Fin n → Leaf n m
 | int : Fin m → Leaf n m
 | power : Fin m → Leaf n m
 | one : Leaf n m
noncomputable def Leaf.val (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) : Leaf n m → ℝ
 | .loc i => v i
 | .int i => z i
 | .power i => (p : ℝ)^z i
 | .one => 1
abbrev Affine (n m : ℕ) := List (ℤ × Leaf n m)
def norm : MixedTerm n m → Affine n m
 | .loc i => [(1,.loc i)]
 | .int i => [(1,.int i)]
 | .power i => [(1,.power i)]
 | .const c => [(c,.one)]
 | .plus a b => norm a ++ norm b
 | .minus a b => norm a ++ (norm b).map (fun ⟨c,l⟩ => (-c,l))
noncomputable def Affine.val (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) (L : Affine n m) : ℝ :=
 (L.map (fun ⟨c,l⟩ => (c:ℝ)*l.val p v z)).sum
lemma Affine.neg_val (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) (L : Affine n m) :
   Affine.val p v z (L.map (fun ⟨c,l⟩ => (-c,l))) = -Affine.val p v z L := by
 induction L with
 | nil => simp [Affine.val]
 | cons a L ih =>
   obtain ⟨c,l⟩ := a
   change ((-c : ℤ) : ℝ) * l.val p v z + Affine.val p v z
         (L.map (fun ⟨d,b⟩ => (-d,b))) =
       -((c:ℝ)*l.val p v z + Affine.val p v z L)
   rw [ih,Int.cast_neg]
   ring
lemma Affine.append_val (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) (A B : Affine n m) :
   Affine.val p v z (A ++ B) = Affine.val p v z A + Affine.val p v z B := by
 simp [Affine.val,List.sum_append]
theorem norm_correct (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) (t : MixedTerm n m) :
   Affine.val p v z (norm t) = t.eval p v z := by
 induction t with
 | loc i => simp [norm,Affine.val,Leaf.val,MixedTerm.eval]
 | int i => simp [norm,Affine.val,Leaf.val,MixedTerm.eval]
 | power i => simp [norm,Affine.val,Leaf.val,MixedTerm.eval]
 | const i => simp [norm,Affine.val,Leaf.val,MixedTerm.eval]
 | plus a b iha ihb => rw [norm, Affine.append_val, iha, ihb, MixedTerm.eval]
 | minus a b iha ihb =>
   rw [norm,Affine.append_val,Affine.neg_val,iha,ihb,MixedTerm.eval,sub_eq_add_neg]
def Leaf.pop : Leaf (n+1) m → Option (Leaf n m)
 | .loc i => Fin.lastCases none (fun j => some (.loc j)) i
 | .int i => some (.int i)
 | .power i => some (.power i)
 | .one => some .one
theorem Leaf.pop_correct (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) (x : ℝ)
   (a : Leaf (n+1) m) :
   a.val p (Fin.snoc v x) z =
     match a.pop with
     | none => x
     | some b => b.val p v z := by
 cases a with
 | loc i => refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Leaf.val,Leaf.pop]
 | int i => rfl
 | power i => rfl
 | one => rfl
def Affine.pop : Affine (n+1) m → ℤ × Affine n m
 | [] => (0,[])
 | (c,a)::L =>
   let (d,R) := Affine.pop L
   match a.pop with
   | none => (c+d,R)
   | some b => (d,(c,b)::R)
theorem Affine.pop_correct (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) (x : ℝ)
   (L : Affine (n+1) m) :
   Affine.val p (Fin.snoc v x) z L =
     ((Affine.pop L).1 : ℝ) * x + Affine.val p v z (Affine.pop L).2 := by
 induction L with
 | nil => simp [Affine.val,Affine.pop]
 | cons a L ih =>
   obtain ⟨c,l⟩ := a
   have hl := Leaf.pop_correct p v z x l
   change (c:ℝ)*l.val p (Fin.snoc v x) z + Affine.val p (Fin.snoc v x) z L =
     ((Affine.pop ((c,l)::L)).1 : ℝ) * x + Affine.val p v z (Affine.pop ((c,l)::L)).2
   rw [ih,hl]
   cases he : l.pop with
   | none =>
     simp only [Affine.pop, he, Int.cast_add]
     ring
   | some b =>
     simp only [Affine.pop, he]
     change (c:ℝ)*b.val p v z + (((Affine.pop L).1 : ℝ)*x + Affine.val p v z (Affine.pop L).2) =
       ((Affine.pop L).1 : ℝ)*x + ((c:ℝ)*b.val p v z + Affine.val p v z (Affine.pop L).2)
     ring
end OMA.S_mo_106551.MixedTerm
namespace OMA.S_mo_106551.MixedTerm
open RadixProjection RadixCuts
open scoped Pointwise
open Set
noncomputable def Affine.center (v : Fin n → ℝ) : Affine n m → ℝ
 | [] => 0
 | (c,.loc i)::L => (c:ℝ)*v i + Affine.center v L
 | (c,.one)::L => (c:ℝ) + Affine.center v L
 | (_,_)::L => Affine.center v L
def Affine.integerVal (z : Fin m → ℤ) : Affine n m → ℤ
 | [] => 0
 | (c,.int i)::L => c*z i + Affine.integerVal z L
 | (_,_)::L => Affine.integerVal z L
def Affine.powers (z : Fin m → ℤ) : Affine n m → List (ℤ × ℤ)
 | [] => []
 | (c,.power i)::L => (c,z i)::Affine.powers z L
 | (_,_)::L => Affine.powers z L
def Affine.coeffs : Affine n m → List ℤ
 | [] => []
 | (c,.power _)::L => c::Affine.coeffs L
 | (_,_)::L => Affine.coeffs L
theorem Affine.coeff_syntax (z : Fin m → ℤ) (L : Affine n m) :
   (L.powers z).map Prod.fst = L.coeffs := by
 induction L with
 | nil => rfl
 | cons a L ih =>
   obtain ⟨c,l⟩ := a
   cases l <;> simp [Affine.powers,Affine.coeffs,ih]
theorem Affine.val_groups (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ) (L : Affine n m) :
   L.val p v z = L.center v + (L.integerVal z : ℝ) + RadixLowering.eval p (L.powers z) := by
 induction L with
 | nil => simp [Affine.val,Affine.powers,Affine.center,Affine.integerVal,RadixLowering.eval]
 | cons a L ih =>
   obtain ⟨c,l⟩ := a
   cases l <;> simp [Affine.val,Affine.powers,Affine.center,Affine.integerVal,Leaf.val,
       RadixLowering.eval] at ih ⊢ <;> rw [ih] <;> ring
theorem Affine.center_in_locus (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos) (L : Affine n m) :
   L.center v ∈ locus p hp.pos := by
 induction L with
 | nil => exact (locus p hp.pos).zero_mem
 | cons a L ih =>
   obtain ⟨c,l⟩ := a
   cases l with
   | loc i =>
     exact (locus p hp.pos).add_mem (by
       simpa only [zsmul_eq_mul] using (locus p hp.pos).zsmul_mem (hv i) c) ih
   | one => exact (locus p hp.pos).add_mem (int_mem p hp.pos c) ih
   | int i => exact ih
   | power i => exact ih
noncomputable def Affine.cutSpec (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos) (d : ℕ) (hd : 0 < d) (L : Affine n m) :
   RadixCuts.Spec p hp :=
 ⟨L.center v, L.center_in_locus p hp v hv, d, hd, L.coeffs⟩
theorem Affine.cutSpec_covers (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos) (d : ℕ) (hd : 0 < d) (L : Affine n m)
   (z : Fin m → ℤ) :
   L.val p v z / (d:ℝ) ∈ (L.cutSpec p hp v hv d hd).set := by
 rw [L.val_groups]
 change (L.center v + (L.integerVal z : ℝ) + RadixLowering.eval p (L.powers z)) / (d:ℝ) ∈
   RadixCuts.threshold (p:ℝ) (L.center v) (d:ℝ) L.coeffs
 rw [← L.coeff_syntax z]
 exact RadixCuts.threshold_covers p (L.center v) (d:ℝ) (L.powers z) (L.integerVal z)
theorem clear_modulus (p : ℕ) (hp : p.Prime) (d M : ℕ) (hd : 0 < d) (x : ℝ) :
   x ∈ mulLocus p hp M ↔ (d:ℝ)*x ∈ mulLocus p hp (d*M) := by
 constructor
 · rintro ⟨y,hy,rfl⟩
   refine ⟨y,hy,?_⟩
   simp [mulHom,Nat.cast_mul,mul_assoc]
 · rintro ⟨y,hy,h⟩
   refine ⟨y,hy,?_⟩
   change (((d*M:ℕ):ℝ)*y) = (d:ℝ)*x at h
   rw [Nat.cast_mul,mul_assoc] at h
   exact (mul_left_cancel₀ (by positivity : (d:ℝ) ≠ 0)) h
end OMA.S_mo_106551.MixedTerm
namespace OMA.S_mo_106551.MixedTerm
open RadixProjection RadixCuts Set
def Affine.boundaryBody (A : Affine (n+1) m) : Affine n m :=
 if 0 < A.pop.1 then A.pop.2.map (fun ⟨c,l⟩ => (-c,l)) else A.pop.2
def Affine.boundaryDenom (A : Affine (n+1) m) : ℕ :=
 A.pop.1.natAbs
lemma Affine.boundaryDenom_pos (A : Affine (n+1) m) (hc : A.pop.1 ≠ 0) :
   0 < A.boundaryDenom :=
 Int.natAbs_pos.mpr hc
noncomputable def Affine.boundarySpec (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos)
   (A : Affine (n+1) m) (hc : A.pop.1 ≠ 0) : RadixCuts.Spec p hp :=
 A.boundaryBody.cutSpec p hp v hv A.boundaryDenom (A.boundaryDenom_pos hc)
lemma Affine.boundary_val (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ)
   (A : Affine (n+1) m) (hc : A.pop.1 ≠ 0) :
   A.boundaryBody.val p v z / (A.boundaryDenom : ℝ) =
     -(A.pop.2.val p v z) / (A.pop.1 : ℝ) := by
 rcases lt_or_gt_of_ne hc with hneg | hpos
 · have hd : (A.boundaryDenom : ℝ) = -(A.pop.1 : ℝ) := by
     unfold Affine.boundaryDenom
     have he := congrArg (fun k : ℤ => (k : ℝ)) (Int.ofNat_natAbs_of_nonpos hneg.le)
     simpa only [Int.cast_natCast, Int.cast_neg] using he
   rw [Affine.boundaryBody, if_neg (not_lt_of_ge hneg.le), hd]
   simp only [div_neg, neg_div]
 · have hd : (A.boundaryDenom : ℝ) = (A.pop.1 : ℝ) := by
     unfold Affine.boundaryDenom
     have he := congrArg (fun k : ℤ => (k : ℝ)) (Int.natAbs_of_nonneg hpos.le)
     simpa only [Int.cast_natCast] using he
   rw [Affine.boundaryBody, if_pos hpos, Affine.neg_val, hd]
theorem Affine.boundary_in_spec (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos) (z : Fin m → ℤ)
   (A : Affine (n+1) m) (hc : A.pop.1 ≠ 0) :
   -(A.pop.2.val p v z) / (A.pop.1 : ℝ) ∈ (A.boundarySpec p hp v hv hc).set := by
 rw [← A.boundary_val p v z hc]
 exact A.boundaryBody.cutSpec_covers p hp v hv A.boundaryDenom (A.boundaryDenom_pos hc) z
private theorem comparisons_three {S : Set ℝ} {x y k : ℝ} {p : ℕ} {hp : p.Prime}
   {M : ℕ} (gap : SameGap p hp M S x y) (hk : k ∈ S) :
   (x < k ↔ y < k) ∧ (x = k ↔ y = k) ∧ (k < x ↔ k < y) := by
 obtain ⟨e, he, hle, hdis, _⟩ := gap
 obtain ⟨hlt, heq⟩ := sameComparison he hle hdis hk
 have hlel : x ≤ k ↔ y ≤ k := by
   simp only [le_iff_lt_or_eq]
   exact or_congr hlt heq
 exact ⟨hlt, heq, by simpa only [not_le] using not_congr hlel⟩
theorem Affine.eqZero_stable (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos) (z : Fin m → ℤ)
   (A : Affine (n+1) m) (S : Set ℝ) (M : ℕ)
   (covered : ∀ hc : A.pop.1 ≠ 0, (A.boundarySpec p hp v hv hc).set ⊆ S)
   {x y : ℝ} (gap : SameGap p hp M S x y) :
   A.val p (Fin.snoc v x) z = 0 ↔ A.val p (Fin.snoc v y) z = 0 := by
 simp only [Affine.pop_correct]
 by_cases hc : A.pop.1 = 0
 · simp [hc]
 have hcr : (A.pop.1 : ℝ) ≠ 0 := by exact_mod_cast hc
 have hcuts := comparisons_three gap (covered hc (A.boundary_in_spec p hp v hv z hc))
 have test (w : ℝ) : (A.pop.1 : ℝ)*w + A.pop.2.val p v z = 0 ↔
     w = -(A.pop.2.val p v z)/(A.pop.1 : ℝ) := by
   rw [eq_div_iff hcr]
   constructor <;> intro h <;> linarith only [h]
 simpa only [test] using hcuts.2.1
theorem Affine.ltZero_stable (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos) (z : Fin m → ℤ)
   (A : Affine (n+1) m) (S : Set ℝ) (M : ℕ)
   (covered : ∀ hc : A.pop.1 ≠ 0, (A.boundarySpec p hp v hv hc).set ⊆ S)
   {x y : ℝ} (gap : SameGap p hp M S x y) :
   A.val p (Fin.snoc v x) z < 0 ↔ A.val p (Fin.snoc v y) z < 0 := by
 simp only [Affine.pop_correct]
 by_cases hc : A.pop.1 = 0
 · simp [hc]
 have hcuts := comparisons_three gap (covered hc (A.boundary_in_spec p hp v hv z hc))
 rcases lt_or_gt_of_ne hc with hneg | hpos
 · have hcr : (A.pop.1 : ℝ) < 0 := by exact_mod_cast hneg
   have test (w : ℝ) : (A.pop.1 : ℝ)*w+A.pop.2.val p v z < 0 ↔
       -(A.pop.2.val p v z)/(A.pop.1 : ℝ) < w := by
     rw [div_lt_iff_of_neg' hcr]
     constructor <;> intro h <;> linarith only [h]
   simpa only [test] using hcuts.2.2
 · have hcr : 0 < (A.pop.1 : ℝ) := by exact_mod_cast hpos
   have test (w : ℝ) : (A.pop.1 : ℝ)*w+A.pop.2.val p v z < 0 ↔
       w < -(A.pop.2.val p v z)/(A.pop.1 : ℝ) := by
     rw [lt_div_iff₀' hcr]
     constructor <;> intro h <;> linarith only [h]
   simpa only [test] using hcuts.1
theorem Affine.divides_stable (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (z : Fin m → ℤ)
   (A : Affine (n+1) m) (S : Set ℝ) (M d : ℕ) (hd : d ∣ M)
   {x y : ℝ} (gap : SameGap p hp M S x y) :
   A.val p (Fin.snoc v x) z ∈ mulLocus p hp d ↔
   A.val p (Fin.snoc v y) z ∈ mulLocus p hp d := by
 simp only [Affine.pop_correct]
 exact (congruence_atom_stable p hp M S d hd A.pop.1
   (fun _ => A.pop.2.val p v z)) x y gap (fun _ => 0)
end OMA.S_mo_106551.MixedTerm
namespace OMA.S_mo_106551.MixedTerm
def Leaf.renameInt (f : Fin m → Fin k) : Leaf n m → Leaf n k
 | .loc i => .loc i
 | .int i => .int (f i)
 | .power i => .power (f i)
 | .one => .one
@[simp] theorem Leaf.val_renameInt (p : ℕ) (v : Fin n → ℝ) (z : Fin k → ℤ)
   (f : Fin m → Fin k) (x : Leaf n m) :
   (x.renameInt f).val p v z = x.val p v (z ∘ f) := by
 cases x <;> rfl
def Affine.renameInt (f : Fin m → Fin k) (A : Affine n m) : Affine n k :=
 A.map (fun ⟨c,x⟩ => (c,x.renameInt f))
@[simp] theorem Affine.val_renameInt (p : ℕ) (v : Fin n → ℝ) (z : Fin k → ℤ)
   (f : Fin m → Fin k) (A : Affine n m) :
   (A.renameInt f).val p v z = A.val p v (z ∘ f) := by
 simp [renameInt,val,List.map_map,Function.comp_def]
def Affine.scale (r : ℤ) (A : Affine n m) : Affine n m :=
 A.map (fun ⟨c,x⟩ => (r*c,x))
@[simp] theorem Affine.val_scale (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ)
   (r : ℤ) (A : Affine n m) :
   Affine.val p v z (Affine.scale r A) = (r : ℝ) * A.val p v z := by
 induction A with
 | nil => simp [scale,val]
 | cons a A ih =>
   rcases a with ⟨q,l⟩
   change ((r*q:ℤ):ℝ) * l.val p v z + Affine.val p v z (Affine.scale r A) =
     (r:ℝ) * ((q:ℝ)*l.val p v z + Affine.val p v z A)
   rw [ih,Int.cast_mul]
   ring
def Affine.centerForm (A : Affine n m) : Affine n k :=
 match A with
 | [] => []
 | (c,.loc i)::T => (c,.loc i)::Affine.centerForm T
 | (c,.one)::T => (c,.one)::Affine.centerForm T
 | (c,.int _)::T => Affine.centerForm T
 | (c,.power _)::T => Affine.centerForm T
@[simp] theorem Affine.val_centerForm (p : ℕ) (v : Fin n → ℝ) (z : Fin k → ℤ)
   (A : Affine n m) :
   (Affine.centerForm (k:=k) A).val p v z = A.center v := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c,l⟩
   cases l <;> simp [centerForm,val,center,Leaf.val] at ih ⊢ <;> rw [ih]
@[simp] theorem Affine.center_centerForm {n m k : ℕ} (v : Fin n → ℝ) (A : Affine n m) :
   (Affine.centerForm (k:=k) A).center v = A.center v := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c,l⟩
   cases l <;> simp [centerForm,center,ih]
end OMA.S_mo_106551.MixedTerm
namespace RadixElim
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixProjection
inductive Ready : ℕ → ℕ → Type where
 | truth : Ready n m
 | falsity : Ready n m
 | eq : Affine n m → Ready n m
 | lt : Affine n m → Ready n m
 | dvd : ℕ+ → Affine n m → Ready n m
 | neg : Ready n m → Ready n m
 | conj : Ready n m → Ready n m → Ready n m
 | disj : Ready n m → Ready n m → Ready n m
 | some : Ready n (m+1) → Ready n m
def Ready.realize (p : ℕ) (hp : p.Prime) : {n m : ℕ} → Ready n m →
   (Fin n → ℝ) → (Fin m → ℤ) → Prop
 | _, _, .truth, _, _ => True
 | _, _, .falsity, _, _ => False
 | _, _, .eq A, v,z => A.val p v z = 0
 | _, _, .lt A, v,z => A.val p v z < 0
 | _, _, .dvd a A, v,z => A.val p v z ∈ mulLocus p hp a
 | _, _, .neg F, v,z => ¬ F.realize p hp v z
 | _, _, .conj F G, v,z => F.realize p hp v z ∧ G.realize p hp v z
 | _, _, .disj F G, v,z => F.realize p hp v z ∨ G.realize p hp v z
 | _, _, .some F, v,z => ∃ a : ℤ, F.realize p hp v (Fin.snoc z a)
def extendInt (f : Fin m → Fin k) : Fin (m+1) → Fin (k+1) :=
 Fin.lastCases (Fin.last k) (fun i => (f i).castSucc)
@[simp] theorem extendInt_last (f : Fin m → Fin k) :
   extendInt f (Fin.last m) = Fin.last k := by simp [extendInt]
@[simp] theorem extendInt_castSucc (f : Fin m → Fin k) (i : Fin m) :
   extendInt f i.castSucc = (f i).castSucc := by simp [extendInt]
@[simp] theorem snoc_comp_extendInt (z : Fin k → ℤ) (f : Fin m → Fin k) (a : ℤ) :
   Fin.snoc z a ∘ extendInt f = Fin.snoc (z ∘ f) a := by
 funext i
 refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
def Ready.renameInt : {n m k : ℕ} → Ready n m → (Fin m → Fin k) → Ready n k
 | _, _, _, .truth, _ => .truth
 | _, _, _, .falsity, _ => .falsity
 | _, _, _, .eq A, f => .eq (A.renameInt f)
 | _, _, _, .lt A, f => .lt (A.renameInt f)
 | _, _, _, .dvd a A, f => .dvd a (A.renameInt f)
 | _, _, _, .neg F, f => .neg (F.renameInt f)
 | _, _, _, .conj F G, f => .conj (F.renameInt f) (G.renameInt f)
 | _, _, _, .disj F G, f => .disj (F.renameInt f) (G.renameInt f)
 | _, _, _, .some F, f => .some (F.renameInt (extendInt f))
@[simp] theorem Ready.realize_renameInt (p : ℕ) (hp : p.Prime) {n m k : ℕ}
   (F : Ready n m) (v : Fin n → ℝ) (z : Fin k → ℤ) (f : Fin m → Fin k) :
   (F.renameInt f).realize p hp v z ↔ F.realize p hp v (z ∘ f) := by
 induction F generalizing k <;> simp [renameInt,realize, *]
def subAtom (d : ℕ+) (A : Affine n m) (B : Affine (n+1) m) : Affine n m :=
 A.scale (Affine.pop B).1 ++ (Affine.pop B).2.scale (d:ℕ)
@[simp] theorem subAtom_val (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ)
   (d : ℕ+) (A : Affine n m) (B : Affine (n+1) m) :
   (subAtom d A B).val p v z =
   ((d:ℕ):ℝ) * B.val p (Fin.snoc v (A.val p v z / ((d:ℕ):ℝ))) z := by
 rw [Affine.pop_correct]
 simp only [subAtom,Affine.append_val,Affine.val_scale,Int.cast_natCast]
 have hd : ((d:ℕ):ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
 field_simp
 <;> ring
def Ready.subLast : {n m : ℕ} → Ready (n+1) m → ℕ+ → Affine n m → Ready n m
 | _, _, .truth, _, _ => .truth
 | _, _, .falsity, _, _ => .falsity
 | _, _, .eq B, d,A => .eq (subAtom d A B)
 | _, _, .lt B, d,A => .lt (subAtom d A B)
 | _, _, .dvd a B, d,A => .dvd (d*a) (subAtom d A B)
 | _, _, .neg F, d,A => .neg (F.subLast d A)
 | _, _, .conj F G, d,A => .conj (F.subLast d A) (G.subLast d A)
 | _, _, .disj F G, d,A => .disj (F.subLast d A) (G.subLast d A)
 | _, _, .some F, d,A => .some (F.subLast d (A.renameInt Fin.castSucc))
private theorem cast_pnat_pos (d : ℕ+) : (0:ℝ) < (d:ℕ) := by
 exact_mod_cast d.pos
theorem Ready.realize_subLast (p : ℕ) (hp : p.Prime) {n m : ℕ}
   (F : Ready (n+1) m) (v : Fin n → ℝ) (z : Fin m → ℤ)
   (d : ℕ+) (A : Affine n m) :
   (F.subLast d A).realize p hp v z ↔
     F.realize p hp (Fin.snoc v (A.val p v z / ((d:ℕ):ℝ))) z := by
 induction F with
 | truth => simp [subLast,realize]
 | falsity => simp [subLast,realize]
 | eq B => simp [subLast,realize,(cast_pnat_pos d).ne']
 | lt B =>
   simp only [subLast,realize,subAtom_val]
   simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (cast_pnat_pos d) :
     ((d:ℕ):ℝ)*_ < ((d:ℕ):ℝ)*0 ↔ _)
 | dvd a B =>
   simp only [subLast,realize,subAtom_val,PNat.mul_coe]
   exact (clear_modulus p hp d a d.pos _).symm
 | neg F ih => simpa only [subLast,realize] using not_congr (ih z A)
 | conj F G ihF ihG => simpa only [subLast,realize] using and_congr (ihF z A) (ihG z A)
 | disj F G ihF ihG => simpa only [subLast,realize] using or_congr (ihF z A) (ihG z A)
 | some F ih =>
   simp only [subLast,realize]
   apply exists_congr
   intro b
   rw [ih,Affine.val_renameInt]
   have he : Fin.snoc z b ∘ Fin.castSucc = z := by
     funext i; simp
   rw [he]
structure Template (n : ℕ) where
 d : ℕ+
 center : Affine n 0
 coeffs : List ℤ
noncomputable def Template.spec (p : ℕ) (hp : p.Prime) {n : ℕ}
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos)
   (C : Template n) : RadixCuts.Spec p hp where
 center := C.center.center v
 center_mem := C.center.center_in_locus p hp v hv
 denominator := C.d
 den_pos := C.d.pos
 coeffs := C.coeffs
def integerCuts : Template n := ⟨1,[],[]⟩
def Ready.modulus : Ready n m → ℕ+
 | .dvd a _ => a
 | .neg F => F.modulus
 | .conj F G => F.modulus * G.modulus
 | .disj F G => F.modulus * G.modulus
 | .some F => F.modulus
 | _ => 1
end RadixElim
namespace RadixElim
open OMA.S_mo_106551.MixedTerm RadixProjection RadixCuts
def cutOf (A : Affine (n+1) m) : Option (Template n) :=
 if h : A.pop.1 = 0 then none else
   some ⟨⟨A.boundaryDenom,A.boundaryDenom_pos h⟩,
     Affine.centerForm A.boundaryBody, A.boundaryBody.coeffs⟩
theorem cutOf_mem (A : Affine (n+1) m) (h : A.pop.1 ≠ 0) :
   ∃ C ∈ (cutOf A).toList, ∀ (p : ℕ) (hp : p.Prime) (v : Fin n→ℝ)
     (hv : ∀ i, v i ∈ locus p hp.pos), (C.spec p hp v hv).set =
       (A.boundarySpec p hp v hv h).set := by
 refine ⟨⟨⟨A.boundaryDenom,A.boundaryDenom_pos h⟩,Affine.centerForm A.boundaryBody,
   A.boundaryBody.coeffs⟩,by simp only [cutOf,dif_neg h,Option.toList_some,List.mem_singleton],?_⟩
 intro p hp v hv
 simp only [Template.spec,Affine.center_centerForm,Affine.boundarySpec,Affine.cutSpec,RadixCuts.Spec.set]
 rfl
def Ready.cuts : Ready (n+1) m → List (Template n)
 | .eq A => (cutOf A).toList
 | .lt A => (cutOf A).toList
 | .neg F => F.cuts
 | .conj F G => F.cuts ++ G.cuts
 | .disj F G => F.cuts ++ G.cuts
 | .some F => F.cuts
 | _ => []
def Ready.templates (F : Ready (n+1) m) : List (Template n) :=
 integerCuts :: F.cuts
def cutUnion (p : ℕ) (hp : p.Prime) (v : Fin n → ℝ)
   (hv : ∀ i, v i ∈ locus p hp.pos) (C : List (Template n)) : Set ℝ :=
 {x | ∃ t ∈ C, x ∈ (t.spec p hp v hv).set}
theorem cutUnion_closed (p : ℕ) (hp : p.Prime) (v : Fin n → ℝ)
   (hv : ∀ i, v i ∈ locus p hp.pos) (C : List (Template n)) :
   IsClosed (cutUnion p hp v hv C) := by
 induction C with
 | nil => simpa [cutUnion] using (isClosed_empty : IsClosed (∅ : Set ℝ))
 | cons A C ih =>
   have hA : IsClosed (A.spec p hp v hv).set := by
     exact threshold_closed _ _ _ (by exact_mod_cast hp.one_lt) (by exact_mod_cast A.d.ne_zero) _
   have hC : cutUnion p hp v hv (A::C) = (A.spec p hp v hv).set ∪ cutUnion p hp v hv C := by
     ext x
     simp only [cutUnion,Set.mem_setOf_eq,List.mem_cons,Set.mem_union]
     constructor
     · rintro ⟨t,(rfl|ht),hx⟩
       · exact Or.inl hx
       · exact Or.inr ⟨t,ht,hx⟩
     · rintro (hx|⟨t,ht,hx⟩)
       · exact ⟨A,Or.inl rfl,hx⟩
       · exact ⟨t,Or.inr ht,hx⟩
   rw [hC]
   exact hA.union ih
theorem cutUnion_below (p : ℕ) (hp : p.Prime) (v : Fin n → ℝ)
   (hv : ∀ i, v i ∈ locus p hp.pos) (C : List (Template n)) :
   ∀ x : ℝ, ∃ e ∈ cutUnion p hp v hv (integerCuts::C), e≤x := by
 intro x
 refine ⟨(⌊x⌋ : ℤ),⟨integerCuts,List.mem_cons_self,?_⟩,Int.floor_le x⟩
 simpa only [Template.spec,RadixCuts.Spec.set,integerCuts,Affine.center,PNat.one_coe,Nat.cast_one,
   RadixLowering.eval,List.map_nil,List.sum_nil,zero_add,add_zero,div_one] using
   threshold_covers p (0:ℝ) (1:ℝ) [] ⌊x⌋
end RadixElim
open Set
open scoped Pointwise
namespace RadixCuts
open RadixProjection
def masks : List ℤ → List (List ℤ)
 | [] => [[]]
 | c :: cs => masks cs ++ (masks cs).map (c :: ·)
noncomputable def active (p : ℝ) : (C : List ℤ) → (Fin C.length → ℕ) → ℝ
 | [], _ => 0
 | c :: cs, k => (c : ℝ) * (p⁻¹)^(k 0) + active p cs (fun i => k i.succ)
noncomputable def activeInt (p : ℝ) : (C : List ℤ) → (Fin C.length → ℤ) → ℝ
 | [], _ => 0
 | c :: cs, k => (c : ℝ) * p^(k 0) + activeInt p cs (fun i => k i.succ)
theorem active_as_int (p : ℝ) (C : List ℤ) (k : Fin C.length → ℕ) :
   active p C k = activeInt p C (fun i => -(k i : ℤ)) := by
 induction C with
 | nil => rfl
 | cons c cs ih =>
   dsimp only [active,activeInt]
   rw [zpow_neg,zpow_natCast,inv_pow,ih]
theorem activeInt_as_nat (p : ℝ) (C : List ℤ) (k : Fin C.length → ℤ)
   (hk : ∀ i, k i ≤ 0) :
   activeInt p C k = active p C (fun i => (-k i).toNat) := by
 rw [active_as_int]
 congr 1
 funext i
 rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hk i)),neg_neg]
theorem offsets_enum (p : ℝ) (C : List ℤ) (x : ℝ) :
   x ∈ offsets p C ↔ ∃ D ∈ masks C, ∃ k : Fin D.length → ℕ, x = active p D k := by
 induction C generalizing x with
 | nil =>
   constructor
   · intro hx
     exact ⟨[], by simp [masks], Fin.elim0, by simpa [offsets,active] using hx⟩
   · rintro ⟨D,hD,k,rfl⟩
     have he : D = [] := by simpa [masks] using hD
     subst D
     simp [active,offsets]
 | cons c cs ih =>
   constructor
   · intro hx
     change x ∈ ((fun u : ℝ => (c:ℝ)*u) '' decay p) + offsets p cs at hx
     obtain ⟨g,hg,f,hf,rfl⟩ := Set.mem_add.mp hx
     obtain ⟨w,hw,rfl⟩ := hg
     obtain ⟨D,hD,k,hf'⟩ := (ih f).mp hf
     rcases Set.mem_insert_iff.mp hw with rfl | hw
     · exact ⟨D, List.mem_append.mpr (Or.inl hD), k, by simpa using hf'⟩
     · obtain ⟨j,hj⟩ := hw
       refine ⟨c::D,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨D,hD,rfl⟩)),
         Fin.cons j k,?_⟩
       rw [←hj,hf']
       simp [active]
   · rintro ⟨D,hD,k,rfl⟩
     change active p D k ∈ ((fun u : ℝ => (c:ℝ)*u) '' decay p) + offsets p cs
     rcases List.mem_append.mp hD with hD | hD
     · have hzero : (0:ℝ) ∈ (fun u : ℝ => (c:ℝ)*u) '' decay p :=
         ⟨0,by simp [decay],by simp⟩
       exact Set.mem_add.mpr ⟨0,hzero,active p D k,(ih _).mpr ⟨D,hD,k,rfl⟩,zero_add _⟩
     · obtain ⟨E,hE,rfl⟩ := List.mem_map.mp hD
       let u := (p⁻¹)^(k 0)
       have hu : u ∈ (decay p) := Or.inr ⟨k 0,rfl⟩
       let r := active p E (fun i => k i.succ)
       refine Set.mem_add.mpr ⟨(c:ℝ)*u,⟨u,hu,rfl⟩,r,(ih r).mpr ?_,rfl⟩
       exact ⟨E,hE,fun i => k i.succ,rfl⟩
theorem offsets_enum_int (p : ℝ) (C : List ℤ) (x : ℝ) :
   x ∈ offsets p C ↔ ∃ D ∈ masks C, ∃ k : Fin D.length → ℤ,
     (∀ i,k i≤0) ∧ x = activeInt p D k := by
 rw [offsets_enum]
 constructor
 · rintro ⟨D,hD,k,rfl⟩
   exact ⟨D,hD,(fun i => -(k i : ℤ)),fun _ => neg_nonpos.mpr (by positivity),
     active_as_int p D k⟩
 · rintro ⟨D,hD,k,hk,rfl⟩
   exact ⟨D,hD,(fun i => (-k i).toNat),activeInt_as_nat p D k hk⟩
theorem threshold_enum (p L a : ℝ) (C : List ℤ) (x : ℝ) :
   x ∈ threshold p L a C ↔ ∃ D ∈ masks C, ∃ k : Fin D.length → ℤ,
     (∀ i,k i≤0) ∧ ∃ m : ℤ, x = (L+(m:ℝ)+activeInt p D k)/a := by
 constructor
 · rintro ⟨v,hv,rfl⟩
   obtain ⟨g,hg,i,hi,rfl⟩ := Set.mem_add.mp hv
   obtain ⟨D,hD,k,hk,rfl⟩ := (offsets_enum_int p C g).mp hg
   obtain ⟨m,rfl⟩ := hi
   refine ⟨D,hD,k,hk,m,?_⟩
   ring
 · rintro ⟨D,hD,k,hk,m,rfl⟩
   refine ⟨activeInt p D k+(m:ℝ), Set.mem_add.mpr ⟨_, ?_, _, ⟨m,rfl⟩, rfl⟩, ?_⟩
   · exact (offsets_enum_int p C _).mpr ⟨D,hD,k,hk,rfl⟩
   · ring
theorem cleared_domain (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : 0<a) (W : ℝ) :
   W/(a:ℝ) ∈ locus p hp.pos ↔ W ∈ mulLocus p hp a := by
 constructor
 · intro h
   exact ⟨W/(a:ℝ),h,by change (a:ℝ)*(W/(a:ℝ))=W; field_simp⟩
 · rintro ⟨y,hy,rfl⟩
   have he : (a:ℝ)*y/(a:ℝ)=y := by field_simp
   change (a:ℝ)*y/(a:ℝ) ∈ locus p hp.pos
   rw [he]
   exact hy
end RadixCuts
namespace RadixElim
open OMA.S_mo_106551.MixedTerm RadixProjection RadixCuts
def Ready.any (L : List α) (mk : α → Ready n m) : Ready n m :=
 L.foldr (fun a F => .disj (mk a) F) .falsity
@[simp] theorem Ready.realize_any (p : ℕ) (hp : p.Prime) (v : Fin n → ℝ) (z : Fin m → ℤ)
   (L : List α) (mk : α → Ready n m) :
   (Ready.any L mk).realize p hp v z ↔ ∃ a ∈ L, (mk a).realize p hp v z := by
 induction L with
 | nil => simp [any,realize]
 | cons a L ih =>
   simp only [any,List.foldr_cons,realize,List.mem_cons]
   change (mk a).realize p hp v z ∨ (Ready.any L mk).realize p hp v z ↔ _
   rw [ih]
   constructor
   · rintro (h | ⟨b,hb,hr⟩)
     · exact ⟨a,Or.inl rfl,h⟩
     · exact ⟨b,Or.inr hb,hr⟩
   · rintro ⟨b,(rfl|hh),hr⟩
     · exact Or.inl hr
     · exact Or.inr ⟨b,hh,hr⟩
def atPoint (p : ℕ) (hp : p.Prime) (F : Ready (n+1) m) (v : Fin n → ℝ)
   (z : Fin m → ℤ) (x : ℝ) : Prop :=
 x ∈ locus p hp.pos ∧ F.realize p hp (Fin.snoc v x) z
def atNum (p : ℕ) (hp : p.Prime) (F : Ready (n+1) m) (v : Fin n → ℝ)
   (z : Fin m → ℤ) (d : ℕ+) (r : ℝ) : Prop :=
 atPoint p hp F v z (r / ((d:ℕ):ℝ))
def guard (F : Ready (n+1) m) (d : ℕ+) (A : Affine n m) : Ready n m :=
 .conj (.dvd d A) (F.subLast d A)
@[simp] theorem guard_realize (p : ℕ) (hp : p.Prime) (F : Ready (n+1) m)
   (v : Fin n → ℝ) (z : Fin m → ℤ) (d : ℕ+) (A : Affine n m) :
   (guard F d A).realize p hp v z ↔ atNum p hp F v z d (A.val p v z) := by
 simp only [guard,Ready.realize,Ready.realize_subLast,atNum,atPoint]
 exact and_congr (cleared_domain p hp d d.pos _).symm Iff.rfl
@[simp] theorem snoc_comp_castSucc_int (z : Fin m → ℤ) (b : ℤ) :
   Fin.snoc z b ∘ Fin.castSucc = z := by
 funext i
 simp
@[simp] theorem atNum_weaken (p : ℕ) (hp : p.Prime) (F : Ready (n+1) m) (v : Fin n→ℝ)
   (z : Fin m → ℤ) (b : ℤ) (d : ℕ+) (r : ℝ) :
   atNum p hp (F.renameInt Fin.castSucc) v (Fin.snoc z b) d r ↔ atNum p hp F v z d r := by
 simp [atNum,atPoint]
private def nonposLast : Ready n (m+1) :=
 .neg (.lt [(-1,.int (Fin.last m))])
@[simp] private theorem nonposLast_correct (p : ℕ) (hp : p.Prime) (v : Fin n → ℝ)
   (z : Fin m → ℤ) (b : ℤ) :
   (nonposLast (m:=m)).realize p hp v (Fin.snoc z b) ↔ b ≤ 0 := by
 simp [nonposLast,Ready.realize,Affine.val,Leaf.val]
private def accPower (c : ℤ) (A : Affine n m) : Affine n (m+1) :=
 (c,.power (Fin.last m)) :: Affine.renameInt Fin.castSucc A
@[simp] private theorem accPower_val (p : ℕ) (v : Fin n → ℝ) (z : Fin m → ℤ)
   (c b : ℤ) (A : Affine n m) :
   (accPower c A).val p v (Fin.snoc z b) =
     (c:ℝ) * (p:ℝ)^b + A.val p v z := by
 change (c:ℝ) * (p:ℝ)^(@Fin.snoc m (fun _ => ℤ) z b (Fin.last m)) +
   Affine.val p v (Fin.snoc z b) (Affine.renameInt Fin.castSucc A) = _
 simp
def powerBranch : (cs : List ℤ) → {n m : ℕ} → Ready (n+1) m →
   ℕ+ → Affine n m → Ready n m
 | [], _, _, F,d,A => guard F d A
 | c::cs, _, _, F,d,A =>
   .some (.conj nonposLast (powerBranch cs (F.renameInt Fin.castSucc) d (accPower c A)))
theorem powerBranch_correct (p : ℕ) (hp : p.Prime) (cs : List ℤ)
   {n m : ℕ} (F : Ready (n+1) m) (v : Fin n → ℝ) (z : Fin m → ℤ)
   (d : ℕ+) (A : Affine n m) :
   (powerBranch cs F d A).realize p hp v z ↔
   ∃ k : Fin cs.length → ℤ, (∀ i, k i ≤ 0) ∧
     atNum p hp F v z d (A.val p v z + activeInt (p:ℝ) cs k) := by
 induction cs generalizing m with
 | nil =>
   constructor
   · intro h
     refine ⟨Fin.elim0,(fun i => i.elim0),?_⟩
     simpa only [activeInt,add_zero] using (guard_realize p hp F v z d A).mp h
   · rintro ⟨k,hk,h⟩
     exact (guard_realize p hp F v z d A).mpr (by simpa only [activeInt,add_zero] using h)
 | cons c cs ih =>
   simp only [powerBranch,Ready.realize,nonposLast_correct,ih,accPower_val,atNum_weaken]
   constructor
   · rintro ⟨b,hb,k,hk,h⟩
     refine ⟨Fin.cons b k,?_,?_⟩
     · intro i
       refine Fin.cases ?_ (fun j => ?_) i
       · simpa using hb
       · simpa using hk j
     · rw [activeInt]
       simp only [Fin.cons_zero,Fin.cons_succ]
       rwa [←add_assoc,add_comm (Affine.val p v z A)]
   · rintro ⟨k,hk,h⟩
     refine ⟨k 0,hk 0,(fun i => k i.succ),(fun i => hk i.succ),?_⟩
     rw [activeInt] at h
     rwa [add_comm ((c:ℝ)* (p:ℝ)^(k 0)) (Affine.val p v z A),add_assoc]
private def firstNum (C : Template n) : Affine n (m+1) :=
 Affine.centerForm C.center ++ [(1,.int (Fin.last m))]
@[simp] private theorem firstNum_val (p : ℕ) (C : Template n) (v : Fin n→ℝ)
   (z : Fin m → ℤ) (w : ℤ) :
   (firstNum C).val p v (Fin.snoc z w) = C.center.center v + (w:ℝ) := by
 rw [firstNum,Affine.append_val,Affine.val_centerForm]
 simp [Affine.val,Leaf.val]
def candidate (F : Ready (n+1) m) (M : ℕ+) (C : Template n) : Ready n m :=
 Ready.any (masks C.coeffs) (fun cs =>
   Ready.any (List.range ((C.d:ℕ)*(M:ℕ)+1)) (fun j =>
     .some (powerBranch ((j:ℤ)::cs) (F.renameInt Fin.castSucc) C.d (firstNum C))))
private theorem exp_neg_toNat (b : ℤ) (hb : b≤0) : b = -(((-b).toNat : ℕ):ℤ) := by
 omega
theorem candidate_correct (p : ℕ) (hp : p.Prime) (F : Ready (n+1) m)
   (v : Fin n→ℝ) (hv : ∀ i, v i ∈ locus p hp.pos) (z : Fin m→ℤ)
   (M : ℕ+) (C : Template n) :
   (candidate F M C).realize p hp v z ↔
     ∃ e ∈ (C.spec p hp v hv).set, ∃ h j : ℕ, j≤(C.d:ℕ)*(M:ℕ) ∧
       atPoint p hp F v z (e+(j:ℝ)/(((C.d:ℕ):ℝ)*(p:ℝ)^h)) := by
 simp only [candidate,Ready.realize_any, List.mem_range,Ready.realize,
   powerBranch_correct,firstNum_val,atNum_weaken]
 change (∃ cs ∈ masks C.coeffs, ∃ j : ℕ, j < (C.d:ℕ)*(M:ℕ)+1 ∧
     ∃ w : ℤ, ∃ k : Fin (((j:ℤ)::cs).length)→ℤ, (∀ i, k i≤0) ∧
       atNum p hp F v z C.d (C.center.center v + (w:ℝ) + activeInt (p:ℝ) ((j:ℤ)::cs) k)) ↔ _
 let Cval := C.center.center v
 have equ (cs : List ℤ) (ks : Fin cs.length → ℤ) (w : ℤ) (j h : ℕ) :
     (Cval + (w:ℝ) + activeInt (p:ℝ) cs ks) / ((C.d:ℕ):ℝ) +
       (j:ℝ)/(((C.d:ℕ):ℝ)*(p:ℝ)^h) =
     (Cval + (w:ℝ) + (j:ℝ)*(p:ℝ)^(-(h:ℤ)) + activeInt (p:ℝ) cs ks) / ((C.d:ℕ):ℝ) := by
   have hfrac : (j:ℝ)/(((C.d:ℕ):ℝ)*(p:ℝ)^h) =
       ((j:ℝ)*(p:ℝ)^(-(h:ℤ))) / ((C.d:ℕ):ℝ) := by
     rw [zpow_neg,zpow_natCast,←div_eq_mul_inv,div_div,mul_comm ((p:ℝ)^h)]
   rw [hfrac,←add_div]
   congr 1
   ring
 constructor
 · rintro ⟨cs,hcs,j,hj,w,k,hk,H⟩
   let ks : Fin cs.length → ℤ := fun i => k i.succ
   let h := (-k 0).toNat
   let e := (Cval+(w:ℝ)+activeInt (p:ℝ) cs ks)/((C.d:ℕ):ℝ)
   refine ⟨e, ?_,h,j,by omega,?_⟩
   · exact (threshold_enum (p:ℝ) Cval ((C.d:ℕ):ℝ) C.coeffs e).mpr
       ⟨cs,hcs,ks,fun i => hk i.succ,w,rfl⟩
   · dsimp only [e]
     rw [equ]
     dsimp only [atNum,activeInt] at H
     have hk0 : k 0 = -(h:ℤ) := exp_neg_toNat _ (hk 0)
     convert H using 2
     rw [←hk0,Int.cast_natCast]
     ring
 · rintro ⟨e,he,h,j,hj,H⟩
   obtain ⟨cs,hcs,ks,hks,w,rfl⟩ :=
     (threshold_enum (p:ℝ) Cval ((C.d:ℕ):ℝ) C.coeffs e).mp he
   refine ⟨cs,hcs,j,by omega,w,Fin.cons (-(h:ℤ)) ks,?_,?_⟩
   · intro i
     refine Fin.cases ?_ (fun k => ?_) i
     · simp
     · simpa using hks k
   · change atPoint p hp F v z _ at H
     rw [equ] at H
     unfold atNum
     simp only [activeInt,Fin.cons_zero,Fin.cons_succ, Int.cast_natCast]
     convert H using 2 <;> ring
end RadixElim
namespace RadixElim
open OMA.S_mo_106551.MixedTerm RadixProjection RadixCuts Set
private theorem boundarySpec_subset_of_cutUnion (p : ℕ) (hp : p.Prime)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos)
   (A : Affine (n+1) m) {S : Set ℝ}
   (hcuts : cutUnion p hp v hv (cutOf A).toList ⊆ S) (hc : A.pop.1 ≠ 0) :
   (A.boundarySpec p hp v hv hc).set ⊆ S := by
 intro k hk
 obtain ⟨C,hC,hEq⟩ := cutOf_mem A hc
 apply hcuts
 refine ⟨C, hC, ?_⟩
 rwa [hEq p hp v hv]
theorem cutUnion_append_left (p : ℕ) (hp : p.Prime) (v : Fin n → ℝ)
   (hv : ∀ i, v i ∈ locus p hp.pos) (T U : List (Template n)) :
   cutUnion p hp v hv T ⊆ cutUnion p hp v hv (T ++ U) := by
 rintro k ⟨C,hC,hk⟩
 exact ⟨C,List.mem_append_left U hC,hk⟩
theorem cutUnion_append_right (p : ℕ) (hp : p.Prime) (v : Fin n → ℝ)
   (hv : ∀ i, v i ∈ locus p hp.pos) (T U : List (Template n)) :
   cutUnion p hp v hv U ⊆ cutUnion p hp v hv (T ++ U) := by
 rintro k ⟨C,hC,hk⟩
 exact ⟨C,List.mem_append_right T hC,hk⟩
theorem Ready.stable (p : ℕ) (hp : p.Prime) {n m : ℕ} (F : Ready (n+1) m)
   (v : Fin n → ℝ) (hv : ∀ i, v i ∈ locus p hp.pos)
   (S : Set ℝ) (M : ℕ)
   (hcuts : cutUnion p hp v hv F.cuts ⊆ S) (hmod : (F.modulus : ℕ) ∣ M)
   {x y : ℝ} (gap : SameGap p hp M S x y) (z : Fin m → ℤ) :
   F.realize p hp (Fin.snoc v x) z ↔ F.realize p hp (Fin.snoc v y) z := by
 induction F with
 | truth => simp [Ready.realize]
 | falsity => simp [Ready.realize]
 | eq A =>
   simp only [Ready.realize]
   exact A.eqZero_stable p hp v hv z S M
     (boundarySpec_subset_of_cutUnion p hp v hv A hcuts) gap
 | lt A =>
   simp only [Ready.realize]
   exact A.ltZero_stable p hp v hv z S M
     (boundarySpec_subset_of_cutUnion p hp v hv A hcuts) gap
 | dvd d A =>
   simp only [Ready.realize]
   exact A.divides_stable p hp v z S M d hmod gap
 | neg F ih =>
   simp only [Ready.realize]
   exact not_congr (ih hcuts hmod z)
 | conj F G ihF ihG =>
   simp only [Ready.realize]
   have hm : (F.modulus : ℕ) * (G.modulus : ℕ) ∣ M := by
     simpa only [Ready.modulus, PNat.mul_coe] using hmod
   have hf : cutUnion p hp v hv F.cuts ⊆ S :=
     (cutUnion_append_left p hp v hv F.cuts G.cuts).trans hcuts
   have hg : cutUnion p hp v hv G.cuts ⊆ S :=
     (cutUnion_append_right p hp v hv F.cuts G.cuts).trans hcuts
   exact and_congr (ihF hf ((dvd_mul_right _ _).trans hm) z)
     (ihG hg ((dvd_mul_left _ _).trans hm) z)
 | disj F G ihF ihG =>
   simp only [Ready.realize]
   have hm : (F.modulus : ℕ) * (G.modulus : ℕ) ∣ M := by
     simpa only [Ready.modulus, PNat.mul_coe] using hmod
   have hf : cutUnion p hp v hv F.cuts ⊆ S :=
     (cutUnion_append_left p hp v hv F.cuts G.cuts).trans hcuts
   have hg : cutUnion p hp v hv G.cuts ⊆ S :=
     (cutUnion_append_right p hp v hv F.cuts G.cuts).trans hcuts
   exact or_congr (ihF hf ((dvd_mul_right _ _).trans hm) z)
     (ihG hg ((dvd_mul_left _ _).trans hm) z)
 | some F ih =>
   simp only [Ready.realize]
   exact exists_congr fun b => ih hcuts hmod (Fin.snoc z b)
end RadixElim
open Set Filter
open scoped Topology
namespace RadixElim
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixProjection RadixCuts
def Ready.project (F : Ready (n+1) m) : Ready n m :=
 Ready.any F.templates (candidate F F.modulus)
theorem Ready.project_correct (p : ℕ) (hp : p.Prime) (F : Ready (n+1) m)
   (v : Fin n→ℝ) (hv : ∀ i, v i ∈ locus p hp.pos) (z : Fin m→ℤ) :
   F.project.realize p hp v z ↔ ∃ x : ℝ, atPoint p hp F v z x := by
 classical
 simp only [Ready.project,Ready.realize_any,candidate_correct p hp F v hv z]
 constructor
 · rintro ⟨C,hC,e,he,h,j,hj,H⟩
   exact ⟨_,H⟩
 · rintro ⟨x,hxD,hxF⟩
   let S := cutUnion p hp v hv F.templates
   by_cases hx : x ∈ S
   · obtain ⟨C,hC,hx⟩ := hx
     exact ⟨C,hC,x,hx,0,0,by omega,by simpa [atPoint] using And.intro hxD hxF⟩
   · obtain ⟨e,he,hex,dis⟩ := leftCut S (cutUnion_closed p hp v hv F.templates)
       (cutUnion_below p hp v hv F.cuts) hx
     obtain ⟨C,hC,hce⟩ := he
     let a := C.d
     let M := F.modulus
     let d := (a:ℕ)*(M:ℕ)
     have hpc : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
     have hq : |(p:ℝ)⁻¹| < 1 := by
       rw [abs_of_pos (inv_pos.mpr (by linarith))]
       exact (inv_lt_one₀ (by linarith)).2 hpc
     have tw : Tendsto (fun h : ℕ => (d:ℝ)/((a:ℕ):ℝ) * ((p:ℝ)⁻¹)^h) atTop (𝓝 0) := by
       simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).const_mul
         ((d:ℝ)/((a:ℕ):ℝ))
     have ev : ∀ᶠ h : ℕ in atTop, (d:ℝ)/((a:ℕ):ℝ)*((p:ℝ)⁻¹)^h < x-e :=
       tw.eventually (gt_mem_nhds (sub_pos.mpr hex))
     obtain ⟨h,hsmall⟩ := ev.exists
     have hED : ((a:ℕ):ℝ)*e ∈ locus p hp.pos :=
       threshold_denom p hp (C.center.center_in_locus p hp v hv) a a.pos C.coeffs e hce
     obtain ⟨j,hj,hjd,hres⟩ :=
       localization_congruence p hp a M a.pos M.pos hED hxD h
     let y := e+(j:ℝ)/(((a:ℕ):ℝ)*(p:ℝ)^h)
     have ey : e < y := lt_add_of_pos_right _ (by positivity)
     have jd : (j:ℝ) ≤ d := by exact_mod_cast hjd
     have hs : (j:ℝ)/(((a:ℕ):ℝ)*(p:ℝ)^h) < x-e := by
       calc
         _ ≤ (d:ℝ)/(((a:ℕ):ℝ)*(p:ℝ)^h) := div_le_div_of_nonneg_right jd (by positivity)
         _ = (d:ℝ)/((a:ℕ):ℝ)*((p:ℝ)⁻¹)^h := by
           rw [inv_pow,div_mul_eq_div_div,div_eq_mul_inv]
         _ < _ := hsmall
     have yx : y ≤ x := by dsimp [y];linarith
     have yD : y ∈ locus p hp.pos := by
       have hdif : y-x ∈ locus p hp.pos := mulLocus_le p hp M hres
       simpa using (locus p hp.pos).add_mem hdif hxD
     have hS : cutUnion p hp v hv F.cuts ⊆ S := by
       rintro t ⟨T,hT,ht⟩
       exact ⟨T,List.mem_cons_of_mem _ hT,ht⟩
     have gap : SameGap p hp M S x y := ⟨e,ey,yx,dis,hres⟩
     have yF := (F.stable p hp v hv S M hS dvd_rfl gap z).mp hxF
     exact ⟨C,hC,e,hce,h,j,hjd,yD,yF⟩
def convert : {n m : ℕ} → Mixed n m → Ready n m
 | _, _, .eqZero A => .eq (norm A)
 | _, _, .ltZero A => .lt (norm A)
 | _, _, .not F => .neg (convert F)
 | _, _, .and F G => .conj (convert F) (convert G)
 | _, _, .allLoc F => .neg (Ready.project (.neg (convert F)))
 | _, _, .someInt F => .some (convert F)
theorem convert_correct (p : ℕ) (hp : p.Prime) {n m : ℕ} (F : Mixed n m)
   (v : Fin n→ℝ) (hv : ∀ i, v i∈locus p hp.pos) (z : Fin m→ℤ) :
   (convert F).realize p hp v z ↔ F.realize p hp.pos v z := by
 classical
 induction F with
 | eqZero A => simp [convert,Ready.realize,Mixed.realize,norm_correct]
 | ltZero A => simp [convert,Ready.realize,Mixed.realize,norm_correct]
 | not F ih => simpa only [convert,Ready.realize,Mixed.realize] using not_congr (ih v hv z)
 | and F G ihF ihG =>
   simpa only [convert,Ready.realize,Mixed.realize] using and_congr (ihF v hv z) (ihG v hv z)
 | someInt F ih =>
   simp only [convert,Ready.realize,Mixed.realize]
   exact exists_congr fun b => ih v hv (Fin.snoc z b)
 | allLoc F ih =>
   simp only [convert,Ready.realize,Ready.project_correct p hp _ v hv z, atPoint,
     not_exists,not_and,not_not,Mixed.realize]
   apply forall_congr'
   intro x
   apply imp_congr_right
   intro hx
   have hxv : ∀ i, (@Fin.snoc _ (fun _ => ℝ) v x) i ∈ locus p hp.pos := by
     intro i
     refine Fin.lastCases ?_ (fun j=>?_) i
     · simpa using hx
     · simpa using hv j
   exact ih (Fin.snoc v x) hxv z
theorem source_correct (p : ℕ) (hp : p.Prime) (F : Formula 0) :
   (convert (F.prepare 0)).realize p hp Fin.elim0 Fin.elim0 ↔
     F.realize p Fin.elim0 := by
 have h := convert_correct p hp (F.prepare 0) Fin.elim0 (fun i => i.elim0) Fin.elim0
 have hv : (fun i : Fin 0 => ((Fin.elim0 i : ℚ):ℝ)) = Fin.elim0 := by
   funext i; exact i.elim0
 have he := F.prepare_realize p hp.pos Fin.elim0 (m:=0) Fin.elim0
 rw [hv] at he
 exact h.trans he
end RadixElim
namespace RadixElim
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixProjection
abbrev ITerm := RadixCompiler.Term
abbrev ITest := RadixCompiler.Test
def intEnv (z : Fin m → ℤ) (i : ℕ) : ℤ :=
 if h : i < m then z ⟨i,h⟩ else 0
@[simp] theorem intEnv_at (z : Fin m → ℤ) (i : Fin m) : intEnv z i = z i := by
 simp [intEnv,i.isLt]
def intPart : Affine 0 m → ITerm
 | [] => .literal 0
 | (c,.int i)::L => .add (.scale c (.var i.val)) (intPart L)
 | (c,.one)::L => .add (.literal c) (intPart L)
 | (_,.power _)::L => intPart L
 | (_,.loc i)::_ => i.elim0
def powPart : Affine 0 m → List (ℤ × ITerm)
 | [] => []
 | (c,.power i)::L => (c,.var i.val) :: powPart L
 | _::L => powPart L
theorem powPart_model (A : Affine 0 m) (p : ℕ) (z : Fin m → ℤ) :
   RadixCompiler.model (intEnv z) p (powPart A) = A.powers z := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c,a⟩
   cases a <;> simp [powPart,Affine.powers,RadixCompiler.model,RadixCompiler.Term.val] at ih ⊢ <;> exact ih
theorem intPart_decompose (A : Affine 0 m) (p : ℕ) (z : Fin m → ℤ) :
   (((intPart A).val p (intEnv z) : ℤ):ℝ) =
     A.center Fin.elim0+(A.integerVal z:ℝ) := by
 induction A with
 | nil => simp [intPart,RadixCompiler.Term.val,Affine.center,Affine.integerVal]
 | cons a A ih =>
   rcases a with ⟨c,a⟩
   cases a with
   | loc i => exact i.elim0
   | int i =>
     simp only [intPart,RadixCompiler.Term.val,intEnv_at,Int.cast_add,Int.cast_mul,
       Affine.center,Affine.integerVal]
     rw [ih]
     ring
   | power i => exact ih
   | one =>
     simp only [intPart,RadixCompiler.Term.val,Int.cast_add,Affine.center,Affine.integerVal]
     rw [ih]
     ring
theorem affine_lower_val (A : Affine 0 m) (p : ℕ) (z : Fin m → ℤ) :
   ((intPart A).val p (intEnv z) : ℝ) +
     RadixLowering.eval p (RadixCompiler.model (intEnv z) p (powPart A)) =
     A.val p Fin.elim0 z := by
 rw [intPart_decompose,powPart_model,Affine.val_groups]
inductive IntFormula : ℕ → Type where
 | atom : ITest → IntFormula m
 | neg : IntFormula m → IntFormula m
 | conj : IntFormula m → IntFormula m → IntFormula m
 | disj : IntFormula m → IntFormula m → IntFormula m
 | some : IntFormula (m+1) → IntFormula m
def IntFormula.realize (p : ℕ) : {m : ℕ} → IntFormula m → (Fin m → ℤ) → Prop
 | _, .atom A,z => A.holds p (intEnv z)
 | _, .neg F,z => ¬ F.realize p z
 | _, .conj F G,z => F.realize p z ∧ G.realize p z
 | _, .disj F G,z => F.realize p z ∨ G.realize p z
 | _, .some F,z => ∃ a : ℤ, F.realize p (Fin.snoc z a)
def lower (p : ℕ) : {m : ℕ} → Ready 0 m → IntFormula m
 | _, .truth => .neg (.atom .never)
 | _, .falsity => .atom .never
 | _, .eq A => .atom (RadixCompiler.lowerEq (intPart A) (powPart A))
 | _, .lt A => .atom (RadixCompiler.lowerLt (intPart A) (powPart A))
 | _, .dvd d A => .atom (RadixCompiler.lowerDvd p d (intPart A) (powPart A))
 | _, .neg F => .neg (lower p F)
 | _, .conj F G => .conj (lower p F) (lower p G)
 | _, .disj F G => .disj (lower p F) (lower p G)
 | _, .some F => .some (lower p F)
theorem lower_correct (p : ℕ) (hp : p.Prime) (F : Ready 0 m) (z : Fin m→ℤ) :
   (lower p F).realize p z ↔ F.realize p hp Fin.elim0 z := by
 induction F with
 | truth => simp [lower,IntFormula.realize,Ready.realize,RadixCompiler.Test.holds]
 | falsity => simp [lower,IntFormula.realize,Ready.realize,RadixCompiler.Test.holds]
 | eq A =>
   simpa only [lower,IntFormula.realize,Ready.realize,affine_lower_val] using
     (RadixCompiler.lower_order_correct p hp.pos (intEnv z) (intPart A) (powPart A)).2
 | lt A =>
   simpa only [lower,IntFormula.realize,Ready.realize,affine_lower_val] using
     (RadixCompiler.lower_order_correct p hp.pos (intEnv z) (intPart A) (powPart A)).1
 | dvd d A =>
   simpa only [lower,IntFormula.realize,Ready.realize,affine_lower_val] using
     RadixCompiler.lower_congruence_correct p hp d d.ne_zero (intEnv z) (intPart A) (powPart A)
 | neg F ih => simpa only [lower,IntFormula.realize,Ready.realize] using not_congr (ih z)
 | conj F G ihF ihG =>
   simpa only [lower,IntFormula.realize,Ready.realize] using and_congr (ihF z) (ihG z)
 | disj F G ihF ihG =>
   simpa only [lower,IntFormula.realize,Ready.realize] using or_congr (ihF z) (ihG z)
 | some F ih =>
   simp only [lower,IntFormula.realize,Ready.realize]
   exact exists_congr fun b => ih (Fin.snoc z b)
def compile (p : ℕ) (F : Formula 0) : IntFormula 0 :=
 lower p (convert (F.prepare 0))
theorem compile_correct (p : ℕ) (hp : p.Prime) (F : Formula 0) :
   (compile p F).realize p Fin.elim0 ↔ F.realize p Fin.elim0 :=
 (lower_correct p hp _ Fin.elim0).trans (source_correct p hp F)
end RadixElim
namespace RadixCompiler
def Term.code : Term → ℕ
 | .literal c => Nat.pair 1 (Encodable.encode c)
 | .var i => Nat.pair 2 i
 | .add a b => Nat.pair 3 (Nat.pair a.code b.code)
 | .scale c a => Nat.pair 4 (Nat.pair (Encodable.encode c) a.code)
 | .power a => Nat.pair 5 a.code
 | .ifNonnegative a b c => Nat.pair 6 (Nat.pair a.code (Nat.pair b.code c.code))
def Test.code : Test → ℕ
 | .never => Nat.pair 1 0
 | .eq a b => Nat.pair 2 (Nat.pair a.code b.code)
 | .lt a b => Nat.pair 3 (Nat.pair a.code b.code)
 | .dvd c a => Nat.pair 4 (Nat.pair c a.code)
 | .and F G => Nat.pair 5 (Nat.pair F.code G.code)
 | .or F G => Nat.pair 6 (Nat.pair F.code G.code)
end RadixCompiler
namespace RadixElim
open OMA.S_mo_106551
def IntFormula.code : {m : ℕ} → IntFormula m → ℕ
 | _, .atom A => Nat.pair 1 A.code
 | _, .neg F => Nat.pair 2 F.code
 | _, .conj F G => Nat.pair 3 (Nat.pair F.code G.code)
 | _, .disj F G => Nat.pair 4 (Nat.pair F.code G.code)
 | _, .some F => Nat.pair 5 F.code
def compileCode (p c : ℕ) : ℕ :=
 match Formula.decode 0 c with
 | none => (.atom .never : IntFormula 0).code
 | some F => (compile p F).code
@[simp] theorem compileCode_correct (p : ℕ) (F : Formula 0) :
   compileCode p F.code = (compile p F).code := by
 rw [compileCode,Formula.decode_code]
end RadixElim
namespace RadixElim.Flat
inductive Symbol (m : ℕ) where
 | v : Fin m → Symbol m
 | powAbs : Fin m → Symbol m
 | one : Symbol m
def Symbol.val (p : ℕ) (z : Fin m→ℤ) : Symbol m → ℤ
 | .v i => z i
 | .powAbs i => (p:ℤ)^(z i).natAbs
 | .one => 1
abbrev LTerm (m : ℕ) := List (ℤ × Symbol m)
def eval (p : ℕ) (z : Fin m→ℤ) (A : LTerm m) : ℤ :=
 (A.map (fun ⟨c,a⟩ => c*a.val p z)).sum
inductive Form : ℕ → Type where
 | eq : LTerm m → LTerm m → Form m
 | lt : LTerm m → LTerm m → Form m
 | dvd : ℕ → LTerm m → Form m
 | falsity : Form m
 | neg : Form m → Form m
 | conj : Form m → Form m → Form m
 | disj : Form m → Form m → Form m
 | some : Form (m+1) → Form m
def Form.realize (p : ℕ) : {m : ℕ} → Form m → (Fin m → ℤ) → Prop
 | _, .eq A B,z => eval p z A = eval p z B
 | _, .lt A B,z => eval p z A < eval p z B
 | _, .dvd d A,z => (d:ℤ) ∣ eval p z A
 | _, .falsity,_ => False
 | _, .neg F,z => ¬F.realize p z
 | _, .conj F G,z => F.realize p z ∧ G.realize p z
 | _, .disj F G,z => F.realize p z ∨ G.realize p z
 | _, .some F,z => ∃ x : ℤ, F.realize p (Fin.snoc z x)
def assigned (σ : ℕ→Option (Fin m)) (z : Fin m→ℤ) (i : ℕ) : ℤ :=
 (σ i).elim 0 z
def weak (σ : ℕ→Option (Fin m)) (i : ℕ) : Option (Fin (m+1)) :=
 (σ i).map Fin.castSucc
@[simp] theorem assigned_weak (σ : ℕ→Option (Fin m)) (z : Fin m→ℤ) (x : ℤ) :
   assigned (weak σ) (Fin.snoc z x)=assigned σ z := by
 funext i
 rcases h : σ i with -|k <;> simp [assigned,weak,h]
def var (i : Fin m) : LTerm m := [(1,.v i)]
def scaled (c : ℤ) (i : Fin m) : LTerm m := [(c,.v i)]
def cnst (c : ℤ) : LTerm m := [(c,.one)]
def absPow (i : Fin m) : LTerm m := [(1,.powAbs i)]
@[simp] theorem eval_var (p : ℕ) (z : Fin m→ℤ) (i : Fin m) : eval p z (var i) = z i := by
 simp [var,eval,Symbol.val]
@[simp] theorem eval_scaled (p : ℕ) (z : Fin m→ℤ) (c : ℤ) (i : Fin m) :
   eval p z (scaled c i) = c*z i := by
 simp [scaled,eval,Symbol.val]
@[simp] theorem eval_cnst (p : ℕ) (z : Fin m→ℤ) (c : ℤ) : eval p z (cnst c) = c := by
 simp [cnst,eval,Symbol.val]
@[simp] theorem eval_pow (p : ℕ) (z : Fin m→ℤ) (i : Fin m) :
   eval p z (absPow i) = (p:ℤ)^(z i).natAbs := by
 simp [absPow,eval,Symbol.val]
@[simp] theorem eval_append (p : ℕ) (z : Fin m→ℤ) (A B : LTerm m) :
   eval p z (A++B) = eval p z A+eval p z B := by
 simp [eval,List.sum_append]
def nonnegative (i : Fin m) : Form m := .neg (.lt (var i) (cnst 0))
def graph : ITerm → {m : ℕ} → (ℕ→Option (Fin m)) → Fin m → Form m
 | .literal c,_,_,r => .eq (var r) (cnst c)
 | .var i,_,σ,r => .eq (var r) ((σ i).elim (cnst 0) var)
 | .add a b,m,σ,r =>
     .some (.some (.conj (graph a (weak (weak σ)) (Fin.last m).castSucc)
       (.conj (graph b (weak (weak σ)) (Fin.last (m+1)))
         (.eq (var r.castSucc.castSucc) (var (Fin.last m).castSucc ++ var (Fin.last (m+1)))))))
 | .scale c a,m,σ,r =>
     .some (.conj (graph a (weak σ) (Fin.last m))
       (.eq (var r.castSucc) (scaled c (Fin.last m))))
 | .power a,m,σ,r =>
     .some (.conj (graph a (weak σ) (Fin.last m))
       (.disj (.conj (nonnegative (Fin.last m)) (.eq (var r.castSucc) (absPow (Fin.last m))))
         (.conj (.lt (var (Fin.last m)) (cnst 0)) (.eq (var r.castSucc) (cnst 1)))))
 | .ifNonnegative a b c,m,σ,r =>
     .some (.conj (graph a (weak σ) (Fin.last m))
       (.disj (.conj (nonnegative (Fin.last m)) (graph b (weak σ) r.castSucc))
         (.conj (.lt (var (Fin.last m)) (cnst 0)) (graph c (weak σ) r.castSucc))))
private theorem nonnegative_correct (p : ℕ) (z : Fin m→ℤ) (i : Fin m) :
   (nonnegative i).realize p z ↔ 0 ≤ z i := by
 simp [nonnegative,Form.realize]
theorem graph_correct (p : ℕ) (t : ITerm) {m : ℕ} (σ : ℕ→Option (Fin m))
   (z : Fin m→ℤ) (r : Fin m) :
   (graph t σ r).realize p z ↔ z r = t.val p (assigned σ z) := by
 induction t generalizing m with
 | literal c => simp [graph,Form.realize,RadixCompiler.Term.val]
 | var i => cases h : σ i <;> simp [graph,h,Form.realize,RadixCompiler.Term.val,assigned]
 | add a b iha ihb =>
   simp only [graph,Form.realize,iha,ihb,assigned_weak,eval_var,eval_append,Fin.snoc_last,
     Fin.snoc_castSucc,RadixCompiler.Term.val]
   constructor
   · rintro ⟨x,y,rfl,rfl,h⟩
     exact h
   · intro h
     exact ⟨_,_,rfl,rfl,h⟩
 | scale c a ih =>
   simp only [graph,Form.realize,ih,assigned_weak,eval_var,eval_scaled,Fin.snoc_last,
     Fin.snoc_castSucc,RadixCompiler.Term.val]
   constructor
   · rintro ⟨x,rfl,h⟩
     exact h
   · intro h
     exact ⟨_,rfl,h⟩
 | power a ih =>
   simp only [graph,Form.realize,ih,assigned_weak,nonnegative_correct,eval_var,eval_cnst,eval_pow,
     Fin.snoc_last,Fin.snoc_castSucc,RadixCompiler.Term.val]
   let u := a.val p (assigned σ z)
   change (∃ x : ℤ, x=u ∧ ((0≤x ∧ z r=(p:ℤ)^x.natAbs) ∨ (x<0 ∧ z r=1))) ↔
     z r=(p:ℤ)^u.toNat
   rw [exists_eq_left]
   by_cases h : 0≤u
   · have h' : u.natAbs=u.toNat := by omega
     simp [h,h',not_lt_of_ge h]
   · have h' : u.toNat=0 := by omega
     simp [h,h',lt_of_not_ge h]
 | ifNonnegative a b c iha ihb ihc =>
   simp only [graph,Form.realize,iha,ihb,ihc,assigned_weak,nonnegative_correct,eval_var,eval_cnst,
     Fin.snoc_last,Fin.snoc_castSucc,RadixCompiler.Term.val,exists_eq_left]
   split_ifs with h <;> simp [h,not_lt_of_ge,lt_of_not_ge]
private def relTwo (a b : ITerm) {m : ℕ} (σ : ℕ→Option (Fin m))
   (ft : LTerm (m+2) → LTerm (m+2) → Form (m+2)) : Form m :=
 .some (.some (.conj (graph a (weak (weak σ)) (Fin.last m).castSucc)
   (.conj (graph b (weak (weak σ)) (Fin.last (m+1)))
     (ft (var (Fin.last m).castSucc) (var (Fin.last (m+1)))))))
def test : ITest → {m : ℕ} → (ℕ→Option (Fin m)) → Form m
 | .never,_,_ => .falsity
 | .eq a b,_,σ => relTwo a b σ .eq
 | .lt a b,_,σ => relTwo a b σ .lt
 | .dvd d a,m,σ =>
     .some (.conj (graph a (weak σ) (Fin.last m)) (.dvd d (var (Fin.last m))))
 | .and A B,_,σ => .conj (test A σ) (test B σ)
 | .or A B,_,σ => .disj (test A σ) (test B σ)
theorem test_correct (p : ℕ) (A : ITest) {m : ℕ} (σ : ℕ→Option (Fin m)) (z : Fin m→ℤ) :
   (test A σ).realize p z ↔ A.holds p (assigned σ z) := by
 induction A with
 | lt a b =>
   simp [test,relTwo,Form.realize,graph_correct,RadixCompiler.Test.holds]
 | eq a b =>
   simp [test,relTwo,Form.realize,graph_correct,RadixCompiler.Test.holds]
 | dvd d a =>
   simp [test,Form.realize,graph_correct,RadixCompiler.Test.holds]
 | and A B ihA ihB => simp [test,Form.realize,RadixCompiler.Test.holds,ihA,ihB]
 | or A B ihA ihB => simp [test,Form.realize,RadixCompiler.Test.holds,ihA,ihB]
 | never => simp [test,Form.realize,RadixCompiler.Test.holds]
def lookup (m i : ℕ) : Option (Fin m) := if h : i < m then some ⟨i,h⟩ else none
@[simp] theorem assigned_lookup (z : Fin m→ℤ) : assigned (lookup m) z = intEnv z := by
 funext i
 unfold assigned lookup intEnv
 split <;> simp [*]
def flatten : {m : ℕ} → IntFormula m → Form m
 | m,.atom A => test A (lookup m)
 | _,.neg F => .neg (flatten F)
 | _,.conj F G => .conj (flatten F) (flatten G)
 | _,.disj F G => .disj (flatten F) (flatten G)
 | _,.some F => .some (flatten F)
theorem flatten_correct (p : ℕ) (F : IntFormula m) (z : Fin m→ℤ) :
   (flatten F).realize p z ↔ F.realize p z := by
 induction F with
 | atom A => simp [flatten,IntFormula.realize,test_correct]
 | neg F ih => simpa only [flatten,Form.realize,IntFormula.realize] using not_congr (ih z)
 | conj F G ihF ihG =>
   simpa only [flatten,Form.realize,IntFormula.realize] using and_congr (ihF z) (ihG z)
 | disj F G ihF ihG =>
   simpa only [flatten,Form.realize,IntFormula.realize] using or_congr (ihF z) (ihG z)
 | some F ih =>
   simp only [flatten,Form.realize,IntFormula.realize]
   exact exists_congr fun x => ih (Fin.snoc z x)
end RadixElim.Flat
namespace RadixElim.Flat
def signed (pos : Bool) (x : ℕ) : ℤ := if pos then x else -(x:ℤ)
@[simp] theorem abs_signed (pos : Bool) (x : ℕ) : (signed pos x).natAbs = x := by
 cases pos <;> simp [signed]
theorem signed_surjective (z : ℤ) : ∃ b a, signed b a = z := by
 cases z with
 | ofNat n => exact ⟨true,n,rfl⟩
 | negSucc n => exact ⟨false,n+1,rfl⟩
def signedEnv (σ : Fin m→Bool) (z : Fin m→ℕ) : Fin m→ℤ :=
 fun i => signed (σ i) (z i)
@[simp] theorem signedEnv_snoc (σ : Fin m→Bool) (z : Fin m→ℕ) (b : Bool) (x : ℕ) :
   signedEnv (Fin.snoc σ b) (Fin.snoc z x) = Fin.snoc (signedEnv σ z) (signed b x) := by
 funext i
 refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [signedEnv]
def nval (p : ℕ) (z : Fin m→ℕ) : Symbol m → ℤ
 | .v i => z i
 | .powAbs i => (p:ℤ)^z i
 | .one => 1
def neval (p : ℕ) (z : Fin m→ℕ) (L : LTerm m) : ℤ :=
 (L.map (fun ⟨c,l⟩ => c*nval p z l)).sum
def Form.natRealize (p : ℕ) : {m : ℕ} → Form m → (Fin m→ℕ) → Prop
 | _,.eq A B,z => neval p z A = neval p z B
 | _,.lt A B,z => neval p z A < neval p z B
 | _,.dvd d A,z => (d:ℤ) ∣ neval p z A
 | _,.falsity,_ => False
 | _,.neg F,z => ¬ F.natRealize p z
 | _,.conj F G,z => F.natRealize p z ∧ G.natRealize p z
 | _,.disj F G,z => F.natRealize p z ∨ G.natRealize p z
 | _,.some F,z => ∃ x : ℕ, F.natRealize p (Fin.snoc z x)
def assignSigns (σ : Fin m→Bool) (L : LTerm m) : LTerm m :=
 L.map fun
   | (c,.v i) => (if σ i then c else -c,.v i)
   | a => a
theorem assignSigns_correct (p : ℕ) (σ : Fin m→Bool) (z : Fin m→ℕ) (L : LTerm m) :
   neval p z (assignSigns σ L) = eval p (signedEnv σ z) L := by
 induction L with
 | nil => rfl
 | cons a L ih =>
   rcases a with ⟨c,l⟩
   cases l with
   | v i =>
     cases h : σ i <;> simp [assignSigns,neval,eval,nval,Symbol.val,signedEnv,signed,h] at ih ⊢ <;>
       rw [ih] <;> ring
   | powAbs i => simp [assignSigns,neval,eval,nval,Symbol.val,signedEnv] at ih ⊢; rw [ih]
   | one => simp [assignSigns,neval,eval,nval,Symbol.val,signedEnv] at ih ⊢; rw [ih]
def naturalize : {m : ℕ} → Form m → (Fin m→Bool) → Form m
 | _,.eq A B,σ => .eq (assignSigns σ A) (assignSigns σ B)
 | _,.lt A B,σ => .lt (assignSigns σ A) (assignSigns σ B)
 | _,.dvd d A,σ => .dvd d (assignSigns σ A)
 | _,.falsity,_ => .falsity
 | _,.neg F,σ => .neg (naturalize F σ)
 | _,.conj F G,σ => .conj (naturalize F σ) (naturalize G σ)
 | _,.disj F G,σ => .disj (naturalize F σ) (naturalize G σ)
 | _,.some F,σ => .disj (.some (naturalize F (Fin.snoc σ true)))
     (.some (naturalize F (Fin.snoc σ false)))
theorem naturalize_correct (p : ℕ) (F : Form m) (σ : Fin m→Bool) (z : Fin m→ℕ) :
   (naturalize F σ).natRealize p z ↔ F.realize p (signedEnv σ z) := by
 induction F with
 | eq A B => simp [naturalize,Form.natRealize,Form.realize,assignSigns_correct]
 | lt A B => simp [naturalize,Form.natRealize,Form.realize,assignSigns_correct]
 | dvd d A => simp [naturalize,Form.natRealize,Form.realize,assignSigns_correct]
 | falsity => simp [naturalize,Form.natRealize,Form.realize]
 | neg F ih => simpa only [naturalize,Form.natRealize,Form.realize] using not_congr (ih σ z)
 | conj F G ihG ihF =>
   simp [naturalize,Form.natRealize,Form.realize,ihG,ihF]
 | disj F G ihG ihF =>
   simp [naturalize,Form.natRealize,Form.realize,ihG,ihF]
 | some F ih =>
   simp only [naturalize,Form.natRealize,Form.realize,ih,signedEnv_snoc]
   constructor
   · rintro (⟨x,hx⟩ | ⟨x,hx⟩)
     · exact ⟨signed true x,hx⟩
     · exact ⟨signed false x,hx⟩
   · rintro ⟨x,hx⟩
     obtain ⟨b,a,rfl⟩ := signed_surjective x
     cases b
     · exact Or.inr ⟨a,hx⟩
     · exact Or.inl ⟨a,hx⟩
theorem natural_sentence (p : ℕ) (F : IntFormula 0) :
   (naturalize (flatten F) Fin.elim0).natRealize p Fin.elim0 ↔ F.realize p Fin.elim0 := by
 have hz : signedEnv (m:=0) Fin.elim0 Fin.elim0 = Fin.elim0 := by
   funext i; exact i.elim0
 rw [naturalize_correct,hz,flatten_correct]
end RadixElim.Flat
namespace RadixElim.Flat
open OMA.S_mo_106551
def Symbol.code : Symbol m → ℕ
 | .v i => Nat.pair 1 i.val
 | .powAbs i => Nat.pair 2 i.val
 | .one => Nat.pair 3 0
def lcode (L : LTerm m) : ℕ :=
 Encodable.encode (L.map (fun ⟨c,l⟩ => (Encodable.encode c,l.code)))
def Form.code : {m : ℕ} → Form m → ℕ
 | _,.eq A B => Nat.pair 1 (Nat.pair (lcode A) (lcode B))
 | _,.lt A B => Nat.pair 2 (Nat.pair (lcode A) (lcode B))
 | _,.dvd d A => Nat.pair 3 (Nat.pair d (lcode A))
 | _,.falsity => Nat.pair 4 0
 | _,.neg F => Nat.pair 5 F.code
 | _,.conj F G => Nat.pair 6 (Nat.pair F.code G.code)
 | _,.disj F G => Nat.pair 7 (Nat.pair F.code G.code)
 | _,.some F => Nat.pair 8 F.code
def compileNatural (p : ℕ) (F : Formula 0) : Form 0 :=
 naturalize (flatten (RadixElim.compile p F)) Fin.elim0
theorem compileNatural_correct (p : ℕ) (hp : p.Prime) (F : Formula 0) :
   (compileNatural p F).natRealize p Fin.elim0 ↔ F.realize p Fin.elim0 :=
 (natural_sentence p _).trans (RadixElim.compile_correct p hp F)
end RadixElim.Flat
namespace RadixCodeFold
variable {α β : Type*}
def table (step : α → ℕ × List β → β) (a : α) : ℕ → List β
 | 0 => []
 | n+1 =>
   let q := table step a n
   q ++ [step a (n,q)]
def value (step : α → ℕ × List β → β) (a : α) (n : ℕ) : β :=
 step a (n,table step a n)
theorem table_length (step : α → ℕ × List β → β) (a : α) (n : ℕ) :
   (table step a n).length = n := by
 induction n with
 | zero => rfl
 | succ n ih => simp [table,ih]
theorem lookup (step : α → ℕ × List β → β) (a : α) (d : β) {i n : ℕ}
   (h : i<n) : (table step a n).getD i d = value step a i := by
 induction n with
 | zero => omega
 | succ n ih =>
   by_cases h' : i<n
   · rw [table,List.getD_append _ _ _ _ (by rw [table_length];exact h')]
     exact ih h'
   · have he : i=n := by omega
     subst i
     rw [table,List.getD_append_right _ _ _ _ (by rw [table_length]),table_length]
     simp [value,List.getD]
variable [Primcodable α] [Primcodable β]
theorem table_primrec {step : α → ℕ × List β → β} (h : Primrec₂ step) :
   Primrec₂ (table step) := by
 have hnext : Primrec₂ (fun (_a : α) (x : ℕ × List β) => x.2 ++ [step _a x]) :=
   (Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd) h).to₂
 refine (Primrec.nat_rec (Primrec.const ([] : List β)) hnext).of_eq ?_
 intro a n
 induction n with
 | zero => rfl
 | succ n ih => simp [table, ←ih]
theorem value_primrec {step : α → ℕ × List β → β} (h : Primrec₂ step) :
   Primrec₂ (value step) :=
 h.comp₂ Primrec₂.left ((Primrec.pair Primrec.snd (table_primrec h)).to₂)
end RadixCodeFold
namespace RadixCodeFold
variable {α β : Type*}
abbrev Rows (β : Type*) := List (List β)
def rowStep (f : α → ℕ × ℕ × Rows β → β)
   (a : α × ℕ) (c : ℕ × Rows β) : List β :=
 (List.range (a.2+1)).map (fun n => f a.1 (n,c.1,c.2))
def boundedValue (f : α → ℕ × ℕ × Rows β → β) (a : α) (B : ℕ) (d : β)
   (n c : ℕ) : β :=
 (value (rowStep f) (a,B) c).getD n d
theorem boundedValue_eq {f : α → ℕ × ℕ × Rows β → β} {a : α} {B : ℕ} {d : β}
   {n c : ℕ} (hn : n≤B) :
   boundedValue f a B d n c = f a (n,c,table (rowStep f) (a,B) c) := by
 unfold boundedValue value rowStep
 rw [List.getD_eq_getElem _ _ (by simp; omega)]
 simp
theorem boundedLookup (f : α → ℕ × ℕ × Rows β → β) (a : α) (B : ℕ) (d : β)
   {n c i : ℕ} (hi : i<c) :
   ((table (rowStep f) (a,B) c).getD i []).getD n d = boundedValue f a B d n i := by
 rw [lookup (rowStep f) (a,B) [] hi]
 rfl
variable [Primcodable α] [Primcodable β]
theorem rowStep_primrec {f : α → ℕ × ℕ × Rows β → β} (H : Primrec₂ f) :
   Primrec₂ (rowStep f) := by
 let A := (α × ℕ) × (ℕ × Rows β)
 have bound : Primrec (fun w : A => w.1.2) := Primrec.snd.comp Primrec.fst
 have range : Primrec (fun w : A => List.range (w.1.2+1)) :=
   Primrec.list_range.comp (Primrec.succ.comp bound)
 have calcPR : Primrec₂ (fun (w : A) (n : ℕ) => f w.1.1 (n,w.2.1,w.2.2)) :=
   (H.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
     (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
 exact (Primrec.list_map range calcPR).to₂
theorem boundedValue_primrec {f : α → ℕ × ℕ × Rows β → β} (H : Primrec₂ f) (d : β) :
   Primrec (fun x : (α × ℕ) × ℕ × ℕ => boundedValue f x.1.1 x.1.2 d x.2.1 x.2.2) := by
 exact (Primrec.list_getD d).comp
   ((value_primrec (rowStep_primrec H)).comp Primrec.fst (Primrec.snd.comp Primrec.snd))
   (Primrec.fst.comp Primrec.snd)
end RadixCodeFold
namespace RadixRaw
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm
abbrev CLeaf := ℕ × ℕ
abbrev CAffine := List (ℤ × CLeaf)
def leaf : Leaf n m → CLeaf
 | .one => (0,0)
 | .loc i => (1,i.val)
 | .int i => (2,i.val)
 | .power i => (3,i.val)
def affine (A : Affine n m) : CAffine := A.map (fun u => (u.1,leaf u.2))
end RadixRaw
namespace RadixRaw
open Encodable
theorem natCast_code (n : ℕ) : encode (Int.ofNat n) = 2*n := rfl
theorem negSucc_code (n : ℕ) : encode (Int.negSucc n) = 2*n+1 := rfl
theorem int_ofNat_primrec : Primrec Int.ofNat := by
 apply Primrec.dom_denumerable.mpr
 have h : Primrec (fun n : ℕ => 2*n) := Primrec.nat_mul.comp (Primrec.const _) Primrec.id
 simpa only [Denumerable.ofNat_nat,natCast_code] using Primrec.nat_iff.mp h
theorem int_negSucc_primrec : Primrec Int.negSucc := by
 apply Primrec.dom_denumerable.mpr
 have h : Primrec (fun n : ℕ => 2*n+1) :=
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.id) (Primrec.const _)
 simpa only [Denumerable.ofNat_nat,negSucc_code] using Primrec.nat_iff.mp h
def ofDiff (x y : ℕ) : ℤ :=
 if y ≤ x then Int.ofNat (x-y) else Int.negSucc (y-x-1)
theorem ofDiff_eq (x y : ℕ) : ofDiff x y = (x:ℤ)-(y:ℤ) := by
 unfold ofDiff
 split
 · exact Int.ofNat_sub ‹y ≤ x›
 · omega
theorem ofDiff_primrec : Primrec₂ ofDiff := by
 exact (Primrec.ite
   (Primrec.nat_le.comp Primrec.snd Primrec.fst)
   (int_ofNat_primrec.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
   (int_negSucc_primrec.comp (Primrec.nat_sub.comp
     (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const _)))).to₂
def components (z : ℤ) : ℕ × ℕ :=
 let c := encode z
 bif c.bodd then (0,c.div2+1) else (c.div2,0)
theorem components_eq (z : ℤ) :
   ((components z).1:ℤ)-((components z).2:ℤ)=z := by
 cases z with
 | ofNat n =>
   rw [components,natCast_code]
   have h1 : (2*n).bodd = false := Nat.bodd_bit false n
   have h2 : (2*n).div2 = n := Nat.div2_bit0 n
   simp [h1,h2]
 | negSucc n =>
   rw [components,negSucc_code]
   have h1 : (2*n+1).bodd = true := Nat.bodd_bit true n
   have h2 : (2*n+1).div2 = n := Nat.div2_bit1 n
   simp only [h1,h2,Bool.cond_true]
   omega
theorem components_primrec : Primrec components := by
 have pc : Primrec (fun z : ℤ => (encode z).div2) := Primrec.nat_div2.comp Primrec.encode
 exact Primrec.cond (Primrec.nat_bodd.comp Primrec.encode)
   ((Primrec.const _).pair (Primrec.nat_add.comp pc (Primrec.const _)))
   (pc.pair (Primrec.const _))
theorem int_neg_primrec : Primrec (fun x : ℤ => -x) := by
 refine (ofDiff_primrec.comp (Primrec.snd.comp components_primrec)
   (Primrec.fst.comp components_primrec)).of_eq ?_
 intro z
 rw [ofDiff_eq]
 calc
   _ = -(((components z).1:ℤ)-((components z).2:ℤ)) := by ring
   _ = -z := by rw [components_eq]
theorem int_add_primrec : Primrec₂ (fun x y : ℤ => x+y) := by
 let p := Primrec.fst.comp components_primrec
 let q := Primrec.snd.comp components_primrec
 refine (ofDiff_primrec.comp₂ (Primrec.nat_add.comp (p.comp Primrec.fst) (p.comp Primrec.snd)).to₂
   (Primrec.nat_add.comp (q.comp Primrec.fst) (q.comp Primrec.snd)).to₂).of_eq ?_
 intro x y
 rw [ofDiff_eq,Nat.cast_add,Nat.cast_add]
 calc
   _ = (((components x).1:ℤ)-((components x).2:ℤ)) +
       (((components y).1:ℤ)-((components y).2:ℤ)) := by ring
   _ = x+y := by rw [components_eq,components_eq]
theorem int_mul_primrec : Primrec₂ (fun x y : ℤ => x*y) := by
 let p := Primrec.fst.comp components_primrec
 let q := Primrec.snd.comp components_primrec
 have xp := p.comp (@Primrec.fst ℤ ℤ _ _)
 have xq := q.comp (@Primrec.fst ℤ ℤ _ _)
 have yp := p.comp (@Primrec.snd ℤ ℤ _ _)
 have yq := q.comp (@Primrec.snd ℤ ℤ _ _)
 refine (ofDiff_primrec.comp₂
   (Primrec.nat_add.comp (Primrec.nat_mul.comp xp yp) (Primrec.nat_mul.comp xq yq)).to₂
   (Primrec.nat_add.comp (Primrec.nat_mul.comp xp yq) (Primrec.nat_mul.comp xq yp)).to₂).of_eq ?_
 intro x y
 rw [ofDiff_eq,Nat.cast_add,Nat.cast_add,
   Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
 calc
   _ = (((components x).1:ℤ)-((components x).2:ℤ)) *
       (((components y).1:ℤ)-((components y).2:ℤ)) := by ring
   _ = x*y := by rw [components_eq,components_eq]
theorem int_natAbs_primrec : Primrec Int.natAbs := by
 refine (Primrec.nat_add.comp (Primrec.fst.comp components_primrec)
   (Primrec.snd.comp components_primrec)).of_eq ?_
 intro z
 cases z with
 | ofNat n =>
   rw [components,natCast_code]
   have h1 : (2*n).bodd = false := Nat.bodd_bit false n
   have h2 : (2*n).div2 = n := Nat.div2_bit0 n
   simp [h1,h2]
 | negSucc n =>
   rw [components,negSucc_code]
   have h1 : (2*n+1).bodd = true := Nat.bodd_bit true n
   have h2 : (2*n+1).div2 = n := Nat.div2_bit1 n
   simp [h1,h2,Int.natAbs]
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixCodeFold
def termStep (_ : Unit) (w : ℕ × List CAffine) : CAffine :=
 let t := Nat.unpair w.1
 if t.1=0 then [(1,(1,t.2))]
 else if t.1=1 then [(0,(0,0))]
 else if t.1=2 then [(1,(0,0))]
 else if t.1=3 then
   let ab := Nat.unpair t.2
   w.2.getD ab.1 [] ++ w.2.getD ab.2 []
 else []
theorem termStep_primrec : Primrec₂ termStep := by
 let V := ℕ × List CAffine
 have tag : Primrec (fun w:V => (Nat.unpair w.1).1) :=
   Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
 have data : Primrec (fun w:V => (Nat.unpair w.1).2) :=
   Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
 have x : Primrec (fun w:V => w.2.getD (Nat.unpair (Nat.unpair w.1).2).1 []) :=
   (Primrec.list_getD []).comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp data))
 have y : Primrec (fun w:V => w.2.getD (Nat.unpair (Nat.unpair w.1).2).2 []) :=
   (Primrec.list_getD []).comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp data))
 have first : Primrec (fun w:V => ([(1,(1,(Nat.unpair w.1).2))] : CAffine)) :=
   Primrec.list_cons.comp ((Primrec.const (1:ℤ)).pair ((Primrec.const (1:ℕ)).pair data))
     (Primrec.const [])
 have hs : Primrec (termStep ()) :=
   Primrec.ite (Primrec.eq.comp tag (Primrec.const 0)) first
     (Primrec.ite (Primrec.eq.comp tag (Primrec.const 1)) (Primrec.const [(0,(0,0))])
       (Primrec.ite (Primrec.eq.comp tag (Primrec.const 2)) (Primrec.const [(1,(0,0))])
         (Primrec.ite (Primrec.eq.comp tag (Primrec.const 3))
           (Primrec.list_append.comp x y) (Primrec.const []))))
 exact (hs.comp Primrec.snd).to₂
def termNormalCode (c : ℕ) : CAffine :=
 value termStep () c
theorem termNormalCode_primrec : Primrec termNormalCode :=
 (value_primrec termStep_primrec).comp (Primrec.const _) Primrec.id
theorem termNormalCode_correct {n : ℕ} (m : ℕ) (t : OMA.S_mo_106551.Term n) :
   termNormalCode t.code = affine (MixedTerm.norm (t.prepare m)) := by
 induction t with
 | var i => simp [termNormalCode,value,termStep,Term.code,Term.prepare,MixedTerm.norm,affine,leaf]
 | zero => simp [termNormalCode,value,termStep,Term.code,Term.prepare,MixedTerm.norm,affine,leaf]
 | one => simp [termNormalCode,value,termStep,Term.code,Term.prepare,MixedTerm.norm,affine,leaf]
 | add s t ihs iht =>
   let c := Nat.pair 3 (Nat.pair s.code t.code)
   have hlt : Nat.pair s.code t.code < c := right_lt_pair_of_pos _ _ (by decide)
   have hs : s.code < c := (Nat.left_le_pair _ _).trans_lt hlt
   have ht : t.code < c := (Nat.right_le_pair _ _).trans_lt hlt
   have hw : termNormalCode c = (table termStep () c).getD s.code [] ++
       (table termStep () c).getD t.code [] := by
     simp [termNormalCode,value,termStep,c] <;> rfl
   change termNormalCode c = _
   rw [hw,lookup termStep () [] hs,lookup termStep () [] ht]
   change termNormalCode s.code ++ termNormalCode t.code = _
   rw [ihs,iht]
   simp [Term.prepare,MixedTerm.norm,affine]
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm
def cScale (q : ℤ) (A : CAffine) : CAffine := A.map (fun u => (q*u.1,u.2))
theorem cScale_affine (q : ℤ) (A : Affine n m) :
   cScale q (affine A) = affine (A.scale q) := by
 simp only [cScale,affine,Affine.scale,List.map_map,Function.comp_def]
theorem cScale_primrec : Primrec₂ cScale := by
 have hh : Primrec₂ (fun (z : ℤ × CAffine) (u : ℤ × CLeaf) => (z.1*u.1,u.2)) :=
   ((int_mul_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
     (Primrec.snd.comp Primrec.snd)).to₂
 exact (Primrec.list_map Primrec.snd hh).to₂
def isLast (n : ℕ) (u : CLeaf) : Prop := u.1=1 ∧ u.2=n
instance (n : ℕ) (u : CLeaf) : Decidable (isLast n u) :=
 inferInstanceAs (Decidable (u.1=1 ∧ u.2=n))
def rawStep (n : ℕ) (a : (ℤ × CLeaf) × (ℤ × CAffine)) : ℤ × CAffine :=
 if isLast n a.1.2 then (a.1.1+a.2.1,a.2.2)
 else (a.2.1,a.1 :: a.2.2)
def pop (n : ℕ) : CAffine → ℤ × CAffine
 | [] => (0,[])
 | a :: A => rawStep n (a,pop n A)
theorem pop_affine {n m : ℕ} (A : Affine (n+1) m) :
   pop n (affine A) = (A.pop.1,affine A.pop.2) := by
 induction A with
 | nil => rfl
 | cons x A ih =>
   obtain ⟨c,l⟩ := x
   cases l with
   | one =>
     simp [affine,pop,rawStep,isLast,leaf,Affine.pop,Leaf.pop] at ih ⊢
     rw [ih] <;> simp
   | int i =>
     simp [affine,pop,rawStep,isLast,leaf,Affine.pop,Leaf.pop] at ih ⊢
     rw [ih] <;> simp
   | power i =>
     simp [affine,pop,rawStep,isLast,leaf,Affine.pop,Leaf.pop] at ih ⊢
     rw [ih] <;> simp
   | loc i =>
     refine Fin.lastCases ?_ (fun j => ?_) i
     · simp [affine,pop,rawStep,isLast,leaf,Affine.pop,Leaf.pop] at ih ⊢
       rw [ih] <;> simp
     · have hj : j.val ≠ n := Nat.ne_of_lt j.isLt
       simp [affine,pop,rawStep,isLast,leaf,Affine.pop,Leaf.pop,hj] at ih ⊢
       rw [ih] <;> simp
theorem rawStep_primrec : Primrec₂ rawStep := by
 let Z := ℕ × ((ℤ × CLeaf) × (ℤ × CAffine))
 have c : Primrec (fun z : Z => z.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
 have l : Primrec (fun z : Z => z.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
 have a : Primrec (fun z : Z => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have b : Primrec (fun z : Z => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 have q : PrimrecPred (fun z : Z => isLast z.1 z.2.1.2) :=
   (Primrec.eq.comp (Primrec.fst.comp l) (Primrec.const 1)).and
     (Primrec.eq.comp (Primrec.snd.comp l) Primrec.fst)
 exact (Primrec.ite q ((int_add_primrec.comp c a).pair b)
   (a.pair (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) b))).to₂
theorem rawPop_primrec : Primrec₂ pop := by
 have hf : Primrec (fun u : ℕ × CAffine =>
   u.2.foldr (fun b q => rawStep u.1 (b,q)) ((0,[]) : ℤ × CAffine)) :=
   Primrec.list_foldr Primrec.snd (Primrec.const _)
     ((rawStep_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)
 refine hf.to₂.of_eq ?_
 intro n A
 induction A with
 | nil => rfl
 | cons a A ih => simp only [List.foldr_cons,pop,ih]
def onlyCenter : CAffine → CAffine :=
 List.filter (fun u => decide (u.2.1≤1))
def onlyCoeffs : CAffine → List ℤ :=
 List.foldr (fun u L => if u.2.1=3 then u.1::L else L) []
theorem onlyCenter_affine (A : Affine n m) (k : ℕ) :
   onlyCenter (affine A) = affine (Affine.centerForm (k:=k) A) := by
 induction A with
 | nil => rfl
 | cons x A ih =>
   obtain ⟨c,l⟩ := x
   cases l <;> simp [affine,onlyCenter,leaf,Affine.centerForm] at ih ⊢ <;> rw [ih] <;> simp
theorem onlyCoeffs_affine (A : Affine n m) :
   onlyCoeffs (affine A) = A.coeffs := by
 induction A with
 | nil => rfl
 | cons x A ih =>
   obtain ⟨c,l⟩ := x
   cases l <;> simp [affine,onlyCoeffs,leaf,Affine.coeffs] at ih ⊢ <;> rw [ih] <;> simp
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixElim Encodable
def tag (k a : ℕ) : ℕ := Nat.pair k a
def bin (k a b : ℕ) : ℕ := tag k (Nat.pair a b)
def eqCode (A : CAffine) : ℕ := tag 3 (encode A)
def ltCode (A : CAffine) : ℕ := tag 4 (encode A)
def dvdCode (d : ℕ) (A : CAffine) : ℕ := bin 5 d (encode A)
def negCode : ℕ → ℕ := tag 6
def conjCode : ℕ → ℕ → ℕ := bin 7
def disjCode : ℕ → ℕ → ℕ := bin 8
def someCode : ℕ → ℕ := tag 9
def ready : {n m : ℕ} → Ready n m → ℕ
 | _,_,.truth => tag 1 0
 | _,_,.falsity => tag 2 0
 | _,_,.eq A => eqCode (affine A)
 | _,_,.lt A => ltCode (affine A)
 | _,_,.dvd d A => dvdCode d (affine A)
 | _,_,.neg F => negCode (ready F)
 | _,_,.conj F G => conjCode (ready F) (ready G)
 | _,_,.disj F G => disjCode (ready F) (ready G)
 | _,_,.some F => someCode (ready F)
theorem tag_primrec (k : ℕ) : Primrec (tag k) :=
 Primrec₂.natPair.comp (Primrec.const _) Primrec.id
theorem bin_primrec (k : ℕ) : Primrec₂ (bin k) :=
 ((tag_primrec k).comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd)).to₂
theorem eqCode_primrec : Primrec eqCode := (tag_primrec 3).comp Primrec.encode
theorem ltCode_primrec : Primrec ltCode := (tag_primrec 4).comp Primrec.encode
theorem dvdCode_primrec : Primrec₂ dvdCode :=
 ((bin_primrec 5).comp Primrec.fst (Primrec.encode.comp Primrec.snd)).to₂
theorem negCode_primrec : Primrec negCode := tag_primrec 6
theorem conjCode_primrec : Primrec₂ conjCode := bin_primrec 7
theorem disjCode_primrec : Primrec₂ disjCode := bin_primrec 8
theorem someCode_primrec : Primrec someCode := tag_primrec 9
theorem payload_lt_tag (k a : ℕ) (h : 0<k) : a < tag k a :=
 right_lt_pair_of_pos _ _ h
theorem left_lt_bin (k a b : ℕ) (h : 0<k) : a < bin k a b :=
 (Nat.left_le_pair _ _).trans_lt (payload_lt_tag _ _ h)
theorem right_lt_bin (k a b : ℕ) (h : 0<k) : b < bin k a b :=
 (Nat.right_le_pair _ _).trans_lt (payload_lt_tag _ _ h)
end RadixRaw
namespace RadixRaw
open RadixCodeFold Encodable
variable {α β : Type*}
def walkStep (l : α → ℕ × ℕ → β) (u : α → ℕ × β → β)
   (b : α → ℕ × β × β → β) (d : β) (a : α) (w : ℕ × List β) : β :=
 let h := Nat.unpair w.1
 let q := Nat.unpair h.2
 let get := fun c => w.2.getD c d
 if h.1=6 ∨ h.1=9 then u a (h.1,get h.2)
 else if h.1=7 ∨ h.1=8 then b a (h.1,get q.1,get q.2)
 else l a h
def walk (l : α → ℕ × ℕ → β) (u : α → ℕ × β → β) (b : α → ℕ × β × β → β)
   (d : β) (a : α) (c : ℕ) : β := value (walkStep l u b d) a c
theorem walk_leaf {l : α → ℕ×ℕ→β} {u b d a} (k c : ℕ) (hk : k≤5) :
   walk l u b d a (tag k c) = l a (k,c) := by
 simp [walk,value,walkStep,tag,show ¬(k=6∨k=9) by omega,show ¬(k=7∨k=8) by omega]
theorem walk_unary {l : α → ℕ×ℕ→β} {u b d a} (k c : ℕ) (hk : k=6 ∨ k=9) :
   walk l u b d a (tag k c) = u a (k,walk l u b d a c) := by
 have h := lookup (walkStep l u b d) a d (payload_lt_tag k c (by omega))
 change walkStep l u b d a (tag k c,table (walkStep l u b d) a (tag k c)) = _
 have hw : walkStep l u b d a (tag k c,table (walkStep l u b d) a (tag k c)) =
     u a (k,(table (walkStep l u b d) a (tag k c)).getD c d) := by
   simp only [walkStep,tag,Nat.unpair_pair,hk,if_true]
 rw [hw,h] <;> rfl
theorem walk_binary {l : α → ℕ×ℕ→β} {u b d a} (k c e : ℕ) (hk : k=7 ∨ k=8) :
   walk l u b d a (bin k c e) = b a (k,walk l u b d a c,walk l u b d a e) := by
 have hc := lookup (walkStep l u b d) a d (left_lt_bin k c e (by omega))
 have he := lookup (walkStep l u b d) a d (right_lt_bin k c e (by omega))
 change walkStep l u b d a (bin k c e,table (walkStep l u b d) a (bin k c e)) = _
 have hw : walkStep l u b d a (bin k c e,table (walkStep l u b d) a (bin k c e)) =
     b a (k,(table (walkStep l u b d) a (bin k c e)).getD c d,
       (table (walkStep l u b d) a (bin k c e)).getD e d) := by
   simp only [walkStep,bin,tag,Nat.unpair_pair,hk,if_true,show ¬(k=6∨k=9) by omega,if_false]
 rw [hw,hc,he] <;> rfl
variable [Primcodable α] [Primcodable β]
theorem walkStep_primrec {l : α → ℕ×ℕ→β} {u : α → ℕ×β→β} {b : α → ℕ×β×β→β} (d : β)
   (hl : Primrec₂ l) (hu : Primrec₂ u) (hb : Primrec₂ b) : Primrec₂ (walkStep l u b d) := by
 let W := α × (ℕ × List β)
 have A : Primrec (fun x : W => x.1) := Primrec.fst
 have C : Primrec (fun x : W => x.2.1) := Primrec.fst.comp Primrec.snd
 have T : Primrec (fun x : W => x.2.2) := Primrec.snd.comp Primrec.snd
 have p := Primrec.unpair.comp C
 have k := Primrec.fst.comp p
 have q := Primrec.snd.comp p
 have j := Primrec.unpair.comp q
 have getX {x : W→ℕ} (hx : Primrec x) : Primrec (fun w : W => w.2.2.getD (x w) d) :=
   (Primrec.list_getD d).comp T hx
 have test (z : ℕ) : PrimrecPred (fun w : W => (Nat.unpair w.2.1).1=z) :=
   Primrec.eq.comp k (Primrec.const z)
 exact (Primrec.ite ((test 6).or (test 9))
   (hu.comp A (k.pair (getX q)))
   (Primrec.ite ((test 7).or (test 8))
     (hb.comp A (k.pair ((getX (Primrec.fst.comp j)).pair (getX (Primrec.snd.comp j)))))
     (hl.comp A p))).to₂
theorem walk_primrec {l : α → ℕ×ℕ→β} {u : α → ℕ×β→β} {b : α → ℕ×β×β→β} (d : β)
   (hl : Primrec₂ l) (hu : Primrec₂ u) (hb : Primrec₂ b) : Primrec₂ (walk l u b d) :=
 value_primrec (walkStep_primrec d hl hu hb)
def decodeAffine (c : ℕ) : CAffine := (Encodable.decode c).getD []
theorem decodeAffine_primrec : Primrec decodeAffine :=
 Primrec.option_getD.comp (Primrec.decode (α:=CAffine)) (Primrec.const [])
@[simp] theorem decodeAffine_encode (A : CAffine) : decodeAffine (encode A) = A := by
 simp [decodeAffine]
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixElim RadixCodeFold
def affineNeg (A : CAffine) : CAffine := A.map (fun e => (-e.1,e.2))
def affineMinus (A B : CAffine) : CAffine := A ++ affineNeg B
theorem affineNeg_primrec : Primrec affineNeg := by
 have h : Primrec₂ (fun (_ : CAffine) (e : ℤ × CLeaf) => (-e.1,e.2)) :=
   ((int_neg_primrec.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂
 exact Primrec.list_map Primrec.id h
theorem affineMinus_primrec : Primrec₂ affineMinus :=
 (Primrec.list_append.comp Primrec.fst (affineNeg_primrec.comp Primrec.snd)).to₂
theorem affineMinus_norm (s t : MixedTerm n m) :
   affine (MixedTerm.norm (.minus s t)) =
     affineMinus (affine (MixedTerm.norm s)) (affine (MixedTerm.norm t)) := by
 simp [affine,affineMinus,affineNeg,MixedTerm.norm,List.map_map,Function.comp_def]
def minusVar (a : CAffine) (k m : ℕ) : CAffine := a ++ [(-1,(k,m))]
theorem minusVar_primrec :
   Primrec (fun x : CAffine × ℕ × ℕ => minusVar x.1 x.2.1 x.2.2) :=
 Primrec.list_append.comp Primrec.fst (Primrec.list_cons.comp
   ((Primrec.const (-1:ℤ)).pair Primrec.snd) (Primrec.const []))
def sourceStep (R : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (w : ℕ × ℕ × Rows ℕ) : ℕ :=
 let n := w.1
 let q := Nat.unpair w.2.1
 let a := Nat.unpair q.2
 let get := fun j c => ((w.2.2.getD c []).getD j 0)
 if q.1=0 then eqCode (affineMinus (termNormalCode a.1) (termNormalCode a.2))
 else if q.1=1 then ltCode (affineMinus (termNormalCode a.1) (termNormalCode a.2))
 else if q.1=2 then someCode (eqCode (minusVar (termNormalCode q.2) 2 m))
 else if q.1=3 then someCode (conjCode
     (eqCode (minusVar (termNormalCode a.1) 2 m))
     (eqCode (minusVar (termNormalCode a.2) 3 m)))
 else if q.1=4 then negCode (get n q.2)
 else if q.1=5 then conjCode (get n a.1) (get n a.2)
 else if q.1=6 then negCode (R n m (negCode (get (n+1) q.2)))
 else tag 2 0
theorem sourceStep_primrec {R : ℕ → ℕ → ℕ → ℕ}
   (hR : Primrec (fun x : ℕ × ℕ × ℕ => R x.1 x.2.1 x.2.2)) :
   Primrec₂ (sourceStep R) := by
 let W := ℕ × (ℕ × ℕ × Rows ℕ)
 have M : Primrec (fun x : W => x.1) := Primrec.fst
 have N : Primrec (fun x : W => x.2.1) := Primrec.fst.comp Primrec.snd
 have C : Primrec (fun x : W => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have T : Primrec (fun x : W => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 have q := Primrec.unpair.comp C
 have tg := Primrec.fst.comp q
 have b := Primrec.snd.comp q
 have a := Primrec.unpair.comp b
 have l := Primrec.fst.comp a
 have r := Primrec.snd.comp a
 have U j c (hJ : Primrec j) (hC : Primrec c) :
     Primrec (fun x : W => ((x.2.2.2.getD (c x) []).getD (j x) 0)) :=
   (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp T hC) hJ
 have L := termNormalCode_primrec.comp l
 have Q := termNormalCode_primrec.comp r
 have V := termNormalCode_primrec.comp b
 have arb {f : W → CAffine} (hf : Primrec f) (k : ℕ) :
     Primrec (fun x => minusVar (f x) k x.1) :=
   minusVar_primrec.comp (hf.pair ((Primrec.const k).pair M))
 have pq := affineMinus_primrec.comp L Q
 have isTag (k : ℕ) : PrimrecPred (fun x : W => (Nat.unpair x.2.2.1).1=k) :=
   Primrec.eq.comp tg (Primrec.const k)
 exact (Primrec.ite (isTag 0) (eqCode_primrec.comp pq)
   (Primrec.ite (isTag 1) (ltCode_primrec.comp pq)
   (Primrec.ite (isTag 2) (someCode_primrec.comp (eqCode_primrec.comp (arb V 2)))
   (Primrec.ite (isTag 3) (someCode_primrec.comp (conjCode_primrec.comp
     (eqCode_primrec.comp (arb L 2)) (eqCode_primrec.comp (arb Q 3))))
   (Primrec.ite (isTag 4) (negCode_primrec.comp (U _ _ N b))
   (Primrec.ite (isTag 5) (conjCode_primrec.comp (U _ _ N l) (U _ _ N r))
   (Primrec.ite (isTag 6)
     (negCode_primrec.comp (hR.comp (N.pair (M.pair
       (negCode_primrec.comp (U _ _ (Primrec.succ.comp N) b))))))
     (Primrec.const (tag 2 0))))))))).to₂
def sourceRaw (R : ℕ → ℕ → ℕ → ℕ) (n m c : ℕ) : ℕ :=
 boundedValue (sourceStep R) m (n+c) 0 n c
theorem sourceRaw_primrec {R : ℕ → ℕ → ℕ → ℕ}
   (hR : Primrec (fun x : ℕ × ℕ × ℕ => R x.1 x.2.1 x.2.2)) :
   Primrec (fun x : ℕ × ℕ × ℕ => sourceRaw R x.1 x.2.1 x.2.2) := by
 have N : Primrec (fun x : ℕ×ℕ×ℕ => x.1) := Primrec.fst
 have M : Primrec (fun x : ℕ×ℕ×ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
 have C : Primrec (fun x : ℕ×ℕ×ℕ => x.2.2) := Primrec.snd.comp Primrec.snd
 exact (boundedValue_primrec (sourceStep_primrec hR) 0).comp
   ((M.pair (Primrec.nat_add.comp N C)).pair (N.pair C))
theorem sourceRaw_correct {R : ℕ → ℕ → ℕ → ℕ}
   (hR : ∀ {n m : ℕ} (F : Ready (n+1) m), R n m (ready F) = ready F.project)
   (F : Formula n) (m : ℕ) :
   sourceRaw R n m F.code = ready (convert (F.prepare m)) := by
 suffices H : ∀ B, n+F.code≤B →
     boundedValue (sourceStep R) m B 0 n F.code = ready (convert (F.prepare m)) from H _ le_rfl
 induction F with
 | eq s t =>
   intro B h
   rw [boundedValue_eq (by omega)]
   simp [sourceStep,Formula.code,Formula.prepare,convert,ready,
     affineMinus_norm,termNormalCode_correct m]
 | lt s t =>
   intro B h
   rw [boundedValue_eq (by omega)]
   simp [sourceStep,Formula.code,Formula.prepare,convert,ready,
     affineMinus_norm,termNormalCode_correct m]
 | isInteger t =>
   intro B h
   rw [boundedValue_eq (by omega)]
   simp [sourceStep,Formula.code,Formula.prepare,convert,ready,
     affineMinus_norm,termNormalCode_correct (m+1),affineMinus,affineNeg,
     affine,leaf,MixedTerm.norm,minusVar]
 | powerGraph s t =>
   intro B h
   rw [boundedValue_eq (by omega)]
   simp [sourceStep,Formula.code,Formula.prepare,convert,ready,
     affineMinus_norm,termNormalCode_correct (m+1),affineMinus,affineNeg,
     affine,leaf,MixedTerm.norm,minusVar]
 | @neg n F ih =>
   intro B h
   rw [boundedValue_eq (by omega)]
   let c := (Formula.neg F).code
   have hc : F.code<c := right_lt_pair_of_pos _ _ (by decide)
   have hw : sourceStep R m (n,c,table (rowStep (sourceStep R)) (m,B) c) =
       negCode (((table (rowStep (sourceStep R)) (m,B) c).getD F.code []).getD n 0) := by
     simp [sourceStep,c,Formula.code]
   rw [hw,boundedLookup (sourceStep R) m B 0 hc,ih B (by omega)]
   simp only [Formula.prepare,convert,ready]
 | @conj n F G ihF ihG =>
   intro B h
   rw [boundedValue_eq (by omega)]
   let c := (Formula.conj F G).code
   have hf : F.code<c := left_lt_bin _ _ _ (by decide)
   have hg : G.code<c := right_lt_bin _ _ _ (by decide)
   have hw : sourceStep R m (n,c,table (rowStep (sourceStep R)) (m,B) c) =
       conjCode (((table (rowStep (sourceStep R)) (m,B) c).getD F.code []).getD n 0)
                (((table (rowStep (sourceStep R)) (m,B) c).getD G.code []).getD n 0) := by
     simp [sourceStep,c,Formula.code]
   rw [hw,boundedLookup (sourceStep R) m B 0 hf,boundedLookup (sourceStep R) m B 0 hg,
     ihF B (by omega),ihG B (by omega)]
   simp only [Formula.prepare,convert,ready]
 | @all n F ih =>
   intro B h
   rw [boundedValue_eq (by omega)]
   let c := (Formula.all F).code
   have hc : F.code<c := right_lt_pair_of_pos _ _ (by decide)
   have hw : sourceStep R m (n,c,table (rowStep (sourceStep R)) (m,B) c) =
       negCode (R n m (negCode (((table (rowStep (sourceStep R)) (m,B) c).getD F.code []).getD (n+1) 0))) := by
     simp [sourceStep,c,Formula.code]
   rw [hw,boundedLookup (sourceStep R) m B 0 hc,ih B (by omega)]
   simp only [Formula.prepare,convert,ready]
   simpa only [ready] using congrArg negCode (hR (Ready.neg (convert (F.prepare m))))
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixElim Encodable
@[simp] theorem affine_append {n m : ℕ} (A B : Affine n m) :
   affine (A++B) = affine A ++ affine B := by simp [affine]
@[simp] theorem affine_weaken {n m : ℕ} (A : Affine n m) :
   affine (A.renameInt Fin.castSucc) = affine A := by
 induction A with
 | nil => rfl
 | cons x A ih =>
   rcases x with ⟨c,l⟩
   cases l <;> simp only [Affine.renameInt,List.map_cons,affine,Leaf.renameInt,leaf,Fin.val_castSucc,
     Prod.mk.injEq,true_and,List.cons.injEq] at ih ⊢ <;> exact ih
def rawSubAtom (n d : ℕ) (A B : CAffine) : CAffine :=
 let u := pop n B
 cScale u.1 A ++ cScale (Int.ofNat d) u.2
@[simp] theorem rawSubAtom_correct {n m : ℕ} (d : ℕ+) (A : Affine n m)
   (B : Affine (n+1) m) :
   rawSubAtom n d (affine A) (affine B) = affine (subAtom d A B) := by
 unfold rawSubAtom subAtom
 rw [pop_affine]
 simp [cScale_affine]
abbrev SubCtx := ℕ × ℕ × CAffine
theorem rawSubAtom_primrec :
   Primrec₂ (fun (x : SubCtx) (B : CAffine) => rawSubAtom x.1 x.2.1 x.2.2 B) := by
 let W := SubCtx × CAffine
 have n : Primrec (fun x : W => x.1.1) := Primrec.fst.comp Primrec.fst
 have d : Primrec (fun x : W => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have A : Primrec (fun x : W => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
 have pp := rawPop_primrec.comp n (@Primrec.snd SubCtx CAffine _ _)
 exact (Primrec.list_append.comp (cScale_primrec.comp (Primrec.fst.comp pp) A)
   (cScale_primrec.comp (int_ofNat_primrec.comp d) (Primrec.snd.comp pp))).to₂
def rawSubLeaf (x : SubCtx) (w : ℕ × ℕ) : ℕ :=
 let f := fun c => rawSubAtom x.1 x.2.1 x.2.2 (decodeAffine c)
 if w.1=3 then eqCode (f w.2)
 else if w.1=4 then ltCode (f w.2)
 else if w.1=5 then
   let u := Nat.unpair w.2
   dvdCode (x.2.1*u.1) (f u.2)
 else tag w.1 w.2
theorem rawSubLeaf_primrec : Primrec₂ rawSubLeaf := by
 let W := SubCtx × (ℕ × ℕ)
 have x : Primrec (fun z : W => z.1) := Primrec.fst
 have k : Primrec (fun z : W => z.2.1) := Primrec.fst.comp Primrec.snd
 have a : Primrec (fun z : W => z.2.2) := Primrec.snd.comp Primrec.snd
 have d : Primrec (fun z : W => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have u := Primrec.unpair.comp a
 have p := rawSubAtom_primrec.comp x (decodeAffine_primrec.comp a)
 have q := rawSubAtom_primrec.comp x (decodeAffine_primrec.comp (Primrec.snd.comp u))
 have test (i : ℕ) : PrimrecPred (fun z : W => z.2.1=i) := Primrec.eq.comp k (Primrec.const i)
 exact (Primrec.ite (test 3) (eqCode_primrec.comp p)
   (Primrec.ite (test 4) (ltCode_primrec.comp p)
   (Primrec.ite (test 5) (dvdCode_primrec.comp (Primrec.nat_mul.comp d (Primrec.fst.comp u)) q)
     (Primrec₂.natPair.comp k a)))).to₂
def keepUnary {α : Type*} (_ : α) (w : ℕ × ℕ) : ℕ := tag w.1 w.2
def keepBinary {α : Type*} (_ : α) (w : ℕ × ℕ × ℕ) : ℕ := bin w.1 w.2.1 w.2.2
theorem keepUnary_primrec {α : Type*} [Primcodable α] : Primrec₂ (keepUnary (α:=α)) :=
 (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
theorem keepBinary_primrec {α : Type*} [Primcodable α] : Primrec₂ (keepBinary (α:=α)) :=
 (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
   (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
     (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂
def rawSub (x : SubCtx) (c : ℕ) : ℕ :=
 walk rawSubLeaf keepUnary keepBinary 0 x c
theorem rawSub_primrec : Primrec₂ rawSub :=
 walk_primrec 0 rawSubLeaf_primrec keepUnary_primrec keepBinary_primrec
theorem rawSub_correct {n m : ℕ} (F : Ready (n+1) m)
   (d : ℕ+) (A : Affine n m) :
   rawSub (n,d,affine A) (ready F) = ready (F.subLast d A) := by
 induction F with
 | truth =>
   rw [ready,rawSub,walk_leaf _ _ (by decide)]
   simp [rawSubLeaf,Ready.subLast,ready]
 | falsity =>
   rw [ready,rawSub,walk_leaf _ _ (by decide)]
   simp [rawSubLeaf,Ready.subLast,ready]
 | eq B =>
   rw [ready,eqCode,rawSub,walk_leaf _ _ (by decide)]
   simp [rawSubLeaf,Ready.subLast,ready]
 | lt B =>
   rw [ready,ltCode,rawSub,walk_leaf _ _ (by decide)]
   simp [rawSubLeaf,Ready.subLast,ready]
 | dvd M B =>
   rw [ready,dvdCode,bin,rawSub,walk_leaf _ _ (by decide)]
   simp [rawSubLeaf,Ready.subLast,ready]
 | neg F ih =>
   rw [ready,negCode,rawSub,walk_unary _ _ (by decide)]
   simpa only [keepUnary,rawSub,Ready.subLast,ready,negCode] using congrArg (tag 6) (ih A)
 | conj F G ihF ihG =>
   rw [ready,conjCode,rawSub,walk_binary _ _ _ (by decide)]
   simpa only [rawSub,keepBinary,Ready.subLast,ready,conjCode] using
     congrArg₂ (bin 7) (ihF A) (ihG A)
 | disj F G ihF ihG =>
   rw [ready,disjCode,rawSub,walk_binary _ _ _ (by decide)]
   simpa only [rawSub,keepBinary,Ready.subLast,ready,disjCode] using
     congrArg₂ (bin 8) (ihF A) (ihG A)
 | some F ih =>
   rw [ready,someCode,rawSub,walk_unary _ _ (by decide)]
   simpa only [keepUnary,rawSub,Ready.subLast,ready,someCode,affine_weaken] using
     congrArg (tag 9) (ih (A.renameInt Fin.castSucc))
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixElim Encodable
abbrev CTemplate := ℕ × CAffine × List ℤ
def encodeTemplate (C : Template n) : CTemplate := (C.d, affine C.center, C.coeffs)
def rawBody (c : ℤ) (A : CAffine) : CAffine :=
 if 0<c then cScale (-1) A else A
def rawCut (n : ℕ) (A : CAffine) : List CTemplate :=
 let c := (pop n A).1
 let b := rawBody c (pop n A).2
 if c=0 then [] else [(c.natAbs,onlyCenter b,onlyCoeffs b)]
theorem rawBody_affine (A : Affine (n+1) m) :
   rawBody A.pop.1 (affine A.pop.2) = affine A.boundaryBody := by
 by_cases h : 0 < A.pop.1
 · simp [rawBody,Affine.boundaryBody,h,cScale,affine,List.map_map,Function.comp_def]
 · simp [rawBody,Affine.boundaryBody,h]
theorem rawCut_affine (A : Affine (n+1) m) :
   rawCut n (affine A) = (cutOf A).toList.map encodeTemplate := by
 unfold rawCut
 rw [pop_affine]
 by_cases h : A.pop.1=0
 · simp [h,cutOf]
 · simp [h,cutOf,rawBody_affine A,onlyCenter_affine A.boundaryBody 0,
     onlyCoeffs_affine A.boundaryBody,encodeTemplate,Affine.boundaryDenom]
private theorem int_positive_primrec' : PrimrecPred (fun c : ℤ => 0<c) := by
 refine (Primrec.nat_lt.comp (Primrec.snd.comp components_primrec)
     (Primrec.fst.comp components_primrec)).of_eq ?_
 intro c
 have h := components_eq c
 omega
theorem onlyCenter_primrec : Primrec onlyCenter :=
 Primrec.listFilter (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
theorem onlyCoeffs_primrec : Primrec onlyCoeffs := by
 let W := CAffine × ((ℤ × CLeaf) × List ℤ)
 have htag : Primrec (fun z : W => z.2.1.2.1) :=
   Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
 have hcoeff : Primrec (fun z : W => z.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
 have ht : Primrec (fun z : W => z.2.2) := Primrec.snd.comp Primrec.snd
 exact Primrec.list_foldr Primrec.id (Primrec.const [])
   (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
     (Primrec.list_cons.comp hcoeff ht) ht).to₂
theorem rawBody_primrec : Primrec₂ rawBody :=
 (Primrec.ite (int_positive_primrec'.comp Primrec.fst)
   (cScale_primrec.comp (Primrec.const (-1)) Primrec.snd) Primrec.snd).to₂
set_option maxHeartbeats 1000000 in
theorem rawCut_primrec : Primrec₂ rawCut := by
 let E := ℕ × CAffine
 have hpop : Primrec (fun z : E => pop z.1 z.2) := rawPop_primrec
 have ha : Primrec (fun z : E => (pop z.1 z.2).1) := Primrec.fst.comp hpop
 have hb : Primrec (fun z : E => rawBody (pop z.1 z.2).1 (pop z.1 z.2).2) :=
   rawBody_primrec.comp ha (Primrec.snd.comp hpop)
 have ht : Primrec (fun z : E =>
   ((pop z.1 z.2).1.natAbs,
     onlyCenter (rawBody (pop z.1 z.2).1 (pop z.1 z.2).2),
     onlyCoeffs (rawBody (pop z.1 z.2).1 (pop z.1 z.2).2))) :=
   (int_natAbs_primrec.comp ha).pair ((onlyCenter_primrec.comp hb).pair (onlyCoeffs_primrec.comp hb))
 exact (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (Primrec.const [])
   (Primrec.list_cons.comp ht (Primrec.const []))).to₂
def cutsLeaf (n : ℕ) (q : ℕ×ℕ) : List CTemplate :=
 if q.1=3 ∨ q.1=4 then rawCut n (decodeAffine q.2) else []
def cutsUnary (_ : ℕ) (q : ℕ × List CTemplate) : List CTemplate := q.2
def cutsBinary (_ : ℕ) (q : ℕ × List CTemplate × List CTemplate) : List CTemplate :=
 q.2.1 ++ q.2.2
def rawCuts (n c : ℕ) : List CTemplate :=
 walk cutsLeaf cutsUnary cutsBinary [] n c
def rawTemplates (n c : ℕ) : List CTemplate :=
 (1,[],[]) :: rawCuts n c
theorem cutsLeaf_primrec : Primrec₂ cutsLeaf := by
 let E := ℕ×(ℕ×ℕ)
 have htag : Primrec (fun z : E => z.2.1) := Primrec.fst.comp Primrec.snd
 have hp : Primrec (fun z : E => decodeAffine z.2.2) :=
   decodeAffine_primrec.comp (Primrec.snd.comp Primrec.snd)
 have test (k : ℕ) : PrimrecPred (fun z : E => z.2.1=k) :=
   Primrec.eq.comp htag (Primrec.const k)
 exact (Primrec.ite ((test 3).or (test 4))
   (rawCut_primrec.comp Primrec.fst hp) (Primrec.const [])).to₂
theorem rawCuts_primrec : Primrec₂ rawCuts :=
 walk_primrec [] cutsLeaf_primrec (Primrec.snd.comp Primrec.snd).to₂
   (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
     (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
theorem rawTemplates_primrec : Primrec₂ rawTemplates :=
 (Primrec.list_cons.comp (Primrec.const ((1,[],[]) : CTemplate)) rawCuts_primrec).to₂
private theorem cutLeaf_eq {n m : ℕ} (A : Affine (n+1) m) :
   rawCuts n (eqCode (affine A)) = (cutOf A).toList.map encodeTemplate := by
 rw [rawCuts,eqCode,walk_leaf 3 _ (by decide)]
 simp [cutsLeaf,rawCut_affine]
private theorem cutLeaf_lt {n m : ℕ} (A : Affine (n+1) m) :
   rawCuts n (ltCode (affine A)) = (cutOf A).toList.map encodeTemplate := by
 rw [rawCuts,ltCode,walk_leaf 4 _ (by decide)]
 simp [cutsLeaf,rawCut_affine]
theorem rawCuts_ready (F : Ready (n+1) m) :
  rawCuts n (ready F) = F.cuts.map encodeTemplate := by
 induction F with
 | truth => rw [rawCuts,ready,walk_leaf 1 _ (by decide)]; simp [cutsLeaf,Ready.cuts]
 | falsity => rw [rawCuts,ready,walk_leaf 2 _ (by decide)]; simp [cutsLeaf,Ready.cuts]
 | eq A => simpa only [ready,Ready.cuts] using cutLeaf_eq A
 | lt A => simpa only [ready,Ready.cuts] using cutLeaf_lt A
 | dvd d A =>
   rw [rawCuts,ready,dvdCode,bin,walk_leaf 5 _ (by decide)]
   simp [cutsLeaf,Ready.cuts]
 | neg F ih =>
   rw [rawCuts,ready,negCode,walk_unary 6 _ (by decide)]
   exact ih
 | conj F G ihF ihG =>
   rw [rawCuts,ready,conjCode,walk_binary 7 _ _ (by decide)]
   change rawCuts n (ready F) ++ rawCuts n (ready G) = (F.cuts ++ G.cuts).map encodeTemplate
   simp [ihF,ihG]
 | disj F G ihF ihG =>
   rw [rawCuts,ready,disjCode,walk_binary 8 _ _ (by decide)]
   change rawCuts n (ready F) ++ rawCuts n (ready G) = (F.cuts ++ G.cuts).map encodeTemplate
   simp [ihF,ihG]
 | some F ih =>
   rw [rawCuts,ready,someCode,walk_unary 9 _ (by decide)]
   exact ih
theorem rawTemplates_ready (F : Ready (n+1) m) :
  rawTemplates n (ready F) = F.templates.map encodeTemplate := by
 simp [rawTemplates,Ready.templates,rawCuts_ready,integerCuts,encodeTemplate,affine]
def modLeaf (_ : Unit) (q : ℕ×ℕ) : ℕ := if q.1=5 then (Nat.unpair q.2).1 else 1
def modUnary (_ : Unit) (q : ℕ×ℕ) : ℕ := q.2
def modBinary (_ : Unit) (q : ℕ×ℕ×ℕ) : ℕ := q.2.1 * q.2.2
def rawModulus (c : ℕ) : ℕ := walk modLeaf modUnary modBinary 1 () c
theorem rawModulus_primrec : Primrec rawModulus := by
 have A : Primrec₂ modLeaf :=
   (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 5))
     (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
     (Primrec.const 1)).to₂
 have B : Primrec₂ modUnary := (Primrec.snd.comp Primrec.snd).to₂
 have C : Primrec₂ modBinary :=
   (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
     (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
 exact (walk_primrec 1 A B C).comp (Primrec.const ()) Primrec.id
theorem rawModulus_ready (F : Ready n m) :
   rawModulus (ready F) = (F.modulus : ℕ) := by
 induction F with
 | truth => rw [rawModulus,ready,walk_leaf 1 _ (by decide)]; simp [modLeaf,Ready.modulus]
 | falsity => rw [rawModulus,ready,walk_leaf 2 _ (by decide)]; simp [modLeaf,Ready.modulus]
 | eq A => rw [rawModulus,ready,eqCode,walk_leaf 3 _ (by decide)]; simp [modLeaf,Ready.modulus]
 | lt A => rw [rawModulus,ready,ltCode,walk_leaf 4 _ (by decide)]; simp [modLeaf,Ready.modulus]
 | dvd d A =>
   rw [rawModulus,ready,dvdCode,bin,walk_leaf 5 _ (by decide)]
   simp [modLeaf,Ready.modulus]
 | neg F ih =>
   rw [rawModulus,ready,negCode,walk_unary 6 _ (by decide)]
   exact ih
 | conj F G ihF ihG =>
   rw [rawModulus,ready,conjCode,walk_binary 7 _ _ (by decide)]
   change rawModulus (ready F) * rawModulus (ready G) = ((F.modulus*G.modulus : ℕ+) : ℕ)
   simp [ihF,ihG]
 | disj F G ihF ihG =>
   rw [rawModulus,ready,disjCode,walk_binary 8 _ _ (by decide)]
   change rawModulus (ready F) * rawModulus (ready G) = ((F.modulus*G.modulus : ℕ+) : ℕ)
   simp [ihF,ihG]
 | some F ih =>
   rw [rawModulus,ready,someCode,walk_unary 9 _ (by decide)]
   exact ih
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551.MixedTerm RadixElim Encodable
def bump (s i : ℕ) : ℕ := if s ≤ i then i+1 else i
def renameLeaf (s : ℕ) (u : CLeaf) : CLeaf :=
 if u.1=2 ∨ u.1=3 then (u.1,bump s u.2) else u
def renameAffine (s : ℕ) (A : CAffine) : CAffine :=
 A.map (fun r => (r.1,renameLeaf s r.2))
theorem bump_primrec : Primrec₂ bump :=
 (Primrec.ite Primrec.nat_le (Primrec.succ.comp Primrec.snd) Primrec.snd).to₂
theorem renameLeaf_primrec : Primrec₂ renameLeaf := by
 have t : Primrec (fun X : ℕ×CLeaf => X.2.1) := Primrec.fst.comp Primrec.snd
 have i : Primrec (fun X : ℕ×CLeaf => X.2.2) := Primrec.snd.comp Primrec.snd
 exact (Primrec.ite ((Primrec.eq.comp t (Primrec.const 2)).or
     (Primrec.eq.comp t (Primrec.const 3)))
   (t.pair (bump_primrec.comp Primrec.fst i)) Primrec.snd).to₂
theorem renameAffine_primrec : Primrec₂ renameAffine := by
 let X := (ℕ×CAffine)×(ℤ×CLeaf)
 have s : Primrec (fun q : X => q.1.1) := Primrec.fst.comp Primrec.fst
 have c : Primrec (fun q : X => q.2.1) := Primrec.fst.comp Primrec.snd
 have u : Primrec (fun q : X => q.2.2) := Primrec.snd.comp Primrec.snd
 exact (Primrec.list_map Primrec.snd ((c.pair (renameLeaf_primrec.comp s u)).to₂)).to₂
def renameReadyLeaf (s : ℕ) (q : ℕ×ℕ) : ℕ :=
 if q.1=3 ∨ q.1=4 then tag q.1 (encode (renameAffine s (decodeAffine q.2)))
 else if q.1=5 then
   let (d,a) := Nat.unpair q.2
   dvdCode d (renameAffine s (decodeAffine a))
 else tag q.1 q.2
private def renameReadyUnary (_ : ℕ) (q : ℕ×ℕ) : ℕ := tag q.1 q.2
private def renameReadyBinary (_ : ℕ) (q : ℕ×ℕ×ℕ) : ℕ := bin q.1 q.2.1 q.2.2
def renameReady : ℕ→ℕ→ℕ :=
 walk renameReadyLeaf renameReadyUnary renameReadyBinary 0
theorem renameReadyLeaf_primrec : Primrec₂ renameReadyLeaf := by
 let X := ℕ×ℕ×ℕ
 have s : Primrec (fun q : X => q.1) := Primrec.fst
 have t : Primrec (fun q : X => q.2.1) := Primrec.fst.comp Primrec.snd
 have d : Primrec (fun q : X => q.2.2) := Primrec.snd.comp Primrec.snd
 have u := Primrec.unpair.comp d
 have first := Primrec.fst.comp u
 have last := Primrec.snd.comp u
 have aff {f : X→ℕ} (hf : Primrec f) : Primrec (fun q => renameAffine q.1 (decodeAffine (f q))) :=
   renameAffine_primrec.comp s (decodeAffine_primrec.comp hf)
 have test (k : ℕ) : PrimrecPred (fun q : X => q.2.1=k) :=
   Primrec.eq.comp t (Primrec.const k)
 exact (Primrec.ite ((test 3).or (test 4))
   (Primrec₂.natPair.comp t (Primrec.encode.comp (aff d)))
   (Primrec.ite (test 5)
     (dvdCode_primrec.comp first (aff last))
     (Primrec₂.natPair.comp t d))).to₂
theorem renameReady_primrec : Primrec₂ renameReady :=
 walk_primrec 0 renameReadyLeaf_primrec
   (((Primrec₂.natPair.comp Primrec.fst Primrec.snd).comp Primrec.snd).to₂)
   ((Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
     (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
       (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).to₂)
theorem leaf_rename_int (s : ℕ) (f : Fin m→Fin (m+1))
   (hf : ∀ i, (f i).val=bump s i.val) (L : Leaf n m) :
   renameLeaf s (leaf L) = leaf (L.renameInt f) := by
 cases L <;> simp [renameLeaf,leaf,Leaf.renameInt,hf]
theorem affine_rename_int (s : ℕ) (f : Fin m→Fin (m+1))
   (hf : ∀ i, (f i).val=bump s i.val) (A : Affine n m) :
   renameAffine s (affine A) = affine (A.renameInt f) := by
 simp only [renameAffine,affine,Affine.renameInt,List.map_map]
 apply List.map_congr_left
 rintro ⟨c,L⟩ _
 simp [leaf_rename_int s f hf]
private theorem extend_bump (s : ℕ) (hs : s≤m) (f : Fin m→Fin (m+1))
   (hf : ∀ i, (f i).val=bump s i.val) :
   ∀ i, (extendInt f i).val=bump s i.val := by
 intro i
 refine Fin.lastCases ?_ (fun j => ?_) i
 · simp [bump,hs]
 · simpa only [extendInt_castSucc,Fin.val_castSucc] using hf j
theorem renameReady_correct_of (s : ℕ) (F : Ready n m) (hs : s≤m)
   (f : Fin m→Fin (m+1)) (hf : ∀ i, (f i).val=bump s i.val) :
   renameReady s (ready F) = ready (F.renameInt f) := by
 induction F with
 | truth =>
   simp only [ready,Ready.renameInt,renameReady,walk_leaf 1 _ (by decide)]
   simp [renameReadyLeaf]
 | falsity =>
   simp only [ready,Ready.renameInt,renameReady,walk_leaf 2 _ (by decide)]
   simp [renameReadyLeaf]
 | eq A =>
   simp only [ready,Ready.renameInt,eqCode,renameReady,walk_leaf 3 _ (by decide)]
   simp [renameReadyLeaf,affine_rename_int s f hf]
 | lt A =>
   simp only [ready,Ready.renameInt,ltCode,renameReady,walk_leaf 4 _ (by decide)]
   simp [renameReadyLeaf,affine_rename_int s f hf]
 | dvd d A =>
   simp only [ready,Ready.renameInt,dvdCode,bin,renameReady,walk_leaf 5 _ (by decide)]
   simp [renameReadyLeaf,affine_rename_int s f hf,dvdCode,bin,tag]
 | neg F ih =>
   simp only [ready,Ready.renameInt,negCode,renameReady,walk_unary 6 _ (by decide)]
   change tag 6 (renameReady s (ready F)) = _
   rw [ih hs f hf]
 | conj F G ihF ihG =>
   simp only [ready,Ready.renameInt,conjCode,renameReady,walk_binary 7 _ _ (by decide)]
   change bin 7 (renameReady s (ready F)) (renameReady s (ready G)) = _
   rw [ihF hs f hf,ihG hs f hf]
 | disj F G ihF ihG =>
   simp only [ready,Ready.renameInt,disjCode,renameReady,walk_binary 8 _ _ (by decide)]
   change bin 8 (renameReady s (ready F)) (renameReady s (ready G)) = _
   rw [ihF hs f hf,ihG hs f hf]
 | some F ih =>
   simp only [ready,Ready.renameInt,someCode,renameReady,walk_unary 9 _ (by decide)]
   change tag 9 (renameReady s (ready F)) = _
   rw [ih (by omega) (extendInt f) (extend_bump s hs f hf)]
theorem renameReady_correct (F : Ready n m) :
   renameReady m (ready F) = ready (F.renameInt Fin.castSucc) := by
 exact renameReady_correct_of m F le_rfl Fin.castSucc (fun i => by
   simp [bump,not_le_of_gt i.isLt])
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551 OMA.S_mo_106551.MixedTerm RadixElim RadixCuts
variable {α β : Type*}
def rawAny (L : List α) (mk : α → ℕ) : ℕ :=
 L.foldr (fun b q => disjCode (mk b) q) (tag 2 0)
theorem rawAny_primrec [Primcodable α] [Primcodable β]
   {L : α → List β} {mk : α → β → ℕ} (hL : Primrec L) (hM : Primrec₂ mk) :
   Primrec (fun a => rawAny (L a) (mk a)) :=
 Primrec.list_foldr hL (Primrec.const _)
   (disjCode_primrec.comp (hM.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
     (Primrec.snd.comp Primrec.snd)).to₂
theorem rawAny_congr (L : List α) {mk mk' : α→ℕ} (h : ∀ u∈L, mk u=mk' u) :
   rawAny L mk = rawAny L mk' := by
 induction L with
 | nil => rfl
 | cons a L ih =>
   simp only [rawAny,List.foldr_cons]
   rw [h a (by simp)]
   exact congrArg (disjCode (mk' a)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
theorem rawAny_map (L : List α) (e : α→β) (mk : β→ℕ) :
   rawAny (L.map e) mk = rawAny L (fun a => mk (e a)) := by
 induction L with
 | nil => rfl
 | cons a L ih =>
   change disjCode (mk (e a)) (rawAny (L.map e) mk) = _
   rw [ih]
   rfl
theorem rawAny_ready (L : List α) (mk : α→Ready n m) :
   rawAny L (fun a => ready (mk a)) = ready (Ready.any L mk) := by
 induction L with
 | nil => simp [rawAny,Ready.any,ready]
 | cons a L ih =>
   change disjCode (ready (mk a)) (rawAny L (fun b => ready (mk b))) = _
   rw [ih]
   simp [Ready.any,ready]
theorem rawMasks_primrec : Primrec RadixCuts.masks := by
 have hc : Primrec₂ (fun (u : ℤ × List (List ℤ)) (D : List ℤ) => u.1 :: D) :=
   ((Primrec.list_cons (α := ℤ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
 have hs : Primrec (fun u : ℤ × List (List ℤ) => u.2 ++ u.2.map (u.1 :: ·)) :=
   Primrec.list_append.comp Primrec.snd (Primrec.list_map Primrec.snd hc)
 have hf : Primrec (fun C : List ℤ =>
     C.foldr (fun c L => L ++ L.map (c :: ·)) ([[]] : List (List ℤ))) :=
   Primrec.list_foldr Primrec.id (Primrec.const _) ((hs.comp Primrec.snd).to₂)
 apply hf.of_eq
 intro C
 induction C with
 | nil => rfl
 | cons c C ih => simp only [List.foldr_cons,RadixCuts.masks,ih]
abbrev RawPower := ℕ → List ℤ → ℕ → ℕ → ℕ → CAffine → ℕ
abbrev PowerArgs := ℕ × List ℤ × ℕ × ℕ × ℕ × CAffine
def callPower (P : RawPower) (x : PowerArgs) : ℕ :=
 P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
abbrev CandCtx := ℕ × ℕ × ℕ × ℕ
abbrev CandLeafCtx := CandCtx × CTemplate × List ℤ
def rawCandLeaf (P : RawPower) (q : CandLeafCtx) (j : ℕ) : ℕ :=
 let x := q.1
 let C := q.2.1
 let cs := q.2.2
 someCode (P x.1 (Int.ofNat j::cs) (x.2.1+1) C.1
   (renameReady x.2.1 x.2.2.1) (onlyCenter C.2.1 ++ [(1,(2,x.2.1))]))
def rawCandidate (P : RawPower) (x : CandCtx) (C : CTemplate) : ℕ :=
 rawAny (RadixCuts.masks C.2.2) (fun cs =>
   rawAny (List.range (C.1*x.2.2.2+1)) (rawCandLeaf P (x,C,cs)))
def rawProjectWith (P : RawPower) (n m f : ℕ) : ℕ :=
 rawAny (rawTemplates n f) (rawCandidate P (n,m,f,rawModulus f))
theorem rawCandLeaf_primrec {P : RawPower} (hP : Primrec (callPower P)) :
   Primrec₂ (rawCandLeaf P) := by
 let W := CandLeafCtx × ℕ
 have Q : Primrec (fun x : W => x.1) := Primrec.fst
 have X := Primrec.fst.comp Q
 have C := Primrec.fst.comp (Primrec.snd.comp Q)
 have cs := Primrec.snd.comp (Primrec.snd.comp Q)
 have N := Primrec.fst.comp X
 have M := Primrec.fst.comp (Primrec.snd.comp X)
 have F := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp X))
 have J : Primrec (fun x : W => x.2) := Primrec.snd
 have Hcs := Primrec.list_cons.comp (int_ofNat_primrec.comp J) cs
 have Hm := Primrec.succ.comp M
 have Hd := Primrec.fst.comp C
 have Hr := renameReady_primrec.comp M F
 have Us := Primrec.fst.comp (Primrec.snd.comp C)
 have E := (Primrec.const (1:ℤ)).pair ((Primrec.const (2:ℕ)).pair M)
 have HA := Primrec.list_append.comp (onlyCenter_primrec.comp Us)
   (Primrec.list_cons.comp E (Primrec.const []))
 exact (someCode_primrec.comp (hP.comp (N.pair (Hcs.pair (Hm.pair (Hd.pair (Hr.pair HA))))))).to₂
theorem rawCandidate_primrec {P : RawPower} (hP : Primrec (callPower P)) :
   Primrec₂ (rawCandidate P) := by
 have Ds : Primrec (fun q : CandLeafCtx => q.2.1.1) :=
   Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
 have Ms : Primrec (fun q : CandLeafCtx => q.1.2.2.2) :=
   Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
 have hn : Primrec (fun q : CandLeafCtx => rawAny (List.range (q.2.1.1*q.1.2.2.2+1))
     (rawCandLeaf P q)) :=
   rawAny_primrec (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp Ds Ms)))
     (rawCandLeaf_primrec hP)
 have md : Primrec (fun q : CandCtx×CTemplate => RadixCuts.masks q.2.2.2) :=
   rawMasks_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have hb : Primrec₂ (fun (q : CandCtx×CTemplate) (cs : List ℤ) =>
     rawAny (List.range (q.2.1*q.1.2.2.2+1)) (rawCandLeaf P (q.1,q.2,cs))) :=
   (hn.comp ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair
     Primrec.snd))).to₂
 exact (rawAny_primrec md hb).to₂
theorem rawProjectWith_primrec {P : RawPower} (hP : Primrec (callPower P)) :
   Primrec (fun z : ℕ×ℕ×ℕ => rawProjectWith P z.1 z.2.1 z.2.2) := by
 have hn : Primrec (fun z : ℕ×ℕ×ℕ => z.1) := Primrec.fst
 have hm : Primrec (fun z : ℕ×ℕ×ℕ => z.2.1) := Primrec.fst.comp Primrec.snd
 have hf : Primrec (fun z : ℕ×ℕ×ℕ => z.2.2) := Primrec.snd.comp Primrec.snd
 have q := hn.pair (hm.pair (hf.pair (rawModulus_primrec.comp hf)))
 exact rawAny_primrec (rawTemplates_primrec.comp hn hf)
   ((rawCandidate_primrec hP).comp (q.comp Primrec.fst) Primrec.snd).to₂
theorem rawCandidate_correct {P : RawPower}
   (hP : ∀ {n m : ℕ} (cs : List ℤ) (F : Ready (n+1) m) (d : ℕ+) (A : Affine n m),
     P n cs m d (ready F) (affine A) = ready (powerBranch cs F d A))
   (F : Ready (n+1) m) (M : ℕ+) (C : Template n) :
   rawCandidate P (n,m,ready F,M) (encodeTemplate C) = ready (candidate F M C) := by
 simp only [rawCandidate,candidate,encodeTemplate,←rawAny_ready]
 apply rawAny_congr
 intro cs hcs
 apply rawAny_congr
 intro j hj
 let A : Affine n (m+1) := Affine.centerForm C.center ++ [(1,.int (Fin.last m))]
 have ha : affine A = onlyCenter (affine C.center) ++ [(1,(2,m))] := by
   change affine (Affine.centerForm (k:=m+1) C.center ++ [(1,.int (Fin.last m))]) = _
   rw [affine_append,←onlyCenter_affine C.center (m+1)] <;> rfl
 have hw := hP ((j:ℤ)::cs) (F.renameInt Fin.castSucc) C.d A
 rw [ha] at hw
 simp only [rawCandLeaf,encodeTemplate,renameReady_correct,ready,Int.ofNat_eq_natCast]
 with_unfolding_all exact congrArg someCode hw
theorem rawProjectWith_correct {P : RawPower}
   (hP : ∀ {n m : ℕ} (cs : List ℤ) (F : Ready (n+1) m) (d : ℕ+) (A : Affine n m),
     P n cs m d (ready F) (affine A) = ready (powerBranch cs F d A))
   (F : Ready (n+1) m) :
   rawProjectWith P n m (ready F) = ready F.project := by
 rw [rawProjectWith,Ready.project,rawTemplates_ready,rawModulus_ready,rawAny_map,←rawAny_ready]
 exact rawAny_congr _ (fun C _ => rawCandidate_correct hP F F.modulus C)
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551.MixedTerm RadixElim
set_option maxHeartbeats 220000 in
def rawGuard (n d f : ℕ) (A : CAffine) : ℕ :=
 conjCode (dvdCode d A) (rawSub (n,d,A) f)
set_option maxHeartbeats 220000 in
def rawNonpos (m : ℕ) : ℕ := negCode (ltCode [(-1,(2,m))])
set_option maxHeartbeats 220000 in
def rawWrap (m f : ℕ) : ℕ := someCode (conjCode (rawNonpos m) f)
set_option maxHeartbeats 220000 in
def rawPower (n : ℕ) : List ℤ → ℕ → ℕ → ℕ → CAffine → ℕ
 | [],_,d,f,A => rawGuard n d f A
 | c::cs,m,d,f,A => rawWrap m
     (rawPower n cs (m+1) d (renameReady m f) ((c,(3,m))::A))
set_option maxHeartbeats 220000 in
theorem rawPower_correct {n m : ℕ} (cs : List ℤ) (F : Ready (n+1) m) (d : ℕ+) (A : Affine n m) :
   rawPower n cs m d (ready F) (affine A) = ready (powerBranch cs F d A) := by
 induction cs generalizing m with
 | nil => simp [rawPower,rawGuard,powerBranch,RadixElim.guard,ready,rawSub_correct]
 | cons c cs ih =>
   let A' : Affine n (m+1) := (c,.power (Fin.last m)) :: A.renameInt Fin.castSucc
   have ha : affine A' = (c,(3,m))::affine A := by
     change (c,(3,m)) :: affine (A.renameInt Fin.castSucc) = _
     rw [affine_weaken]
   have hw := ih (F.renameInt Fin.castSucc) A'
   rw [ha,←renameReady_correct F] at hw
   have hr : powerBranch (c::cs) F d A =
       .some (.conj (.neg (.lt ([(-1,.int (Fin.last m))] : Affine n (m+1))))
         (powerBranch cs (F.renameInt Fin.castSucc) d A')) := by
     rw [powerBranch]
     rfl
   rw [rawPower,hw,hr]
   simp [rawWrap,rawNonpos,ready,affine,leaf]
set_option maxHeartbeats 220000 in
abbrev GuardArgs := ℕ × ℕ × ℕ × CAffine
set_option maxHeartbeats 220000 in
theorem rawGuard_PR : Primrec (fun w : GuardArgs => rawGuard w.1 w.2.1 w.2.2.1 w.2.2.2) := by
 have N : Primrec (fun w : GuardArgs => w.1) := Primrec.fst
 have D : Primrec (fun w : GuardArgs => w.2.1) := Primrec.fst.comp Primrec.snd
 have F : Primrec (fun w : GuardArgs => w.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have A : Primrec (fun w : GuardArgs => w.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 exact conjCode_primrec.comp (dvdCode_primrec.comp D A) (rawSub_primrec.comp (N.pair (D.pair A)) F)
set_option maxHeartbeats 220000 in
theorem rawNonpos_PR : Primrec rawNonpos :=
 negCode_primrec.comp (ltCode_primrec.comp (Primrec.list_cons.comp
   ((Primrec.const (-1:ℤ)).pair ((Primrec.const (2:ℕ)).pair Primrec.id))
   (Primrec.const [])))
set_option maxHeartbeats 220000 in
theorem rawWrap_PR : Primrec₂ rawWrap :=
 (someCode_primrec.comp (conjCode_primrec.comp (rawNonpos_PR.comp Primrec.fst) Primrec.snd)).to₂
set_option maxHeartbeats 220000 in
abbrev PowerState := ℕ × ℕ × CAffine × List ℕ
set_option maxHeartbeats 220000 in
def powerAdvance (s : PowerState) (c : ℤ) : PowerState :=
 (s.1+1,renameReady s.1 s.2.1,(c,(3,s.1))::s.2.2.1,s.1::s.2.2.2)
set_option maxHeartbeats 220000 in
def guardFold (L : List ℕ) (f : ℕ) : ℕ := L.foldl (fun a m => rawWrap m a) f
set_option maxHeartbeats 220000 in
theorem guardFold_PR : Primrec₂ guardFold := by
 unfold guardFold
 have step : Primrec₂ (fun (_ : List ℕ × ℕ) (v : ℕ × ℕ) => rawWrap v.2 v.1) :=
   (rawWrap_PR.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
 exact (Primrec.list_foldl Primrec.fst Primrec.snd step).to₂
set_option maxHeartbeats 220000 in
abbrev FinishArgs := ℕ × ℕ × PowerState
set_option maxHeartbeats 220000 in
abbrev PackedGuard := GuardArgs × List ℕ
set_option maxHeartbeats 220000 in
def guardInput (w : FinishArgs) : GuardArgs :=
 (w.1,w.2.1,w.2.2.2.1,w.2.2.2.2.1)
set_option maxHeartbeats 220000 in
def stackInput (w : FinishArgs) : List ℕ := w.2.2.2.2.2
set_option maxHeartbeats 220000 in
def packedGuard (w : PackedGuard) : ℕ :=
 guardFold w.2 (rawGuard w.1.1 w.1.2.1 w.1.2.2.1 w.1.2.2.2)
set_option maxHeartbeats 220000 in
def powerFinishU (w : FinishArgs) : ℕ := packedGuard (guardInput w,stackInput w)
set_option maxHeartbeats 220000 in
def powerFinish (n d : ℕ) (s : PowerState) : ℕ := powerFinishU (n,d,s)
set_option maxHeartbeats 220000 in
theorem powerFold (n d : ℕ) (cs : List ℤ) (s : PowerState) :
   powerFinish n d (cs.foldl powerAdvance s) =
     s.2.2.2.foldl (fun f m => rawWrap m f) (rawPower n cs s.1 d s.2.1 s.2.2.1) := by
 induction cs generalizing s with
 | nil => rfl
 | cons a cs ih =>
   rw [List.foldl_cons,ih]
   rfl
set_option maxHeartbeats 220000 in
theorem powerAdvance_PR : Primrec₂ powerAdvance := by
 let W := PowerState × ℤ
 have S : Primrec (fun w : W => w.1) := Primrec.fst
 have M := Primrec.fst.comp S
 have F := Primrec.fst.comp (Primrec.snd.comp S)
 have A := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp S))
 have L := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp S))
 have C : Primrec (fun w : W => w.2) := Primrec.snd
 have B := Primrec.list_cons.comp (C.pair ((Primrec.const (3:ℕ)).pair M)) A
 exact ((Primrec.succ.comp M).pair ((renameReady_primrec.comp M F).pair
   (B.pair (Primrec.list_cons.comp M L)))).to₂
set_option maxHeartbeats 220000 in
theorem guardInput_PR : Primrec guardInput := by
 have N : Primrec (fun w : FinishArgs => w.1) := Primrec.fst
 have D : Primrec (fun w : FinishArgs => w.2.1) := Primrec.fst.comp Primrec.snd
 have S : Primrec (fun w : FinishArgs => w.2.2) := Primrec.snd.comp Primrec.snd
 have F : Primrec (fun w : FinishArgs => w.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp S)
 have A : Primrec (fun w : FinishArgs => w.2.2.2.2.1) :=
   Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp S))
 exact N.pair (D.pair (F.pair A))
set_option maxHeartbeats 220000 in
theorem stackInput_PR : Primrec stackInput := by
 have S : Primrec (fun w : FinishArgs => w.2.2) := Primrec.snd.comp Primrec.snd
 exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp S))
set_option maxHeartbeats 220000 in
theorem packedGuard_PR : Primrec packedGuard := by
 have fstR : Primrec (fun w : PackedGuard => w.1) := Primrec.fst
 have g := Primrec.comp rawGuard_PR fstR
 have q : Primrec (fun w : PackedGuard => w.2) := Primrec.snd
 have h := Primrec₂.comp guardFold_PR q g
 exact h
set_option maxHeartbeats 220000 in
theorem powerFinishU_PR : Primrec powerFinishU := by
 have h := Primrec.comp packedGuard_PR (guardInput_PR.pair stackInput_PR)
 exact h
set_option maxHeartbeats 220000 in
def advanceFold (L : List ℤ) (s : PowerState) : PowerState := L.foldl powerAdvance s
set_option maxHeartbeats 220000 in
theorem advanceFold_PR : Primrec₂ advanceFold := by
 unfold advanceFold
 have step : Primrec₂ (fun (_ : List ℤ × PowerState) (v : PowerState × ℤ) => powerAdvance v.1 v.2) :=
   (powerAdvance_PR.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
 exact (Primrec.list_foldl Primrec.fst Primrec.snd step).to₂
set_option maxHeartbeats 220000 in
abbrev RPInput := ℕ × List ℤ × ℕ × ℕ × ℕ × CAffine
set_option maxHeartbeats 220000 in
def initPower (x : RPInput) : PowerState :=
 (x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,[])
set_option maxHeartbeats 220000 in
def iterPowerArgs (x : RPInput) : FinishArgs :=
 (x.1,x.2.2.2.1,advanceFold x.2.1 (initPower x))
set_option maxHeartbeats 220000 in
def rawPowerIter (x : RPInput) : ℕ := powerFinishU (iterPowerArgs x)
set_option maxHeartbeats 220000 in
theorem initPower_PR : Primrec initPower := by
 have Rs : Primrec (fun x : RPInput => x.2.2) := Primrec.snd.comp Primrec.snd
 have M : Primrec (fun x : RPInput => x.2.2.1) := Primrec.fst.comp Rs
 have F : Primrec (fun x : RPInput => x.2.2.2.2.1) :=
   Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Rs))
 have A : Primrec (fun x : RPInput => x.2.2.2.2.2) :=
   Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Rs))
 exact M.pair (F.pair (A.pair (Primrec.const ([] : List ℕ))))
set_option maxHeartbeats 220000 in
theorem iterPowerArgs_PR : Primrec iterPowerArgs := by
 have N : Primrec (fun x : RPInput => x.1) := Primrec.fst
 have Rs : Primrec (fun x : RPInput => x.2.2) := Primrec.snd.comp Primrec.snd
 have L : Primrec (fun x : RPInput => x.2.1) := Primrec.fst.comp Primrec.snd
 have D : Primrec (fun x : RPInput => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Rs)
 have A := Primrec₂.comp advanceFold_PR L initPower_PR
 have H := N.pair (D.pair A)
 exact H
set_option maxHeartbeats 220000 in
theorem rawPowerIter_PR : Primrec rawPowerIter := by
 have h := Primrec.comp powerFinishU_PR iterPowerArgs_PR
 exact h
set_option maxHeartbeats 220000 in
theorem rawPower_primrec : Primrec (fun x : RPInput =>
   rawPower x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
 refine rawPowerIter_PR.of_eq ?_
 intro w
 change powerFinish w.1 w.2.2.2.1 (w.2.1.foldl powerAdvance (initPower w)) = _
 rw [powerFold]
 rfl
end RadixRaw
namespace RadixElim
def dropP (p a : ℕ) : ℕ := if a%p=0 then a/p else a
def stripIter (p a : ℕ) (k : ℕ) : ℕ := (dropP p)^[k] a
theorem dropP_primrec : Primrec₂ dropP := by
 unfold dropP
 exact (Primrec.ite
   (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0))
   (Primrec.nat_div.comp Primrec.snd Primrec.fst) Primrec.snd).to₂
theorem stripIter_primrec : Primrec (fun t : (ℕ×ℕ)×ℕ => stripIter t.1.1 t.1.2 t.2) := by
 exact Primrec.nat_iterate Primrec.snd (Primrec.snd.comp Primrec.fst)
   (dropP_primrec.comp (Primrec.fst.comp <| Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
private theorem strip_fixed (p a k : ℕ) (h : dropP p a = a) :
   stripIter p a k = a :=
 Function.iterate_fixed h k
theorem stripIter_ordCompl (p : ℕ) (hp : p.Prime) (a k : ℕ) (h : a ≤ k) :
   stripIter p a k = ordCompl[p] a := by
 induction k generalizing a with
 | zero =>
   have ha : a=0 := by omega
   subst a
   simp [stripIter]
 | succ k ih =>
   by_cases hD : p ∣ a
   · have hd : dropP p a = a/p := if_pos (Nat.mod_eq_zero_of_dvd hD)
     by_cases ha : a=0
     · subst a
       rw [strip_fixed p 0 (k+1) (by simp [dropP])]
       simp
     have hlt : a/p < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) hp.one_lt
     rw [stripIter, Function.iterate_succ_apply,hd]
     change stripIter p (a/p) k = ordCompl[p] a
     rw [ih _ (by omega),Nat.ordCompl_div_of_dvd hp hD]
   · rw [strip_fixed p a (k+1) (if_neg (fun hh => hD (Nat.dvd_of_mod_eq_zero hh)))]
     exact ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd a hp).mpr (Or.inr hD)).symm
theorem ordCompl_primrec (p : ℕ) (hp : p.Prime) :
   Primrec (fun a : ℕ => ordCompl[p] a) := by
 refine (stripIter_primrec.comp ((Primrec.const p).pair Primrec.id |>.pair Primrec.id)).of_eq ?_
 intro a
 exact stripIter_ordCompl p hp a a le_rfl
end RadixElim
namespace RadixElim.RawLower
open RadixCompiler
abbrev PowerList := List (ℕ × ℕ)
def encodePowers (L : List (ℤ × Term)) : PowerList :=
 L.map (fun ⟨c,e⟩ => (Encodable.encode c,e.code))
def lit (c : ℕ) := Nat.pair 1 c
def add (a b : ℕ) := Nat.pair 3 (Nat.pair a b)
def scale (c a : ℕ) := Nat.pair 4 (Nat.pair c a)
def pw (a : ℕ) := Nat.pair 5 a
def ifNN (a b c : ℕ) := Nat.pair 6 (Nat.pair a (Nat.pair b c))
def eq (a b : ℕ) := Nat.pair 2 (Nat.pair a b)
def lt (a b : ℕ) := Nat.pair 3 (Nat.pair a b)
def dv (d a : ℕ) := Nat.pair 4 (Nat.pair d a)
def an (a b : ℕ) := Nat.pair 5 (Nat.pair a b)
def or (a b : ℕ) := Nat.pair 6 (Nat.pair a b)
def never : ℕ := Nat.pair 1 0
private theorem node₁ (t : ℕ) : Primrec (Nat.pair t) :=
 Primrec₂.natPair.comp (Primrec.const t) Primrec.id
private theorem node₂ (t : ℕ) : Primrec₂ (fun a b => Nat.pair t (Nat.pair a b)) :=
 (node₁ t).comp₂ Primrec₂.natPair
private theorem litPR : Primrec lit := node₁ _
private theorem addPR : Primrec₂ add := node₂ _
private theorem scalePR : Primrec₂ scale := node₂ _
private theorem pwPR : Primrec pw := node₁ _
private theorem eqPR : Primrec₂ eq := node₂ _
private theorem ltPR : Primrec₂ lt := node₂ _
private theorem dvPR : Primrec₂ dv := node₂ _
private theorem anPR : Primrec₂ an := node₂ _
private theorem orPR : Primrec₂ or := node₂ _
private theorem ifNNPR : Primrec (fun d : ℕ×(ℕ×ℕ) => ifNN d.1 d.2.1 d.2.2) :=
 (node₂ 6).comp Primrec.fst (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
   (Primrec.snd.comp Primrec.snd))
def diffCode (a b : ℕ) : ℕ :=
 if b ≤ a then 2*(a-b) else 2*(b-a)-1
@[simp] theorem diffCode_spec (a b : ℕ) : diffCode a b = Encodable.encode ((a:ℤ)-(b:ℤ)) := by
 by_cases h : b≤a
 · rw [diffCode,if_pos h,←Int.ofNat_sub h]
   rfl
 · rw [diffCode,if_neg h]
   have hi : (a:ℤ)-(b:ℤ) = Int.negSucc (b-a-1) := by omega
   rw [hi]
   change 2*(b-a)-1 = 2*(b-a-1)+1
   omega
theorem diffCode_PR : Primrec₂ diffCode := by
 exact (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
   (Primrec.nat_double.comp Primrec.nat_sub)
   (Primrec.nat_sub.comp (Primrec.nat_double.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst))
     (Primrec.const 1))).to₂
def absCode (c : ℕ) : ℕ := (c+1)/2
@[simp] theorem encode_abs (c : ℤ) : absCode (Encodable.encode c) = c.natAbs := by
 cases c with
 | ofNat a =>
   change (2*a+1)/2=a
   omega
 | negSucc a =>
   change (2*a+1+1)/2=a+1
   omega
private theorem absCode_PR : Primrec absCode :=
 Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)
def budget (A : PowerList) : ℕ :=
 A.foldr (fun a s => absCode a.1+s) 0
@[simp] theorem budget_code (L : List (ℤ × Term)) :
   budget (encodePowers L) = allBudget L := by
 induction L with
 | nil => rfl
 | cons a L ih =>
   simpa [budget,encodePowers,allBudget] using congrArg (a.1.natAbs + ·) ih
private theorem budget_PR : Primrec budget :=
 Primrec.list_foldr Primrec.id (Primrec.const 0)
   ((Primrec.nat_add.comp (absCode_PR.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
     (Primrec.snd.comp Primrec.snd)).to₂)
def sum (L : List ℕ) : ℕ := L.foldr add (lit 0)
@[simp] theorem sum_code (L : List Term) :
   sum (L.map Term.code) = (sumTerm L).code := by
 induction L with
 | nil => rfl
 | cons a L ih =>
   change add a.code (sum (L.map Term.code)) = add a.code (sumTerm L).code
   rw [ih]
private theorem sum_PR : Primrec sum :=
 Primrec.list_foldr Primrec.id (Primrec.const (lit 0)) ((addPR.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)
def wholeC (L : PowerList) : ℕ :=
 sum (L.map (fun a => ifNN a.2 (scale a.1 (pw a.2)) (lit 0)))
def shiftC (L : PowerList) : ℕ :=
 sum (L.map (fun a => ifNN a.2 (lit 0) (scale 1 a.2)))
def tailC (L : PowerList) (s : ℕ) : ℕ :=
 sum (L.map (fun a => ifNN a.2 (lit 0) (scale a.1 (pw (add s a.2)))))
def trialC (L : PowerList) (r : ℕ) : ℕ :=
 add (scale r (pw (shiftC L))) (tailC L (shiftC L))
theorem whole_code (L : List (ℤ × Term)) : wholeC (encodePowers L) = (whole L).code := by
 unfold wholeC encodePowers whole
 rw [←sum_code,List.map_map,List.map_map]
 rfl
theorem shift_code (L : List (ℤ × Term)) : shiftC (encodePowers L) = (shift L).code := by
 unfold shiftC encodePowers shift
 rw [←sum_code,List.map_map,List.map_map]
 rfl
theorem tail_code (L : List (ℤ × Term)) (s : Term) :
   tailC (encodePowers L) s.code = (shiftedTail L s).code := by
 unfold tailC encodePowers shiftedTail
 rw [←sum_code,List.map_map,List.map_map]
 rfl
theorem trial_code (L : List (ℤ × Term)) (r : ℤ) :
   trialC (encodePowers L) (Encodable.encode r) = (trial L r).code := by
 rw [trialC,trial,shift_code,tail_code]
 rfl
private theorem whole_PR : Primrec wholeC := by
 refine sum_PR.comp (Primrec.list_map Primrec.id ?_)
 exact (ifNNPR.comp ((Primrec.snd.comp Primrec.snd).pair
   ((scalePR.comp (Primrec.fst.comp Primrec.snd) (pwPR.comp (Primrec.snd.comp Primrec.snd))).pair
     (Primrec.const (lit 0))))).to₂
private theorem shift_PR : Primrec shiftC := by
 refine sum_PR.comp (Primrec.list_map Primrec.id ?_)
 exact (ifNNPR.comp ((Primrec.snd.comp Primrec.snd).pair ((Primrec.const (lit 0)).pair
   (scalePR.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd))))).to₂
private theorem tail_PR : Primrec₂ tailC := by
 have pr : Primrec (fun x : PowerList×ℕ => tailC x.1 x.2) := by
   refine sum_PR.comp (Primrec.list_map Primrec.fst ?_)
   exact (ifNNPR.comp ((Primrec.snd.comp Primrec.snd).pair ((Primrec.const (lit 0)).pair
     (scalePR.comp (Primrec.fst.comp Primrec.snd) (pwPR.comp
       (addPR.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))))).to₂
 exact pr.to₂
private theorem trial_PR : Primrec₂ trialC :=
 addPR.comp₂ (scalePR.comp₂ Primrec₂.right (pwPR.comp₂ (shift_PR.comp₂ Primrec₂.left)))
   (tail_PR.comp₂ Primrec₂.left (shift_PR.comp₂ Primrec₂.left))
def lowerOrderC (strict : Bool) (a : ℕ) (L : PowerList) : ℕ :=
 let z := add a (wholeC L)
 let B := budget L
 let compare := if strict then lt else eq
 let rem := (List.range (2*B+1)).foldr (fun i t =>
   let r := diffCode i B
   or (an (eq z (lit r)) (compare (trialC L r) (lit 0))) t) never
 if strict then or (lt z (lit (diffCode 0 B))) rem else rem
def lowerDvdC (p d : ℕ) (a : ℕ) (L : PowerList) : ℕ :=
 let z := add a (wholeC L)
 let q := ordCompl[p] d
 (List.range q).foldr (fun i t =>
   let r := diffCode i 0
   or (an (dv q (add z (lit (diffCode 0 i)))) (dv q (trialC L r))) t) never
private theorem emitAny (L : List ℤ) (f : ℤ → Test) :
   (RadixCompiler.any L f).code = L.foldr (fun r t => or (f r).code t) never := by
 induction L with
 | nil => rfl
 | cons h L ih =>
   change or (f h).code (RadixCompiler.any L f).code = or (f h).code _
   rw [ih]
theorem ord_eq (a : Term) (L : List (ℤ×Term)) :
   lowerOrderC false a.code (encodePowers L) = (lowerEq a L).code := by
 unfold lowerOrderC lowerEq offsets rangeInt
 simp only [Bool.false_eq_true,ite_false,budget_code,whole_code,emitAny,List.foldr_map]
 congr 1
 funext i t
 rw [diffCode_spec,trial_code]
 simp only [sub_eq_neg_add]
 rfl
theorem ord_lt (a : Term) (L : List (ℤ×Term)) :
   lowerOrderC true a.code (encodePowers L) = (lowerLt a L).code := by
 unfold lowerOrderC lowerLt offsets rangeInt
 simp only [ite_true,budget_code,whole_code,emitAny,List.foldr_map,Test.code]
 apply congrArg₂ or
 · have hzero : diffCode 0 (allBudget L) = Encodable.encode (-(allBudget L : ℤ)) := by
     simpa using diffCode_spec 0 (allBudget L)
   rw [hzero] <;> rfl
 · congr 1
   funext i t
   rw [diffCode_spec,trial_code]
   simp only [sub_eq_neg_add]
   rfl
theorem dvd_code (p d : ℕ) (a : Term) (L : List (ℤ×Term)) :
   lowerDvdC p d a.code (encodePowers L) = (lowerDvd p d a L).code := by
 unfold lowerDvdC lowerDvd rangeInt
 simp only [emitAny,List.foldr_map,whole_code,diffCode_spec,Int.natCast_zero,Int.sub_zero,
   Int.zero_add,Int.zero_sub]
 congr 1
 funext i t
 rw [trial_code]
 rfl
private theorem foldAny_PR {α : Type*} [Primcodable α] {b : α→ℕ} {f : α→ℕ→ℕ}
   (hb : Primrec b) (hf : Primrec₂ f) :
   Primrec (fun x => (List.range (b x)).foldr (fun i t => or (f x i) t) never) :=
 Primrec.list_foldr (Primrec.list_range.comp hb) (Primrec.const never)
   ((orPR.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂)
private theorem orderRest_PR {compare : ℕ→ℕ→ℕ} (hcmp : Primrec₂ compare) :
   Primrec (fun x : ℕ×PowerList =>
     (List.range (2*budget x.2+1)).foldr (fun i t =>
       let z := add x.1 (wholeC x.2)
       let r := diffCode i (budget x.2)
       or (an (eq z (lit r)) (compare (trialC x.2 r) (lit 0))) t) never) := by
 apply foldAny_PR
 · exact (Primrec.succ.comp (Primrec.nat_double.comp (budget_PR.comp Primrec.snd)))
 · let y : (ℕ×PowerList)×ℕ→ℕ := fun x => diffCode x.2 (budget x.1.2)
   have hy : Primrec y :=
     diffCode_PR.comp Primrec.snd (budget_PR.comp (Primrec.snd.comp Primrec.fst))
   have hz : Primrec (fun x : (ℕ×PowerList)×ℕ => add x.1.1 (wholeC x.1.2)) :=
     addPR.comp (Primrec.fst.comp Primrec.fst) (whole_PR.comp (Primrec.snd.comp Primrec.fst))
   exact (anPR.comp (eqPR.comp hz (litPR.comp hy))
     (hcmp.comp (trial_PR.comp (Primrec.snd.comp Primrec.fst) hy) (Primrec.const (lit 0)))).to₂
theorem lowerEq_PR : Primrec₂ (lowerOrderC false) := by
 exact (orderRest_PR eqPR).to₂
theorem lowerLt_PR : Primrec₂ (lowerOrderC true) := by
 have hz : Primrec (fun x : ℕ×PowerList => add x.1 (wholeC x.2)) :=
   addPR.comp Primrec.fst (whole_PR.comp Primrec.snd)
 have hn : Primrec (fun x : ℕ×PowerList => lit (diffCode 0 (budget x.2))) :=
   litPR.comp (diffCode_PR.comp (Primrec.const 0) (budget_PR.comp Primrec.snd))
 exact (orPR.comp (ltPR.comp hz hn) (orderRest_PR ltPR)).to₂
theorem lowerDvd_PR (p : ℕ) (hp : p.Prime) :
   Primrec (fun x : ℕ×(ℕ×PowerList) => lowerDvdC p x.1 x.2.1 x.2.2) := by
 let Q := RadixElim.ordCompl_primrec p hp
 unfold lowerDvdC
 apply foldAny_PR
 · exact Q.comp Primrec.fst
 · have hq : Primrec (fun x : (ℕ×(ℕ×PowerList))×ℕ => ordCompl[p] x.1.1) :=
     Q.comp (Primrec.fst.comp Primrec.fst)
   have hA : Primrec (fun x : (ℕ×(ℕ×PowerList))×ℕ => x.1.2.2) :=
     Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
   have hz : Primrec (fun x : (ℕ×(ℕ×PowerList))×ℕ => add x.1.2.1 (wholeC x.1.2.2)) :=
     addPR.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (whole_PR.comp hA)
   have hr : Primrec (fun x : (ℕ×(ℕ×PowerList))×ℕ => diffCode x.2 0) :=
     diffCode_PR.comp Primrec.snd (Primrec.const 0)
   have hn : Primrec (fun x : (ℕ×(ℕ×PowerList))×ℕ => diffCode 0 x.2) :=
     diffCode_PR.comp (Primrec.const 0) Primrec.snd
   exact (anPR.comp (dvPR.comp hq (addPR.comp hz (litPR.comp hn)))
     (dvPR.comp hq (trial_PR.comp hA hr))).to₂
end RadixElim.RawLower
namespace RadixElim.RawLower
open OMA.S_mo_106551.MixedTerm RadixRaw RadixCompiler
def integralC : CAffine → ℕ
 | [] => lit 0
 | (c,(tag,i))::A =>
   if tag=0 then add (lit (Encodable.encode c)) (integralC A)
   else if tag=2 then add (scale (Encodable.encode c) (Nat.pair 2 i)) (integralC A)
   else integralC A
def powersC : CAffine → PowerList
 | [] => []
 | (c,(tag,i))::A =>
   if tag=3 then (Encodable.encode c,Nat.pair 2 i)::powersC A else powersC A
theorem integralC_correct (A : Affine 0 m) :
   integralC (RadixRaw.affine A) = (intPart A).code := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c,l⟩
   cases l with
   | loc i => exact i.elim0
   | int i =>
     change add (scale (Encodable.encode c) (Nat.pair 2 i.val)) (integralC (RadixRaw.affine A)) =
       add (scale (Encodable.encode c) (Nat.pair 2 i.val)) (intPart A).code
     rw [ih]
   | power i => exact ih
   | one =>
     change add (lit (Encodable.encode c)) (integralC (RadixRaw.affine A)) =
       add (lit (Encodable.encode c)) (intPart A).code
     rw [ih]
theorem powersC_correct (A : Affine 0 m) :
   powersC (RadixRaw.affine A) = encodePowers (powPart A) := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c,l⟩
   cases l with
   | loc i => exact i.elim0
   | int i => simpa [RadixRaw.affine,RadixRaw.leaf,powersC,powPart] using ih
   | power i =>
     change (Encodable.encode c,Nat.pair 2 i.val)::powersC (RadixRaw.affine A) =
       (Encodable.encode c,Nat.pair 2 i.val)::encodePowers (powPart A)
     rw [ih]
   | one => simpa [RadixRaw.affine,RadixRaw.leaf,powersC,powPart] using ih
private def integralFold (u : ℤ × CLeaf) (r : ℕ) : ℕ :=
 if u.2.1=0 then add (lit (Encodable.encode u.1)) r
 else if u.2.1=2 then add (scale (Encodable.encode u.1) (Nat.pair 2 u.2.2)) r
 else r
private def powersFold (u : ℤ × CLeaf) (r : PowerList) : PowerList :=
 if u.2.1=3 then (Encodable.encode u.1,Nat.pair 2 u.2.2)::r else r
theorem integralC_PR : Primrec integralC := by
 have hc := Primrec.encode.comp (Primrec.fst.comp (@Primrec.fst (ℤ×CLeaf) ℕ _ _))
 have ht := Primrec.fst.comp (Primrec.snd.comp (@Primrec.fst (ℤ×CLeaf) ℕ _ _))
 have hi := Primrec.snd.comp (Primrec.snd.comp (@Primrec.fst (ℤ×CLeaf) ℕ _ _))
 have hv := Primrec₂.natPair.comp (Primrec.const 2) hi
 have hl := Primrec₂.natPair.comp (Primrec.const 1) hc
 have hs := Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp hc hv)
 have plus {f : (ℤ×CLeaf)×ℕ → ℕ} (hf : Primrec f) :
     Primrec (fun u => add (f u) u.2) :=
   Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp hf Primrec.snd)
 have hstep : Primrec₂ integralFold :=
   (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (plus hl)
     (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (plus hs) Primrec.snd)).to₂
 refine (Primrec.list_foldr Primrec.id (Primrec.const (lit 0)) ((hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).of_eq ?_
 intro X
 induction X with
 | nil => rfl
 | cons u A ih =>
   rcases u with ⟨c,t,i⟩
   change List.foldr integralFold (lit 0) ((c,t,i)::A) = _
   change List.foldr integralFold (lit 0) A = _ at ih
   rw [List.foldr_cons,ih]
   rfl
theorem powersC_PR : Primrec powersC := by
 have hc := Primrec.encode.comp (Primrec.fst.comp (@Primrec.fst (ℤ×CLeaf) PowerList _ _))
 have ht := Primrec.fst.comp (Primrec.snd.comp (@Primrec.fst (ℤ×CLeaf) PowerList _ _))
 have hi := Primrec.snd.comp (Primrec.snd.comp (@Primrec.fst (ℤ×CLeaf) PowerList _ _))
 have hv := Primrec₂.natPair.comp (Primrec.const 2) hi
 have hstep : Primrec₂ powersFold :=
   (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3))
     (Primrec.list_cons.comp (hc.pair hv) Primrec.snd) Primrec.snd).to₂
 refine (Primrec.list_foldr Primrec.id (Primrec.const ([]:PowerList))
   ((hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).of_eq ?_
 intro X
 induction X with
 | nil => rfl
 | cons u A ih =>
   rcases u with ⟨c,t,i⟩
   change List.foldr powersFold [] ((c,t,i)::A) = _
   change List.foldr powersFold [] A = _ at ih
   rw [List.foldr_cons,ih]
   rfl
theorem affineEq_PR : Primrec (fun A => lowerOrderC false (integralC A) (powersC A)) :=
 lowerEq_PR.comp integralC_PR powersC_PR
theorem affineLt_PR : Primrec (fun A => lowerOrderC true (integralC A) (powersC A)) :=
 lowerLt_PR.comp integralC_PR powersC_PR
theorem affineDvd_PR (p : ℕ) (hp : p.Prime) :
   Primrec₂ (fun d A => lowerDvdC p d (integralC A) (powersC A)) :=
 ((lowerDvd_PR p hp).comp (Primrec.fst.pair
   ((integralC_PR.comp Primrec.snd).pair (powersC_PR.comp Primrec.snd)))).to₂
end RadixElim.RawLower
namespace RadixRaw
open RadixElim RadixElim.RawLower RadixCodeFold OMA.S_mo_106551
open OMA.S_mo_106551.MixedTerm
def affCode (A : Affine n m) : ℕ := Encodable.encode (affine A)
def readyCode : {n m : ℕ} → Ready n m → ℕ
 | _, _, .truth => Nat.pair 1 0
 | _, _, .falsity => Nat.pair 2 0
 | _, _, .eq A => Nat.pair 3 (affCode A)
 | _, _, .lt A => Nat.pair 4 (affCode A)
 | _, _, .dvd d A => Nat.pair 5 (Nat.pair d (affCode A))
 | _, _, .neg F => Nat.pair 6 (readyCode F)
 | _, _, .conj F G => Nat.pair 7 (Nat.pair (readyCode F) (readyCode G))
 | _, _, .disj F G => Nat.pair 8 (Nat.pair (readyCode F) (readyCode G))
 | _, _, .some F => Nat.pair 9 (readyCode F)
private def readAff (d : ℕ) : CAffine :=
 (Encodable.decode d : Option CAffine).getD []
private theorem readAff_PR : Primrec readAff :=
 Primrec.option_getD.comp (Primrec.decode (α:=CAffine)) (Primrec.const [])
private def nfalse : ℕ := Nat.pair 1 (Nat.pair 1 0)
def lowerStep (p : ℕ) (q : ℕ × List ℕ) : ℕ :=
 let (tag,x) := Nat.unpair q.1
 let k := Nat.unpair x
 if tag=1 then Nat.pair 2 nfalse
 else if tag=2 then nfalse
 else if tag=3 then Nat.pair 1 (lowerOrderC false (integralC (readAff x)) (powersC (readAff x)))
 else if tag=4 then Nat.pair 1 (lowerOrderC true (integralC (readAff x)) (powersC (readAff x)))
 else if tag=5 then Nat.pair 1 (lowerDvdC p k.1 (integralC (readAff k.2)) (powersC (readAff k.2)))
 else if tag=6 then Nat.pair 2 (q.2.getD x 0)
 else if tag=7 then Nat.pair 3 (Nat.pair (q.2.getD k.1 0) (q.2.getD k.2 0))
 else if tag=8 then Nat.pair 4 (Nat.pair (q.2.getD k.1 0) (q.2.getD k.2 0))
 else if tag=9 then Nat.pair 5 (q.2.getD x 0)
 else nfalse
def lowerReadyCode (p c : ℕ) : ℕ :=
 value lowerStep p c
theorem lowerStep_PR (p : ℕ) (hp : p.Prime) : Primrec (lowerStep p) := by
 let U := ℕ × List ℕ
 have hfull : Primrec (fun q : U => Nat.unpair q.1) := Primrec.unpair.comp Primrec.fst
 have htag := Primrec.fst.comp hfull
 have hx := Primrec.snd.comp hfull
 have hk := Primrec.unpair.comp hx
 have hk₁ := Primrec.fst.comp hk
 have hk₂ := Primrec.snd.comp hk
 have ha := readAff_PR.comp hx
 have ha₂ := readAff_PR.comp hk₂
 have names (n : ℕ) : PrimrecPred (fun q : U => (Nat.unpair q.1).1=n) :=
   Primrec.eq.comp htag (Primrec.const n)
 have node {f : U→ℕ} (n : ℕ) (hf : Primrec f) : Primrec (fun q => Nat.pair n (f q)) :=
   Primrec₂.natPair.comp (Primrec.const n) hf
 have eqP := node 1 (affineEq_PR.comp ha)
 have ltP := node 1 (affineLt_PR.comp ha)
 have dvdP := node 1 ((affineDvd_PR p hp).comp hk₁ ha₂)
 have child {f : U→ℕ} (hf : Primrec f) := (Primrec.list_getD 0).comp Primrec.snd hf
 have children := Primrec₂.natPair.comp (child hk₁) (child hk₂)
 exact Primrec.ite (names 1) (Primrec.const _) <|
   Primrec.ite (names 2) (Primrec.const _) <|
   Primrec.ite (names 3) eqP <|
   Primrec.ite (names 4) ltP <|
   Primrec.ite (names 5) dvdP <|
   Primrec.ite (names 6) (node 2 (child hx)) <|
   Primrec.ite (names 7) (node 3 children) <|
   Primrec.ite (names 8) (node 4 children) <|
   Primrec.ite (names 9) (node 5 (child hx)) (Primrec.const _)
theorem lowerReadyCode_PR (p : ℕ) (hp : p.Prime) : Primrec (lowerReadyCode p) := by
 have step : Primrec₂ (fun i (L : List ℕ) => L ++ [lowerStep p (i,L)]) :=
   (Primrec.list_concat.comp Primrec.snd (lowerStep_PR p hp)).to₂
 have ht : Primrec (table lowerStep p) := by
   refine (Primrec.nat_rec₁ ([] : List ℕ) step).of_eq ?_
   intro n
   induction n with
   | zero => rfl
   | succ n ih =>
     simp only [table,ih]
 exact (lowerStep_PR p hp).comp (Primrec.id.pair ht)
theorem lowerReadyCode_correct (p : ℕ) (F : Ready 0 m) :
   lowerReadyCode p (readyCode F) = (RadixElim.lower p F).code := by
 have hl (tag x : ℕ) (ht : 0<tag) : x < Nat.pair tag x :=
   right_lt_pair_of_pos tag x ht
 have hl₂ (tag x y : ℕ) (ht : 0<tag) :
     x < Nat.pair tag (Nat.pair x y) ∧ y < Nat.pair tag (Nat.pair x y) :=
   ⟨(Nat.left_le_pair x y).trans_lt (hl tag _ ht),(Nat.right_le_pair x y).trans_lt (hl tag _ ht)⟩
 induction F with
 | truth =>
   simp [lowerReadyCode,readyCode,value,lowerStep,RadixElim.lower,IntFormula.code,RadixCompiler.Test.code,nfalse]
 | falsity =>
   simp [lowerReadyCode,readyCode,value,lowerStep,RadixElim.lower,IntFormula.code,RadixCompiler.Test.code,nfalse]
 | eq A =>
   simp [lowerReadyCode,readyCode,value,lowerStep,affCode,readAff,integralC_correct,
     powersC_correct,ord_eq,RadixElim.lower,IntFormula.code]
 | lt A =>
   simp [lowerReadyCode,readyCode,value,lowerStep,affCode,readAff,integralC_correct,
     powersC_correct,ord_lt,RadixElim.lower,IntFormula.code]
 | dvd d A =>
   simp [lowerReadyCode,readyCode,value,lowerStep,affCode,readAff,integralC_correct,
     powersC_correct,dvd_code,RadixElim.lower,IntFormula.code]
 | neg F ih =>
   let c := Nat.pair 6 (readyCode F)
   have hw : lowerReadyCode p c = Nat.pair 2 ((table lowerStep p c).getD (readyCode F) 0) := by
     simp [lowerReadyCode,value,lowerStep,c]
   simp only [readyCode,RadixElim.lower,IntFormula.code]
   change lowerReadyCode p c = _
   rw [hw,lookup lowerStep p 0 (hl 6 _ (by decide))]
   change Nat.pair 2 (lowerReadyCode p (readyCode F)) = _
   rw [ih]
 | conj F G ihF ihG =>
   let c := Nat.pair 7 (Nat.pair (readyCode F) (readyCode G))
   have hw : lowerReadyCode p c = Nat.pair 3 (Nat.pair ((table lowerStep p c).getD (readyCode F) 0)
       ((table lowerStep p c).getD (readyCode G) 0)) := by
     simp [lowerReadyCode,value,lowerStep,c]
   have hh := hl₂ 7 (readyCode F) (readyCode G) (by decide)
   simp only [readyCode,RadixElim.lower,IntFormula.code]
   change lowerReadyCode p c = _
   rw [hw,lookup lowerStep p 0 hh.1,lookup lowerStep p 0 hh.2]
   change Nat.pair 3 (Nat.pair (lowerReadyCode p (readyCode F)) (lowerReadyCode p (readyCode G))) = _
   rw [ihF,ihG]
 | disj F G ihF ihG =>
   let c := Nat.pair 8 (Nat.pair (readyCode F) (readyCode G))
   have hw : lowerReadyCode p c = Nat.pair 4 (Nat.pair ((table lowerStep p c).getD (readyCode F) 0)
       ((table lowerStep p c).getD (readyCode G) 0)) := by
     simp [lowerReadyCode,value,lowerStep,c]
   have hh := hl₂ 8 (readyCode F) (readyCode G) (by decide)
   simp only [readyCode,RadixElim.lower,IntFormula.code]
   change lowerReadyCode p c = _
   rw [hw,lookup lowerStep p 0 hh.1,lookup lowerStep p 0 hh.2]
   change Nat.pair 4 (Nat.pair (lowerReadyCode p (readyCode F)) (lowerReadyCode p (readyCode G))) = _
   rw [ihF,ihG]
 | some F ih =>
   let c := Nat.pair 9 (readyCode F)
   have hw : lowerReadyCode p c = Nat.pair 5 ((table lowerStep p c).getD (readyCode F) 0) := by
     simp [lowerReadyCode,value,lowerStep,c]
   simp only [readyCode,RadixElim.lower,IntFormula.code]
   change lowerReadyCode p c = _
   rw [hw,lookup lowerStep p 0 (hl 9 _ (by decide))]
   change Nat.pair 5 (lowerReadyCode p (readyCode F)) = _
   rw [ih]
end RadixRaw
namespace RadixElim
open OMA.S_mo_106551
end RadixElim
namespace RadixRaw
open RadixElim OMA.S_mo_106551
theorem readyCode_eq_ready (F : Ready n m) : readyCode F = ready F := by
 induction F <;> simp [readyCode,ready,affCode,tag,bin,eqCode,ltCode,dvdCode,
   negCode,conjCode,disjCode,someCode, *]
def compileThrough (R : ℕ → ℕ → ℕ → ℕ) (p c : ℕ) : ℕ :=
 lowerReadyCode p (sourceRaw R 0 0 c)
theorem compileThrough_primrec (p : ℕ) (hp : p.Prime) (R : ℕ → ℕ → ℕ → ℕ)
   (hR : Primrec (fun x : ℕ×ℕ×ℕ => R x.1 x.2.1 x.2.2)) :
   Primrec (compileThrough R p) :=
 (lowerReadyCode_PR p hp).comp ((sourceRaw_primrec hR).comp
   ((Primrec.const 0).pair ((Primrec.const 0).pair Primrec.id)))
theorem compileThrough_correct (R : ℕ → ℕ → ℕ → ℕ)
   (hR : ∀ {n m : ℕ} (F : Ready (n+1) m), R n m (ready F) = ready F.project)
   (p : ℕ) (F : Formula 0) :
   compileThrough R p F.code = (RadixElim.compile p F).code := by
 rw [compileThrough,sourceRaw_correct hR,←readyCode_eq_ready,lowerReadyCode_correct] <;> rfl
end RadixRaw
namespace RadixRaw
open OMA.S_mo_106551 RadixElim
def rawProject : ℕ → ℕ → ℕ → ℕ := rawProjectWith rawPower
theorem rawProject_primrec :
   Primrec (fun x : ℕ×ℕ×ℕ => rawProject x.1 x.2.1 x.2.2) :=
 rawProjectWith_primrec (P:=rawPower) rawPower_primrec
theorem rawProject_correct (F : Ready (n+1) m) :
   rawProject n m (ready F) = ready F.project :=
 rawProjectWith_correct (P:=rawPower) rawPower_correct F
def compileExact (p c : ℕ) : ℕ := compileThrough rawProject p c
theorem compileExact_primrec (p : ℕ) (hp : p.Prime) : Primrec (compileExact p) :=
 compileThrough_primrec p hp rawProject rawProject_primrec
theorem compileExact_correct (p : ℕ) (F : Formula 0) :
   compileExact p F.code = (RadixElim.compile p F).code :=
 compileThrough_correct rawProject rawProject_correct p F
end RadixRaw
section
namespace LTS.NatFlatAux
open RadixElim.Flat
def liftName {a b : ℕ} (f : Fin a → Fin b) : Fin (a+1) → Fin (b+1) :=
 Fin.lastCases (Fin.last b) (Fin.castSucc ∘ f)
theorem liftName_env {a b : ℕ} (f : Fin a → Fin b) (v : Fin b → ℕ) (x : ℕ) :
   (Fin.snoc v x) ∘ liftName f = Fin.snoc (v ∘ f) x := by
 funext i
 refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftName, Function.comp_def]
def renameSym {a b : ℕ} (f : Fin a → Fin b) : Symbol a → Symbol b
 | .v i => .v (f i)
 | .powAbs i => .powAbs (f i)
 | .one => .one
def renameTerm {a b : ℕ} (f : Fin a → Fin b) (A : LTerm a) : LTerm b :=
 A.map fun (c,i) => (c,renameSym f i)
@[simp] theorem renameSym_correct {a b : ℕ} (p : ℕ) (f : Fin a → Fin b) (v : Fin b → ℕ)
   (s : Symbol a) : nval p v (renameSym f s) = nval p (v ∘ f) s := by
 cases s <;> rfl
@[simp] theorem renameTerm_correct {a b : ℕ} (p : ℕ) (f : Fin a → Fin b) (v : Fin b → ℕ)
   (A : LTerm a) : neval p v (renameTerm f A) = neval p (v ∘ f) A := by
 simp [neval,renameTerm,List.map_map,Function.comp_def]
def rename {a : ℕ} : (A : Form a) → {b : ℕ} → (Fin a → Fin b) → Form b
 | .eq x y, _, f => .eq (renameTerm f x) (renameTerm f y)
 | .lt x y, _, f => .lt (renameTerm f x) (renameTerm f y)
 | .dvd d x, _, f => .dvd d (renameTerm f x)
 | .falsity, _, _ => .falsity
 | .neg x, _, f => .neg (rename x f)
 | .conj x y, _, f => .conj (rename x f) (rename y f)
 | .disj x y, _, f => .disj (rename x f) (rename y f)
 | .some x, _, f => .some (rename x (liftName f))
theorem rename_correct {a b : ℕ} (p : ℕ) (A : Form a) (f : Fin a → Fin b) (v : Fin b → ℕ) :
   (rename A f).natRealize p v ↔ A.natRealize p (v ∘ f) := by
 induction A generalizing b with
 | eq x y => simp [rename,Form.natRealize]
 | lt x y => simp [rename,Form.natRealize]
 | dvd d x => simp [rename,Form.natRealize]
 | falsity => rfl
 | neg x ih => simp [rename,Form.natRealize,ih]
 | conj x y ihx ihy => simp [rename,Form.natRealize,ihx,ihy]
 | disj x y ihx ihy => simp [rename,Form.natRealize,ihx,ihy]
 | some x ih => simp [rename,Form.natRealize,ih,liftName_env]
inductive Chain : (n m : ℕ) → Type
 | nil : Chain n n
 | cons : LTerm n → Chain (n+1) m → Chain n m
def logVal {n : ℕ} (p : ℕ) (v : Fin n → ℕ) (A : LTerm n) : ℕ :=
 Nat.log p (neval p v A).natAbs
def Chain.run {n m : ℕ} (p : ℕ) : Chain n m → (Fin n → ℕ) → Fin m → ℕ
 | .nil, v => v
 | .cons A D, v => D.run p (Fin.snoc v (logVal p v A))
def Chain.base {n m : ℕ} : Chain n m → Fin n → Fin m
 | .nil => id
 | .cons _ D => D.base ∘ Fin.castSucc
theorem Chain.base_correct {n m : ℕ} (p : ℕ) (D : Chain n m) (v : Fin n → ℕ) :
   D.run p v ∘ D.base = v := by
 induction D with
 | nil => rfl
 | cons A D ih =>
   funext j
   have h := congrFun (ih (Fin.snoc v (logVal p v A))) (Fin.castSucc j)
   simpa [Chain.run,Chain.base,Function.comp_def] using h
def Chain.append {n m k : ℕ} : Chain n m → Chain m k → Chain n k
 | .nil, E => E
 | .cons A D, E => .cons A (D.append E)
theorem Chain.run_append {n m k : ℕ} (p : ℕ) (D : Chain n m) (E : Chain m k) (v : Fin n → ℕ) :
   (D.append E).run p v = E.run p (D.run p v) := by
 induction D with
 | nil => rfl
 | cons A D ih => exact ih E (Fin.snoc v (logVal p v A))
def Chain.weaken {n m : ℕ} : (D : Chain n m) → {k : ℕ} → (Fin n → Fin k) →
   Σ t, Chain k t × (Fin m → Fin t)
 | .nil, k, f => ⟨k,.nil,f⟩
 | .cons A D, _, f =>
   let T := D.weaken (liftName f)
   ⟨T.1, .cons (renameTerm f A) T.2.1, T.2.2⟩
theorem Chain.weaken_correct {n m k : ℕ} (p : ℕ) (D : Chain n m) (f : Fin n → Fin k)
   (v : Fin k → ℕ) : (D.weaken f).2.1.run p v ∘ (D.weaken f).2.2 = D.run p (v ∘ f) := by
 induction D generalizing k with
 | nil => rfl
 | cons A D ih =>
   simp only [Chain.weaken,Chain.run]
   rw [ih,liftName_env]
   simp [logVal]
structure Packet (n : ℕ) where
 size : ℕ
 chain : Chain n size
 matrix : Form size
def Packet.holds (p : ℕ) (P : Packet n) (v : Fin n → ℕ) : Prop :=
 P.matrix.natRealize p (P.chain.run p v)
def Packet.pure (F : Form n) : Packet n := ⟨n,.nil,F⟩
def Packet.neg (P : Packet n) : Packet n := ⟨P.size,P.chain,.neg P.matrix⟩
theorem Packet.holds_neg (p : ℕ) (P : Packet n) (v : Fin n → ℕ) :
   P.neg.holds p v ↔ ¬P.holds p v := Iff.rfl
def Packet.merge (c : {k : ℕ} → Form k → Form k → Form k) (P Q : Packet n) :
   Packet n :=
 let E := Q.chain.weaken P.chain.base
 ⟨ E.1, P.chain.append E.2.1,
   c (rename P.matrix E.2.1.base) (rename Q.matrix E.2.2) ⟩
theorem Packet.merge_correct (p : ℕ) (P Q : Packet n) (v : Fin n → ℕ)
   (c : {k : ℕ} → Form k → Form k → Form k) (conn : Prop → Prop → Prop)
   (hconn : ∀ {k : ℕ} (A B : Form k) (w : Fin k → ℕ),
     (c A B).natRealize p w ↔ conn (A.natRealize p w) (B.natRealize p w)) :
   (Packet.merge c P Q).holds p v ↔ conn (P.holds p v) (Q.holds p v) := by
 simp only [Packet.merge,Packet.holds,Chain.run_append,hconn,rename_correct,
   Chain.base_correct,Chain.weaken_correct]
def Chain.wrap (emit : {j : ℕ} → LTerm j → Form (j+1)) {n m : ℕ}
   (D : Chain n m) (F : Form m) : Form n :=
 match D with
 | .nil => F
 | .cons A E => .some (.conj (emit A) (E.wrap (@emit) F))
def Chain.guards (emit : {j : ℕ} → LTerm j → Form (j+1)) {n m : ℕ}
   (D : Chain n m) : Form m :=
 match D with
 | .nil => .neg .falsity
 | .cons A E => .conj (rename (emit A) E.base) (E.guards (@emit))
private theorem snoc_split {n : ℕ} (w : Fin (n+1) → ℕ) :
   Fin.snoc (w ∘ Fin.castSucc) (w (Fin.last n)) = w := by
 funext i
 refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
theorem Chain.guards_correct
   (p : ℕ) (emit : {j : ℕ} → LTerm j → Form (j+1))
   (hEmit : ∀ {j : ℕ} (A : LTerm j) (v : Fin j → ℕ) (x : ℕ),
     (emit A).natRealize p (Fin.snoc v x) ↔ x = logVal p v A)
   {n m : ℕ} (D : Chain n m) (w : Fin m → ℕ) :
   (D.guards (@emit)).natRealize p w ↔ w = D.run p (w ∘ D.base) := by
 induction D with
 | nil => simp [Chain.guards,Form.natRealize,Chain.run,Chain.base]
 | cons A E ih =>
   simp only [Chain.guards,Form.natRealize,rename_correct,ih,Chain.run,Chain.base]
   let u := w ∘ E.base
   let v := u ∘ Fin.castSucc
   let t := Fin.snoc (α := fun _ => ℕ) v (logVal p v A)
   change (emit A).natRealize p u ∧ w = E.run p u ↔ w = E.run p t
   have hu : (emit A).natRealize p u ↔ u (Fin.last _) = logVal p v A := by
     have he := hEmit A v (u (Fin.last _))
     have hsnoc : Fin.snoc (α := fun _ => ℕ) v (u (Fin.last _)) = u := snoc_split u
     rw [hsnoc] at he
     exact he
   rw [hu]
   constructor
   · rintro ⟨h,hw⟩
     have hut : u = t := by
       unfold t
       rw [← h]
       exact (snoc_split u).symm
     exact hw.trans (congrArg (E.run p) hut)
   · intro hw
     have hut : u = t := by
       change w ∘ E.base = t
       rw [hw]
       exact E.base_correct p t
     exact ⟨by rw [hut]; simp [t], by rw [hut]; exact hw⟩
theorem Packet.quantifierBlock
   (p : ℕ) (emit : {j : ℕ} → LTerm j → Form (j+1))
   (hEmit : ∀ {j : ℕ} (A : LTerm j) (v : Fin j → ℕ) (x : ℕ),
     (emit A).natRealize p (Fin.snoc v x) ↔ x = logVal p v A)
   {n : ℕ} (P : Packet n) (v : Fin n → ℕ) :
   P.holds p v ↔ ∃ w : Fin P.size → ℕ, w ∘ P.chain.base = v ∧
     (Form.conj (P.chain.guards (@emit)) P.matrix).natRealize p w := by
 constructor
 · intro h
   exact ⟨P.chain.run p v, P.chain.base_correct p v,
     (P.chain.guards_correct p (@emit) (@hEmit) _).mpr (by rw [P.chain.base_correct]), h⟩
 · rintro ⟨w,hbase,hguard,hmat⟩
   have h := (P.chain.guards_correct p (@emit) (@hEmit) _).mp hguard
   rw [hbase] at h
   simpa [Packet.holds,← h] using hmat
theorem Chain.base_val {n m : ℕ} (D : Chain n m) (i : Fin n) :
   (D.base i).val = i.val := by
 induction D with
 | nil => rfl
 | cons A E ih => exact ih (Fin.castSucc i)
theorem Packet.oneBinderBlock
   (p : ℕ) (emit : {j : ℕ} → LTerm j → Form (j+1))
   (hEmit : ∀ {j : ℕ} (A : LTerm j) (v : Fin j → ℕ) (x : ℕ),
     (emit A).natRealize p (Fin.snoc v x) ↔ x = logVal p v A)
   {n : ℕ} (P : Packet (n+1)) (v : Fin n → ℕ) :
   (∃ x, P.holds p (Fin.snoc v x)) ↔
     ∃ w : Fin P.size → ℕ,
       (∀ i : Fin n, w (P.chain.base (Fin.castSucc i)) = v i) ∧
       (Form.conj (P.chain.guards (@emit)) P.matrix).natRealize p w := by
 constructor
 · rintro ⟨x,hx⟩
   obtain ⟨w,hw,h⟩ := (P.quantifierBlock p (@emit) (@hEmit) (Fin.snoc v x)).mp hx
   refine ⟨w,?_,h⟩
   intro i
   simpa [Function.comp_def] using congrFun hw (Fin.castSucc i)
 · rintro ⟨w,hw,h⟩
   let x := w (P.chain.base (Fin.last n))
   refine ⟨x,(P.quantifierBlock p (@emit) (@hEmit) (Fin.snoc v x)).mpr ⟨w,?_,h⟩⟩
   funext i
   refine Fin.lastCases ?_ (fun j => ?_) i
   · simp [x,Function.comp_def]
   · simpa [Function.comp_def] using hw j
def normalize
   (project : {j : ℕ} → Packet (j+1) → Packet j) {n : ℕ} : Form n → Packet n
 | .eq A B => Packet.pure (.eq A B)
 | .lt A B => Packet.pure (.lt A B)
 | .dvd d A => Packet.pure (.dvd d A)
 | .falsity => Packet.pure .falsity
 | .neg A => Packet.neg (normalize (@project) A)
 | .conj A B => Packet.merge (@Form.conj) (normalize (@project) A) (normalize (@project) B)
 | .disj A B => Packet.merge (@Form.disj) (normalize (@project) A) (normalize (@project) B)
 | .some A => project (normalize (@project) A)
theorem normalize_correct (p : ℕ)
   (project : {j : ℕ} → Packet (j+1) → Packet j)
   (hProject : ∀ {j : ℕ} (P : Packet (j+1)) (v : Fin j → ℕ),
     ((project P).holds p v ↔ ∃ x, P.holds p (Fin.snoc v x)))
   {n : ℕ} (F : Form n) (v : Fin n → ℕ) :
   (normalize (@project) F).holds p v ↔ F.natRealize p v := by
 induction F with
 | eq A B => rfl
 | lt A B => rfl
 | dvd d A => rfl
 | falsity => rfl
 | neg A ih => simpa only [normalize,Packet.holds_neg,Form.natRealize] using not_congr (ih v)
 | conj A B ihA ihB =>
   rw [normalize, Packet.merge_correct p _ _ _ (@Form.conj) And (fun _ _ _ => Iff.rfl),
     ihA, ihB]
   rfl
 | disj A B ihA ihB =>
   rw [normalize, Packet.merge_correct p _ _ _ (@Form.disj) Or (fun _ _ _ => Iff.rfl),
     ihA, ihB]
   rfl
 | some A ih =>
   simp only [normalize,hProject,ih,Form.natRealize]
def QF {n : ℕ} : Form n → Prop
 | .eq _ _ | .lt _ _ | .dvd _ _ | .falsity => True
 | .neg A => QF A
 | .conj A B | .disj A B => QF A ∧ QF B
 | .some _ => False
theorem rename_qf {n m : ℕ} (F : Form n) (f : Fin n → Fin m) :
   QF (rename F f) ↔ QF F := by
 induction F generalizing m <;> simp_all [rename,QF]
theorem normalize_qf (project : {j : ℕ} → Packet (j+1) → Packet j)
   (hProject : ∀ {j : ℕ} (P : Packet (j+1)), QF P.matrix → QF (project P).matrix)
   {n : ℕ} (F : Form n) : QF (normalize (@project) F).matrix := by
 induction F with
 | eq A B => trivial
 | lt A B => trivial
 | dvd d A => trivial
 | falsity => trivial
 | neg A ih => exact ih
 | conj A B ihA ihB => simpa [normalize,Packet.merge,QF,rename_qf] using And.intro ihA ihB
 | disj A B ihA ihB => simpa [normalize,Packet.merge,QF,rename_qf] using And.intro ihA ihB
 | some A ih => exact hProject _ ih
def evalQF (p : ℕ) : {n : ℕ} → Form n → (Fin n → ℕ) → Bool
 | _, .eq A B, v => decide (neval p v A = neval p v B)
 | _, .lt A B, v => decide (neval p v A < neval p v B)
 | _, .dvd d A, v => decide ((d:ℤ) ∣ neval p v A)
 | _, .falsity, _ => false
 | _, .neg A, v => !(evalQF p A v)
 | _, .conj A B, v => evalQF p A v && evalQF p B v
 | _, .disj A B, v => evalQF p A v || evalQF p B v
 | _, .some _, _ => false
theorem evalQF_sound {n : ℕ} (p : ℕ) (F : Form n) (v : Fin n → ℕ) (hq : QF F) :
   evalQF p F v = true ↔ F.natRealize p v := by
 induction F with
 | eq A B => simp [evalQF,Form.natRealize]
 | lt A B => simp [evalQF,Form.natRealize]
 | dvd d A => simp [evalQF,Form.natRealize]
 | falsity => simp [evalQF,Form.natRealize]
 | neg A ih =>
   change (!evalQF p A v) = true ↔ ¬A.natRealize p v
   rw [←ih v hq]
   cases evalQF p A v <;> decide
 | conj A B ihA ihB =>
   exact Bool.and_eq_true_iff.trans (and_congr (ihA v hq.1) (ihB v hq.2))
 | disj A B ihA ihB =>
   exact Bool.or_eq_true_iff.trans (or_congr (ihA v hq.1) (ihB v hq.2))
 | some A => exact False.elim hq
theorem normalize_guarded_correct (p : ℕ)
   (project : {j : ℕ} → Packet (j+1) → Packet j)
   (hProject : ∀ {j : ℕ} (P : Packet (j+1)) (v : Fin j → ℕ), QF P.matrix →
     ((project P).holds p v ↔ ∃ x, P.holds p (Fin.snoc v x)))
   (hQ : ∀ {j : ℕ} (P : Packet (j+1)), QF P.matrix → QF (project P).matrix)
   {n : ℕ} (F : Form n) (v : Fin n → ℕ) :
   (normalize (@project) F).holds p v ↔ F.natRealize p v := by
 induction F with
 | eq A B => rfl
 | lt A B => rfl
 | dvd d A => rfl
 | falsity => rfl
 | neg A ih => simpa only [normalize,Packet.holds_neg,Form.natRealize] using not_congr (ih v)
 | conj A B ihA ihB =>
   rw [normalize, Packet.merge_correct p _ _ _ (@Form.conj) And (fun _ _ _ => Iff.rfl),
     ihA, ihB]
   rfl
 | disj A B ihA ihB =>
   rw [normalize, Packet.merge_correct p _ _ _ (@Form.disj) Or (fun _ _ _ => Iff.rfl),
     ihA, ihB]
   rfl
 | some A ih =>
   rw [normalize,hProject _ _ (normalize_qf (@project) (@hQ) A)]
   simp only [ih,Form.natRealize]
def closedEval (p : ℕ) (project : {j : ℕ} → Packet (j+1) → Packet j) (F : Form 0) : Bool :=
 let P := normalize (@project) F
 evalQF p P.matrix (P.chain.run p Fin.elim0)
theorem closedEval_guarded_sound (p : ℕ) (project : {j : ℕ} → Packet (j+1) → Packet j)
   (hs : ∀ {j : ℕ} (P : Packet (j+1)) (v : Fin j → ℕ), QF P.matrix →
     ((project P).holds p v ↔ ∃ x, P.holds p (Fin.snoc v x)))
   (hq : ∀ {j : ℕ} (P : Packet (j+1)), QF P.matrix → QF (project P).matrix)
   (F : Form 0) : closedEval p (@project) F = true ↔ F.natRealize p Fin.elim0 :=
 (evalQF_sound p _ _ (normalize_qf (@project) (@hq) F)).trans
   (normalize_guarded_correct p (@project) (@hs) (@hq) F Fin.elim0)
end LTS.NatFlatAux
end
section
namespace LTS.NatFlatAux.RawNormalize
open RadixElim.Flat RadixCodeFold
structure Ops (σ : Type) where
 pure : ℕ → ℕ → σ
 neg : σ → σ
 conjunction : σ → σ → σ
 disjunction : σ → σ → σ
 binder : ℕ → σ → σ
structure OpsPR {σ : Type} [Primcodable σ] (O : Ops σ) : Prop where
 pure : Primrec₂ O.pure
 neg : Primrec O.neg
 conjunction : Primrec₂ O.conjunction
 disjunction : Primrec₂ O.disjunction
 binder : Primrec₂ O.binder
structure Compatible {σ : Type} (O : Ops σ) (enc : {n : ℕ} → Packet n → σ)
   (project : {j : ℕ} → Packet (j+1) → Packet j) : Prop where
 pure : ∀ {n : ℕ} (F : Form n), O.pure n F.code = enc (Packet.pure F)
 neg : ∀ {n : ℕ} (P : Packet n), O.neg (enc P) = enc P.neg
 conjunction : ∀ {n : ℕ} (P Q : Packet n), QF P.matrix → QF Q.matrix →
   O.conjunction (enc P) (enc Q) = enc (Packet.merge (@Form.conj) P Q)
 disjunction : ∀ {n : ℕ} (P Q : Packet n), QF P.matrix → QF Q.matrix →
   O.disjunction (enc P) (enc Q) = enc (Packet.merge (@Form.disj) P Q)
 binder : ∀ {n : ℕ} (P : Packet (n+1)), QF P.matrix →
   O.binder n (enc P) = enc (project P)
private theorem pair_right_lt (a b : ℕ) (ha : 0 < a) : b < Nat.pair a b := by
 unfold Nat.pair
 split
 · have hb : 1 ≤ b := by omega
   have he : b ≤ b*b := by simpa using Nat.mul_le_mul_right b hb
   omega
 · omega
private theorem pair_children_lt (tag x y : ℕ) (ha : 0 < tag) :
   x < Nat.pair tag (Nat.pair x y) ∧ y < Nat.pair tag (Nat.pair x y) :=
 ⟨(Nat.left_le_pair x y).trans_lt (pair_right_lt _ _ ha),
   (Nat.right_le_pair x y).trans_lt (pair_right_lt _ _ ha)⟩
private def packed (B c n : ℕ) : ℕ := n + B*c
private theorem packed_div {B c n : ℕ} (h : n < B) :
   packed B c n / B = c := by
 rw [packed, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
private theorem packed_mod {B c n : ℕ} (h : n < B) :
   packed B c n % B = n := by
 rw [packed, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
private theorem packed_lt {B c d n m : ℕ} (hd : d < c) (hm : m < B) :
   packed B d m < packed B c n := by
 unfold packed
 calc
   m + B*d < B + B*d := Nat.add_lt_add_right hm _
   _ = B*(d+1) := by ring
   _ ≤ B*c := Nat.mul_le_mul_left _ (by omega)
   _ ≤ n + B*c := by omega
private theorem tagEq {A : Type*} [Primcodable A] {t : A → ℕ} (ht : Primrec t) (q : ℕ) :
   PrimrecPred (fun a => t a = q) := Primrec.eq.comp ht (Primrec.const q)
private theorem packed_pr {A : Type*} [Primcodable A] {B c n : A → ℕ}
   (hB : Primrec B) (hc : Primrec c) (hn : Primrec n) :
   Primrec (fun a => packed (B a) (c a) (n a)) :=
 Primrec.nat_add.comp hn (Primrec.nat_mul.comp hB hc)
private def fallback {σ : Type} (O : Ops σ) : σ :=
 O.pure 0 (Nat.pair 4 0)
private def dispatch {σ : Type} (O : Ops σ) (n c : ℕ)
   (previous : ℕ → ℕ → σ) : σ :=
 let (tag,b) := Nat.unpair c
 let (x,y) := Nat.unpair b
 if tag = 5 then O.neg (previous n b)
 else if tag = 6 then O.conjunction (previous n x) (previous n y)
 else if tag = 7 then O.disjunction (previous n x) (previous n y)
 else if tag = 8 then O.binder n (previous (n+1) b)
 else O.pure n c
private def step {σ : Type} (O : Ops σ) (B : ℕ) (w : ℕ × List σ) : σ :=
 dispatch O (w.1 % B) (w.1 / B) (fun n c => w.2.getD (packed B c n) (fallback O))
private theorem step_pr {σ : Type} [Primcodable σ] {O : Ops σ} (h : OpsPR O) :
   Primrec₂ (step O) := by
 change Primrec (fun z : ℕ × (ℕ × List σ) => step O z.1 z.2)
 have hB : Primrec (fun z : ℕ × (ℕ × List σ) => z.1) := Primrec.fst
 have hi : Primrec (fun z : ℕ × (ℕ × List σ) => z.2.1) := Primrec.fst.comp Primrec.snd
 have hL : Primrec (fun z : ℕ × (ℕ × List σ) => z.2.2) := Primrec.snd.comp Primrec.snd
 have hn := Primrec.nat_mod.comp hi hB
 have hc := Primrec.nat_div.comp hi hB
 have hu := Primrec.unpair.comp hc
 have htag := Primrec.fst.comp hu
 have hb := Primrec.snd.comp hu
 have hu' := Primrec.unpair.comp hb
 have hx := Primrec.fst.comp hu'
 have hy := Primrec.snd.comp hu'
 have get {m d : ℕ × (ℕ × List σ) → ℕ} (hm : Primrec m) (hd : Primrec d) :
     Primrec (fun z : ℕ × (ℕ × List σ) => z.2.2.getD (packed z.1 (d z) (m z)) (fallback O)) :=
   (Primrec.list_getD (fallback O)).comp hL (packed_pr hB hd hm)
 exact Primrec.ite (tagEq htag 5) (h.neg.comp (get hn hb))
   (Primrec.ite (tagEq htag 6) (h.conjunction.comp (get hn hx) (get hn hy))
   (Primrec.ite (tagEq htag 7) (h.disjunction.comp (get hn hx) (get hn hy))
   (Primrec.ite (tagEq htag 8) (h.binder.comp hn (get (Primrec.succ.comp hn) hb))
     (h.pure.comp hn hc))))
private def runAt {σ : Type} (O : Ops σ) (B n c : ℕ) : σ :=
 value (step O) B (packed B c n)
private theorem runAt_eq {σ : Type} (O : Ops σ) {B n c : ℕ} (hB : n+c < B) :
   runAt O B n c = dispatch O n c (fun m d => runAt O B m d) := by
 rw [runAt, value]
 change dispatch O (packed B c n % B) (packed B c n / B)
   (fun m d => (table (step O) B (packed B c n)).getD (packed B d m) (fallback O)) = _
 rw [packed_mod (by omega : n < B), packed_div (by omega : n < B)]
 rcases hu : Nat.unpair c with ⟨tag,b⟩
 have e : Nat.pair tag b = c := by simpa [hu] using Nat.pair_unpair c
 by_cases h5 : tag = 5
 · have hb : b < c := e ▸ pair_right_lt tag b (by omega)
   have hget := lookup (step O) B (fallback O) (packed_lt (n := n) hb (by omega : n < B))
   simpa [dispatch,hu,h5,runAt] using congrArg O.neg hget
 by_cases h67 : tag = 6 ∨ tag = 7
 · have hb : b < c := e ▸ pair_right_lt tag b (by omega)
   rcases hu' : Nat.unpair b with ⟨x,y⟩
   have eb : Nat.pair x y = b := by simpa [hu'] using Nat.pair_unpair b
   have hx := (Nat.left_le_pair x y).trans_lt (eb.symm ▸ hb)
   have hy := (Nat.right_le_pair x y).trans_lt (eb.symm ▸ hb)
   have hX := lookup (step O) B (fallback O) (packed_lt (n := n) hx (by omega : n < B))
   have hY := lookup (step O) B (fallback O) (packed_lt (n := n) hy (by omega : n < B))
   rcases h67 with h6 | h7
   · simpa [dispatch,hu,hu',h6,runAt] using congrArg₂ O.conjunction hX hY
   · simpa [dispatch,hu,hu',h7,runAt] using congrArg₂ O.disjunction hX hY
 by_cases h8 : tag = 8
 · have hb : b < c := e ▸ pair_right_lt tag b (by omega)
   have hget := lookup (step O) B (fallback O) (packed_lt (n := n) hb (by omega : n+1 < B))
   simpa [dispatch,hu,h8,runAt] using congrArg (O.binder n) hget
 · have h6 : tag ≠ 6 := fun h => h67 (Or.inl h)
   have h7 : tag ≠ 7 := fun h => h67 (Or.inr h)
   simp [dispatch,hu,h5,h6,h7,h8]
def normCode {σ : Type} (O : Ops σ) (n c : ℕ) : σ :=
 runAt O (n+c+1) n c
theorem normCode_primrec {σ : Type} [Primcodable σ] {O : Ops σ} (h : OpsPR O) :
   Primrec₂ (normCode O) := by
 change Primrec (fun z : ℕ × ℕ => normCode O z.1 z.2)
 have hB : Primrec (fun z : ℕ × ℕ => z.1+z.2+1) :=
   Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
 exact (value_primrec (step_pr h)).comp hB (packed_pr hB Primrec.snd Primrec.fst)
private theorem runAt_code {σ : Type} {O : Ops σ}
   {enc : {n : ℕ} → Packet n → σ} {project : {j : ℕ} → Packet (j+1) → Packet j}
   (hO : Compatible O (@enc) (@project))
   (hQ : ∀ {j : ℕ} (P : Packet (j+1)), QF P.matrix → QF (project P).matrix)
   {n : ℕ} (F : Form n) (B : ℕ) (hB : n+F.code < B) :
   runAt O B n F.code = enc (normalize (@project) F) := by
 induction F with
 | @eq n A B' =>
   rw [runAt_eq O hB]
   simpa [Form.code, dispatch, normalize, Nat.unpair_pair] using hO.pure (.eq A B')
 | @lt n A B' =>
   rw [runAt_eq O hB]
   simpa [Form.code, dispatch, normalize, Nat.unpair_pair] using hO.pure (.lt A B')
 | @dvd n d A =>
   rw [runAt_eq O hB]
   simpa [Form.code, dispatch, normalize, Nat.unpair_pair] using hO.pure (.dvd d A)
 | @falsity n =>
   rw [runAt_eq O hB]
   simpa [Form.code, dispatch, normalize, Nat.unpair_pair] using hO.pure (.falsity : Form n)
 | @neg n F ih =>
   rw [runAt_eq O hB]
   change n + Nat.pair 5 F.code < B at hB
   have hb := pair_right_lt 5 F.code (by decide)
   simpa [Form.code, dispatch, normalize, Nat.unpair_pair, ih (by omega)] using
     hO.neg (normalize (@project) F)
 | @conj n F G ihF ihG =>
   rw [runAt_eq O hB]
   change n + Nat.pair 6 (Nat.pair F.code G.code) < B at hB
   obtain ⟨hF,hG⟩ := pair_children_lt 6 F.code G.code (by decide)
   simpa [Form.code, dispatch, normalize, Nat.unpair_pair, ihF (by omega), ihG (by omega)] using
     hO.conjunction (normalize (@project) F) (normalize (@project) G)
       (normalize_qf (@project) (@hQ) F) (normalize_qf (@project) (@hQ) G)
 | @disj n F G ihF ihG =>
   rw [runAt_eq O hB]
   change n + Nat.pair 7 (Nat.pair F.code G.code) < B at hB
   obtain ⟨hF,hG⟩ := pair_children_lt 7 F.code G.code (by decide)
   simpa [Form.code, dispatch, normalize, Nat.unpair_pair, ihF (by omega), ihG (by omega)] using
     hO.disjunction (normalize (@project) F) (normalize (@project) G)
       (normalize_qf (@project) (@hQ) F) (normalize_qf (@project) (@hQ) G)
 | @some n F ih =>
   rw [runAt_eq O hB]
   change n + Nat.pair 8 F.code < B at hB
   have hb := pair_right_lt 8 F.code (by decide)
   simpa [Form.code, dispatch, normalize, Nat.unpair_pair, ih (by omega)] using
     hO.binder (normalize (@project) F) (normalize_qf (@project) (@hQ) F)
theorem normCode_correct {σ : Type} {O : Ops σ}
   {enc : {n : ℕ} → Packet n → σ} {project : {j : ℕ} → Packet (j+1) → Packet j}
   (hO : Compatible O (@enc) (@project))
   (hQ : ∀ {j : ℕ} (P : Packet (j+1)), QF P.matrix → QF (project P).matrix)
   {n : ℕ} (F : Form n) :
   normCode O n F.code = enc (normalize (@project) F) :=
 runAt_code hO (@hQ) F _ (by omega)
open OMA.S_mo_106551
end LTS.NatFlatAux.RawNormalize
end
section
namespace PresQE
abbrev Linear (α : Type) := List (ℤ × Option α)
namespace Linear
def eval (z : α → ℤ) (t : Linear α) : ℤ :=
 (t.map (fun (a,v) => a * v.elim 1 z)).sum
def lit (c : ℤ) : Linear α := [(c, none)]
def scale (a : ℤ) (t : Linear α) : Linear α :=
 t.map (fun (b,v) => (a * b,v))
@[simp] theorem eval_lit (z : α → ℤ) (c : ℤ) : (lit c).eval z = c := by
 simp [lit, eval]
@[simp] theorem eval_append (z : α → ℤ) (a b : Linear α) :
   (a ++ b).eval z = a.eval z + b.eval z := by simp [eval, List.sum_append]
@[simp] theorem eval_scale (z : α → ℤ) (a : ℤ) (t : Linear α) :
   (scale a t).eval z = a * t.eval z := by
 induction t with
 | nil => simp [eval, scale]
 | cons h t ih =>
   obtain ⟨b,v⟩ := h
   simp only [eval, scale, List.map_cons, List.sum_cons] at ih ⊢
   rw [ih]
   ring
end Linear
inductive Expr (α : Type) where
 | falsity
 | nonneg (a : ℤ) (t : Linear α)
 | dvd (d : ℕ) (a : ℤ) (t : Linear α)
 | neg (F : Expr α)
 | conj (F G : Expr α)
 | disj (F G : Expr α)
def Expr.holds (z : α → ℤ) (x : ℤ) : Expr α → Prop
 | .falsity => False
 | .nonneg a t => 0 ≤ a*x + t.eval z
 | .dvd d a t => ((d+1:ℕ):ℤ) ∣ a*x + t.eval z
 | .neg F => ¬ F.holds z x
 | .conj F G => F.holds z x ∧ G.holds z x
 | .disj F G => F.holds z x ∨ G.holds z x
def Expr.independent : Expr α → Prop
 | .falsity => True
 | .nonneg a _ | .dvd _ a _ => a = 0
 | .neg F => F.independent
 | .conj F G | .disj F G => F.independent ∧ G.independent
def Expr.product : Expr α → ℕ
 | .nonneg a _ => max 1 a.natAbs
 | .conj F G | .disj F G => F.product * G.product
 | .neg F => F.product
 | .falsity | .dvd _ _ _ => 1
theorem Expr.product_pos (F : Expr α) : 0 < F.product := by
 induction F <;> simp [product, *]
inductive Norm (α : Type) where
 | falsity
 | constant (t : Linear α)
 | cut (t : Linear α)
 | dvd (d : ℕ) (a : ℤ) (t : Linear α)
 | neg (F : Norm α)
 | conj (F G : Norm α)
 | disj (F G : Norm α)
def Norm.holds (z : α → ℤ) (x : ℤ) : Norm α → Prop
 | .falsity => False
 | .constant t => 0 ≤ t.eval z
 | .cut t => t.eval z ≤ x
 | .dvd d a t => ((d+1:ℕ):ℤ) ∣ a*x + t.eval z
 | .neg F => ¬ F.holds z x
 | .conj F G => F.holds z x ∧ G.holds z x
 | .disj F G => F.holds z x ∨ G.holds z x
def Expr.normalize (L : ℕ) : Expr α → Norm α
 | .falsity => .falsity
 | .nonneg a t =>
   if a = 0 then
     .constant t
   else if 0 < a then
     .cut (t.scale (-(L / a.natAbs : ℕ):ℤ))
   else
     .neg (.cut (t.scale (L / a.natAbs : ℕ) ++ Linear.lit 1))
 | .dvd d a t => .dvd (L*(d+1)-1) a (t.scale (L:ℤ))
 | .neg F => .neg (F.normalize L)
 | .conj F G => .conj (F.normalize L) (G.normalize L)
 | .disj F G => .disj (F.normalize L) (G.normalize L)
private theorem scaled_dvd (a b c : ℤ) (hc : c ≠ 0) : c*a ∣ c*b ↔ a ∣ b := by
 constructor
 · rintro ⟨j,hj⟩
   refine ⟨j, ?_⟩
   apply mul_left_cancel₀ hc
   calc
     c*b = (c*a)*j := hj
     _ = c*(a*j) := by ring
 · rintro ⟨j,hj⟩
   refine ⟨j, ?_⟩
   rw [hj]
   ring
theorem Expr.normalize_correct (F : Expr α) {L : ℕ} (hL : 0 < L)
   (hD : F.product ∣ L) (z : α → ℤ) (x : ℤ) :
   (F.normalize L).holds z ((L:ℤ)*x) ↔ F.holds z x := by
 induction F with
 | falsity => simp [normalize, Norm.holds, holds]
 | nonneg a t =>
   by_cases ha : a = 0
   · simp [normalize, Norm.holds, holds, ha]
   have ha0 : a.natAbs ≠ 0 := by omega
   have ha1 : 1 ≤ a.natAbs := by omega
   have haL : a.natAbs ∣ L := by simpa only [product, max_eq_right ha1] using hD
   have hfac : (L / a.natAbs)*a.natAbs = L := Nat.div_mul_cancel haL
   have hk : (0:ℤ) < (L / a.natAbs : ℕ) := by
     exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hL haL) (Nat.pos_of_ne_zero ha0))
   have hf : ((L / a.natAbs : ℕ):ℤ)*(a.natAbs:ℤ) = (L:ℤ) := by exact_mod_cast hfac
   by_cases hpos : 0 < a
   · have habs : (a.natAbs:ℤ)=a := Int.natAbs_of_nonneg hpos.le
     rw [habs] at hf
     have hm : (L:ℤ)*x = ((L / a.natAbs : ℕ):ℤ)*(a*x) := by rw [←hf]; ring
     simp only [normalize, if_neg ha, if_pos hpos, Norm.holds, Linear.eval_scale, holds, hm]
     have he : -(((L / a.natAbs : ℕ):ℤ)*t.eval z) ≤
         ((L / a.natAbs : ℕ):ℤ)*(a*x) ↔
         0 ≤ ((L / a.natAbs : ℕ):ℤ)*(a*x + t.eval z) := by
       rw [mul_add]
       omega
     rw [neg_mul, he]
     exact ⟨fun h => nonneg_of_mul_nonneg_right h hk, mul_nonneg hk.le⟩
   · have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
     have habs : (a.natAbs:ℤ)= -a := (Int.natCast_natAbs a).trans (abs_of_nonpos hneg.le)
     rw [habs] at hf
     have hm : (L:ℤ)*x = -(((L / a.natAbs : ℕ):ℤ)*(a*x)) := by rw [←hf]; ring
     simp only [normalize, if_neg ha, if_neg hpos, Norm.holds, Linear.eval_append,
       Linear.eval_scale, Linear.eval_lit, holds, hm]
     have he : ¬ (((L / a.natAbs : ℕ):ℤ)*t.eval z + 1 ≤
         -(((L / a.natAbs : ℕ):ℤ)*(a*x))) ↔
         0 ≤ ((L / a.natAbs : ℕ):ℤ)*(a*x + t.eval z) := by
       rw [mul_add]
       omega
     rw [he]
     exact ⟨fun h => nonneg_of_mul_nonneg_right h hk, mul_nonneg hk.le⟩
 | dvd d a t =>
   have hLd : 0 < L*(d+1) := Nat.mul_pos hL (Nat.succ_pos d)
   have hp : L*(d+1)-1+1 = L*(d+1) := by omega
   have hLi : (L:ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hL)
   simp only [normalize, Norm.holds, Linear.eval_scale, holds, hp, Nat.cast_mul]
   rw [show a*((L:ℤ)*x)+(L:ℤ)*t.eval z = (L:ℤ)*(a*x+t.eval z) by ring]
   exact scaled_dvd _ _ _ hLi
 | neg F ih => exact not_congr (ih hD)
 | conj F G ihF ihG =>
   exact and_congr (ihF ((Nat.dvd_mul_right _ _).trans hD)) (ihG ((Nat.dvd_mul_left _ _).trans hD))
 | disj F G ihF ihG =>
   exact or_congr (ihF ((Nat.dvd_mul_right _ _).trans hD)) (ihG ((Nat.dvd_mul_left _ _).trans hD))
def Norm.cuts : Norm α → List (Linear α)
 | .cut t => [t]
 | .neg F => F.cuts
 | .conj F G | .disj F G => F.cuts ++ G.cuts
 | _ => []
def Norm.period : Norm α → ℕ
 | .dvd d _ _ => d+1
 | .neg F => F.period
 | .conj F G | .disj F G => F.period*G.period
 | _ => 1
theorem Norm.period_pos (F : Norm α) : 0 < F.period := by
 induction F <;> simp [period, *]
private theorem dvd_translate (d a t x y : ℤ) (h : d ∣ y-x) :
   d ∣ a*x+t ↔ d ∣ a*y+t := by
 obtain ⟨k,hk⟩ := h
 constructor
 · rintro ⟨j,hj⟩
   refine ⟨j+a*k, ?_⟩
   linear_combination hj + a*hk
 · rintro ⟨j,hj⟩
   refine ⟨j-a*k, ?_⟩
   linear_combination hj - a*hk
theorem Norm.invariant (F : Norm α) (z : α → ℤ) {x y : ℤ}
   (hC : ∀ t ∈ F.cuts, (t.eval z ≤ x ↔ t.eval z ≤ y))
   (hM : (F.period:ℤ) ∣ y-x) : F.holds z x ↔ F.holds z y := by
 induction F with
 | falsity => simp [holds]
 | constant t => simp [holds]
 | cut t => exact hC t (by simp [cuts])
 | dvd d a t => exact dvd_translate ((d+1:ℕ):ℤ) a (t.eval z) x y hM
 | neg F ih => exact not_congr (ih hC hM)
 | conj F G ihF ihG =>
   have hpF : (F.period:ℤ) ∣ ((F.conj G).period:ℤ) := by
     exact_mod_cast (Nat.dvd_mul_right F.period G.period)
   have hpG : (G.period:ℤ) ∣ ((F.conj G).period:ℤ) := by
     exact_mod_cast (Nat.dvd_mul_left G.period F.period)
   exact and_congr (ihF (fun t ht => hC t (List.mem_append_left _ ht)) (hpF.trans hM))
     (ihG (fun t ht => hC t (List.mem_append_right _ ht)) (hpG.trans hM))
 | disj F G ihF ihG =>
   have hpF : (F.period:ℤ) ∣ ((F.disj G).period:ℤ) := by
     exact_mod_cast (Nat.dvd_mul_right F.period G.period)
   have hpG : (G.period:ℤ) ∣ ((F.disj G).period:ℤ) := by
     exact_mod_cast (Nat.dvd_mul_left G.period F.period)
   exact or_congr (ihF (fun t ht => hC t (List.mem_append_left _ ht)) (hpF.trans hM))
     (ihG (fun t ht => hC t (List.mem_append_right _ ht)) (hpG.trans hM))
def Norm.candidates (F : Norm α) : List (Linear α) :=
 ((List.range F.period).map (fun (r : ℕ) => Linear.lit (r:ℤ))) ++
 (F.cuts.flatMap fun t => (List.range F.period).flatMap fun (r : ℕ) =>
   [t ++ Linear.lit r, t ++ Linear.lit (-(r:ℤ)-1)])
private theorem rnonneg (n : ℤ) (hn : 0 ≤ n) {M : ℕ} (hM : 0 < M) :
   ∃ r : ℕ, r < M ∧ (r:ℤ) ≤ n ∧ (M:ℤ) ∣ (r:ℤ)-n := by
 have hMi : (0:ℤ) < M := by exact_mod_cast hM
 let e := n % (M:ℤ)
 have he0 : 0 ≤ e := Int.emod_nonneg _ (ne_of_gt hMi)
 have he1 : e < (M:ℤ) := Int.emod_lt_of_pos _ hMi
 have he2 : (e.toNat:ℤ) = e := Int.toNat_of_nonneg he0
 have hdecomp := Int.emod_add_mul_ediv n (M:ℤ)
 have hdecomp' : e + (M:ℤ)*(n/(M:ℤ)) = n := hdecomp
 have hprod : (0:ℤ) ≤ (M:ℤ)*(n/(M:ℤ)) :=
   mul_nonneg hMi.le (Int.ediv_nonneg hn hMi.le)
 refine ⟨e.toNat, by omega, by omega, ?_⟩
 rw [he2]
 refine ⟨-(n/(M:ℤ)), ?_⟩
 linear_combination hdecomp'
theorem Norm.witness (F : Norm α) (z : α → ℤ) (x : ℤ) :
   ∃ t ∈ F.candidates, F.holds z x ↔ F.holds z (t.eval z) := by
 let T : Finset ℤ := (F.cuts.map (Linear.eval z)).toFinset
 have hT : ∀ q : ℤ, q ∈ T ↔ ∃ t ∈ F.cuts, t.eval z = q := by
   intro q
   simp [T]
 let S := T.filter (fun q => q ≤ x)
 by_cases hS : S.Nonempty
 · let c := S.max' hS
   have hcS : c ∈ S := Finset.max'_mem S hS
   obtain ⟨hcT,hcx⟩ := Finset.mem_filter.mp hcS
   obtain ⟨t,ht,htc⟩ := (hT c).mp hcT
   obtain ⟨r,hr,hrx,hrM⟩ := rnonneg (x-c) (by omega) F.period_pos
   refine ⟨t ++ Linear.lit r, ?_, F.invariant z ?_ ?_⟩
   · simp only [candidates, List.mem_append, List.mem_flatMap]
     exact Or.inr ⟨t,ht,r,List.mem_range.mpr hr,List.mem_cons_self⟩
   · intro u hu
     rw [Linear.eval_append, Linear.eval_lit, htc]
     by_cases hux : u.eval z ≤ x
     · have huS : u.eval z ∈ S := Finset.mem_filter.mpr ⟨(hT _).mpr ⟨u,hu,rfl⟩,hux⟩
       have huc : u.eval z ≤ c := Finset.le_max' S _ huS
       omega
     · omega
   · simpa only [Linear.eval_append, Linear.eval_lit, htc,
       show c+(r:ℤ)-x = (r:ℤ)-(x-c) by ring] using hrM
 · have hnone : ∀ u ∈ F.cuts, x < u.eval z := by
     intro u hu
     by_contra! hu'
     exact hS ⟨u.eval z, Finset.mem_filter.mpr ⟨(hT _).mpr ⟨u,hu,rfl⟩,hu'⟩⟩
   by_cases hNT : T.Nonempty
   · let c := T.min' hNT
     have hcT : c ∈ T := Finset.min'_mem T hNT
     obtain ⟨t,ht,htc⟩ := (hT c).mp hcT
     have hxc : x < c := by rw [←htc]; exact hnone t ht
     obtain ⟨r,hr,_,hrM⟩ := rnonneg (c-1-x) (by omega) F.period_pos
     refine ⟨t ++ Linear.lit (-(r:ℤ)-1), ?_, F.invariant z ?_ ?_⟩
     · simp only [candidates,List.mem_append,List.mem_flatMap]
       exact Or.inr ⟨t,ht,r,List.mem_range.mpr hr,List.mem_cons_of_mem _ List.mem_cons_self⟩
     · intro u hu
       rw [Linear.eval_append, Linear.eval_lit, htc]
       have huT : u.eval z ∈ T := (hT _).mpr ⟨u,hu,rfl⟩
       have hcu : c ≤ u.eval z := Finset.min'_le T _ huT
       have hu' := hnone u hu
       omega
     · have h := dvd_neg.mpr hrM
       simpa only [Linear.eval_append, Linear.eval_lit, htc,
         show c+(-(r:ℤ)-1)-x = -((r:ℤ)-(c-1-x)) by ring] using h
   · have hP : (0:ℤ) < F.period := by exact_mod_cast F.period_pos
     let r := (x%(F.period:ℤ)).toNat
     have hr0 : 0 ≤ x%(F.period:ℤ) := Int.emod_nonneg _ (ne_of_gt hP)
     have hrc : (r:ℤ) = x%(F.period:ℤ) := Int.toNat_of_nonneg hr0
     have hrl : x%(F.period:ℤ) < F.period := Int.emod_lt_of_pos _ hP
     have hr : r < F.period := by omega
     refine ⟨Linear.lit r, ?_, F.invariant z ?_ ?_⟩
     · exact List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_range.mpr hr,rfl⟩)
     · intro t ht
       exact False.elim (hNT ⟨t.eval z,(hT _).mpr ⟨t,ht,rfl⟩⟩)
     · simp only [Linear.eval_lit, hrc]
       refine ⟨-(x / (F.period:ℤ)), ?_⟩
       linear_combination Int.emod_add_mul_ediv x (F.period:ℤ)
def Norm.substitute (a : Linear α) : Norm α → Expr α
 | .falsity => .falsity
 | .constant t => .nonneg 0 t
 | .cut t => .nonneg 0 (a ++ t.scale (-1))
 | .dvd d c t => .dvd d 0 (a.scale c ++ t)
 | .neg F => .neg (F.substitute a)
 | .conj F G => .conj (F.substitute a) (G.substitute a)
 | .disj F G => .disj (F.substitute a) (G.substitute a)
theorem Norm.substitute_correct (F : Norm α) (a : Linear α) (z : α → ℤ) (x : ℤ) :
   (F.substitute a).holds z x ↔ F.holds z (a.eval z) := by
 induction F <;>
   simp [substitute, Expr.holds, holds, *]
def Norm.eliminate (F : Norm α) : Expr α :=
 F.candidates.foldr (fun a G => .disj (F.substitute a) G) .falsity
private theorem holds_fold (F : Norm α) (z : α → ℤ) (x : ℤ) (l : List (Linear α)) :
   (l.foldr (fun a G => Expr.disj (F.substitute a) G) .falsity).holds z x ↔
     ∃ a ∈ l, F.holds z (a.eval z) := by
 induction l <;> simp [Expr.holds, Norm.substitute_correct, *]
theorem Norm.eliminate_correct (F : Norm α) (z : α → ℤ) (x : ℤ) :
   F.eliminate.holds z x ↔ ∃ y, F.holds z y := by
 rw [eliminate, holds_fold]
 constructor
 · rintro ⟨a,_,ha⟩
   exact ⟨a.eval z,ha⟩
 · rintro ⟨y,hy⟩
   obtain ⟨a,ha,h⟩ := F.witness z y
   exact ⟨a,ha,h.mp hy⟩
def Expr.normalized (F : Expr α) : Norm α :=
 .conj (.dvd (F.product-1) 1 []) (F.normalize F.product)
theorem Expr.normalized_correct (F : Expr α) (z : α → ℤ) :
   (∃ y, F.normalized.holds z y) ↔ ∃ x, F.holds z x := by
 have hp : F.product-1+1 = F.product := by have := F.product_pos; omega
 simp only [normalized, Norm.holds, Linear.eval, List.map_nil, List.sum_nil, one_mul, add_zero, hp]
 constructor
 · rintro ⟨y,⟨x,rfl⟩,hy⟩
   exact ⟨x,(F.normalize_correct F.product_pos (dvd_refl _) z x).mp hy⟩
 · rintro ⟨x,hx⟩
   exact ⟨(F.product:ℤ)*x,⟨x,rfl⟩,
     (F.normalize_correct F.product_pos (dvd_refl _) z x).mpr hx⟩
def Expr.eliminate (F : Expr α) : Expr α := F.normalized.eliminate
theorem Expr.eliminate_correct (F : Expr α) (z : α → ℤ) (x : ℤ) :
   F.eliminate.holds z x ↔ ∃ y, F.holds z y :=
 (F.normalized.eliminate_correct z x).trans (F.normalized_correct z)
def Expr.evalBool (z : α → ℤ) (x : ℤ) : Expr α → Bool
 | .falsity => false
 | .nonneg a t => decide (0 ≤ a*x + t.eval z)
 | .dvd d a t => decide (((d+1:ℕ):ℤ) ∣ a*x + t.eval z)
 | .neg F => !(F.evalBool z x)
 | .conj F G => F.evalBool z x && G.evalBool z x
 | .disj F G => F.evalBool z x || G.evalBool z x
end PresQE
end
section
namespace PresQE
abbrev Tok (α : Type) := ℕ × (ℕ × (ℤ × Linear α))
namespace Tok
def mk (tag d : ℕ) (a : ℤ) (t : Linear α) : Tok α := (tag,d,a,t)
def op (tag : ℕ) : Tok α := mk tag 0 0 []
def tag (q : Tok α) : ℕ := q.1
def modulus (q : Tok α) : ℕ := q.2.1
def coefficient (q : Tok α) : ℤ := q.2.2.1
def affine (q : Tok α) : Linear α := q.2.2.2
@[simp] theorem tag_mk (i d : ℕ) (a : ℤ) (t : Linear α) : (mk i d a t).tag = i := rfl
@[simp] theorem modulus_mk (i d : ℕ) (a : ℤ) (t : Linear α) : (mk i d a t).modulus = d := rfl
@[simp] theorem coefficient_mk (i d : ℕ) (a : ℤ) (t : Linear α) : (mk i d a t).coefficient = a := rfl
@[simp] theorem affine_mk (i d : ℕ) (a : ℤ) (t : Linear α) : (mk i d a t).affine = t := rfl
@[simp] theorem tag_op (i : ℕ) : (op i : Tok α).tag = i := rfl
end Tok
def Expr.tokenize : Expr α → List (Tok α)
 | .falsity => [Tok.op 0]
 | .nonneg a t => [Tok.mk 1 0 a t]
 | .dvd d a t => [Tok.mk 2 d a t]
 | .neg F => F.tokenize ++ [Tok.op 3]
 | .conj F G => F.tokenize ++ G.tokenize ++ [Tok.op 4]
 | .disj F G => F.tokenize ++ G.tokenize ++ [Tok.op 5]
def Norm.tokenize : Norm α → List (Tok α)
 | .falsity => [Tok.op 0]
 | .constant t => [Tok.mk 1 0 0 t]
 | .cut t => [Tok.mk 6 0 0 t]
 | .dvd d a t => [Tok.mk 2 d a t]
 | .neg F => F.tokenize ++ [Tok.op 3]
 | .conj F G => F.tokenize ++ G.tokenize ++ [Tok.op 4]
 | .disj F G => F.tokenize ++ G.tokenize ++ [Tok.op 5]
def Tok.productFactor (q : Tok α) : ℕ :=
 if q.tag = 1 then max 1 q.coefficient.natAbs else 1
def Tok.periodFactor (q : Tok α) : ℕ :=
 if q.tag = 2 then q.modulus+1 else 1
def prodFold (f : Tok α → ℕ) (s : List (Tok α)) : ℕ :=
 s.foldr (fun q n => f q*n) 1
private theorem prodFold_append (f : Tok α → ℕ) (s t : List (Tok α)) :
   prodFold f (s++t) = prodFold f s * prodFold f t := by
 induction s with
 | nil => simp [prodFold]
 | cons a s ih =>
   change f a * prodFold f (s++t) = (f a * prodFold f s) * prodFold f t
   rw [ih, Nat.mul_assoc]
@[simp] private theorem prodFold_single (f : Tok α → ℕ) (q : Tok α) :
   prodFold f [q] = f q := by simp [prodFold]
theorem Expr.tokenProduct (F : Expr α) :
   prodFold Tok.productFactor F.tokenize = F.product := by
 induction F <;> simp [tokenize, prodFold_append, Tok.productFactor, product, *]
theorem Norm.tokenPeriod (F : Norm α) :
   prodFold Tok.periodFactor F.tokenize = F.period := by
 induction F <;> simp [tokenize, prodFold_append, Tok.periodFactor, period, *]
def Tok.normalize (L : ℕ) (q : Tok α) : List (Tok α) :=
 if q.tag = 1 then
   if q.coefficient = 0 then [Tok.mk 1 0 0 q.affine]
   else if 0 < q.coefficient then
     [Tok.mk 6 0 0 (q.affine.scale (-(L / q.coefficient.natAbs:ℕ):ℤ))]
   else
     [Tok.mk 6 0 0 (q.affine.scale (L / q.coefficient.natAbs:ℕ) ++ Linear.lit 1), Tok.op 3]
 else if q.tag = 2 then
   [Tok.mk 2 (L*(q.modulus+1)-1) q.coefficient (q.affine.scale L)]
 else [q]
def rawNormalize (L : ℕ) (s : List (Tok α)) : List (Tok α) :=
 s.flatMap (Tok.normalize L)
theorem Expr.tokenNormalize (F : Expr α) (L : ℕ) :
   rawNormalize L F.tokenize = (F.normalize L).tokenize := by
 induction F <;> simp_all [tokenize, Norm.tokenize, rawNormalize, Tok.normalize, normalize]
 rename_i a t
 by_cases ha : a = 0 <;> by_cases hp : 0 < a <;> simp [ha, hp, Norm.tokenize]
def rawNormalized (s : List (Tok α)) : List (Tok α) :=
 let L := prodFold Tok.productFactor s
 Tok.mk 2 (L-1) 1 [] :: (rawNormalize L s ++ [Tok.op 4])
theorem Expr.tokenNormalized (F : Expr α) :
   rawNormalized F.tokenize = F.normalized.tokenize := by
 simp [rawNormalized, normalized, Norm.tokenize, tokenProduct, tokenNormalize]
def Tok.getCut (q : Tok α) : Option (Linear α) :=
 if q.tag = 6 then some q.affine else none
def rawCuts (s : List (Tok α)) : List (Linear α) :=
 s.filterMap Tok.getCut
theorem Norm.tokenCuts (F : Norm α) : rawCuts F.tokenize = F.cuts := by
 induction F <;> simp_all [rawCuts, tokenize, cuts, Tok.getCut]
def mkCandidates (R : ℕ) (C : List (Linear α)) : List (Linear α) :=
 ((List.range R).map (fun (r : ℕ) => Linear.lit (r:ℤ))) ++
 (C.flatMap fun t => (List.range R).flatMap fun (r : ℕ) =>
   [t ++ Linear.lit r, t ++ Linear.lit (-(r:ℤ)-1)])
def rawCandidates (s : List (Tok α)) : List (Linear α) :=
 mkCandidates (prodFold Tok.periodFactor s) (rawCuts s)
theorem Norm.tokenCandidates (F : Norm α) :
   rawCandidates F.tokenize = F.candidates := by
 rw [rawCandidates, F.tokenPeriod, F.tokenCuts]
 rfl
def Tok.substitute (a : Linear α) (q : Tok α) : Tok α :=
 if q.tag = 6 then Tok.mk 1 0 0 (a ++ q.affine.scale (-1))
 else if q.tag = 2 then Tok.mk 2 q.modulus 0 (a.scale q.coefficient ++ q.affine)
 else q
def rawSubst (a : Linear α) (s : List (Tok α)) : List (Tok α) :=
 s.map (Tok.substitute a)
theorem Norm.tokenSubst (F : Norm α) (a : Linear α) :
   rawSubst a F.tokenize = (F.substitute a).tokenize := by
 induction F <;> simp_all [rawSubst, Tok.substitute, tokenize, Expr.tokenize, substitute]
def rawNormEliminate (s : List (Tok α)) : List (Tok α) :=
 (rawCandidates s).foldr (fun a out => rawSubst a s ++ out ++ [Tok.op 5]) [Tok.op 0]
private theorem Norm.tokenFold (F : Norm α) (C : List (Linear α)) :
   C.foldr (fun a out => rawSubst a F.tokenize ++ out ++ [Tok.op 5]) [Tok.op 0] =
   (C.foldr (fun a out => Expr.disj (F.substitute a) out) Expr.falsity).tokenize := by
 induction C with
 | nil => rfl
 | cons a C ih =>
   simp only [List.foldr_cons, Expr.tokenize]
   rw [ih,F.tokenSubst]
theorem Norm.tokenEliminate (F : Norm α) :
   rawNormEliminate F.tokenize = F.eliminate.tokenize := by
 rw [rawNormEliminate, F.tokenCandidates]
 exact F.tokenFold F.candidates
def rawEliminate (s : List (Tok α)) : List (Tok α) :=
 rawNormEliminate (rawNormalized s)
theorem Expr.tokenEliminate (F : Expr α) :
   rawEliminate F.tokenize = F.eliminate.tokenize := by
 rw [rawEliminate,F.tokenNormalized,F.normalized.tokenEliminate]
 rfl
namespace RawCompiler
open RadixRaw
variable {α : Type} [Primcodable α]
private theorem onePR {β γ : Type} [Primcodable β] [Primcodable γ]
   {f : β → γ} (h : Primrec f) : Primrec (fun z => [f z]) :=
 Primrec.list_cons.comp h (Primrec.const [])
private theorem twoPR {β γ : Type} [Primcodable β] [Primcodable γ]
   {f g : β → γ} (hf : Primrec f) (hg : Primrec g) :
   Primrec (fun z => [f z,g z]) :=
 Primrec.list_cons.comp hf (onePR hg)
private theorem tagPR : Primrec (Tok.tag : (Tok α) → ℕ) := Primrec.fst
private theorem modulusPR : Primrec (Tok.modulus : (Tok α) → ℕ) := Primrec.fst.comp Primrec.snd
private theorem coeffPR : Primrec (Tok.coefficient : (Tok α) → ℤ) :=
 Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
private theorem affinePR : Primrec (Tok.affine : (Tok α) → (Linear α)) :=
 Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
private theorem tokPR {β : Type} [Primcodable β]
   {i d : β → ℕ} {a : β → ℤ} {t : β → (Linear α)}
   (hi : Primrec i) (hd : Primrec d) (ha : Primrec a) (ht : Primrec t) :
   Primrec (fun x => Tok.mk (i x) (d x) (a x) (t x)) :=
 hi.pair (hd.pair (ha.pair ht))
private theorem scalePR : Primrec₂ (Linear.scale : ℤ → (Linear α) → (Linear α)) := by
 exact (Primrec.list_map Primrec.snd
   ((int_mul_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
     (Primrec.snd.comp Primrec.snd)).to₂).to₂
private theorem litPR : Primrec (Linear.lit : ℤ → (Linear α)) :=
 onePR (Primrec.id.pair (Primrec.const none))
private theorem positivePR : PrimrecPred (fun z : ℤ => 0 < z) := by
 refine (Primrec.nat_lt.comp (Primrec.snd.comp components_primrec)
   (Primrec.fst.comp components_primrec)).of_eq ?_
 intro z
 have hz := components_eq z
 omega
private theorem factorPR : Primrec (Tok.productFactor : (Tok α) → ℕ) :=
 Primrec.ite (Primrec.eq.comp tagPR (Primrec.const 1))
   (Primrec.nat_max.comp (Primrec.const 1) (int_natAbs_primrec.comp coeffPR))
   (Primrec.const 1)
private theorem periodFactorPR : Primrec (Tok.periodFactor : (Tok α) → ℕ) :=
 Primrec.ite (Primrec.eq.comp tagPR (Primrec.const 2))
   (Primrec.succ.comp modulusPR) (Primrec.const 1)
private theorem prodFoldPR {f : (Tok α) → ℕ} (hf : Primrec f) : Primrec (prodFold f) :=
 Primrec.list_foldr Primrec.id (Primrec.const 1)
   (Primrec.nat_mul.comp (hf.comp (Primrec.fst.comp Primrec.snd))
     (Primrec.snd.comp Primrec.snd)).to₂
private theorem tokNormalizePR :
   Primrec (fun z : ℕ × (Tok α) => Tok.normalize z.1 z.2) := by
 have pa : Primrec (fun z : ℕ × (Tok α) => z.2.coefficient) := coeffPR.comp Primrec.snd
 have pt : Primrec (fun z : ℕ × (Tok α) => z.2.affine) := affinePR.comp Primrec.snd
 have pg : Primrec (fun z : ℕ × (Tok α) => z.2.tag) := tagPR.comp Primrec.snd
 have pd : Primrec (fun z : ℕ × (Tok α) => z.2.modulus) := modulusPR.comp Primrec.snd
 have pf : Primrec (fun z : ℕ × (Tok α) => ((z.1 / z.2.coefficient.natAbs : ℕ):ℤ)) :=
   int_ofNat_primrec.comp (Primrec.nat_div.comp Primrec.fst (int_natAbs_primrec.comp pa))
 have pd' : Primrec (fun z : ℕ × (Tok α) => z.1 * (z.2.modulus+1)-1) :=
   Primrec.nat_sub.comp (Primrec.nat_mul.comp Primrec.fst (Primrec.succ.comp pd)) (Primrec.const 1)
 exact Primrec.ite (Primrec.eq.comp pg (Primrec.const 1))
   (Primrec.ite (Primrec.eq.comp pa (Primrec.const 0))
     (onePR (tokPR (Primrec.const 1) (Primrec.const 0) (Primrec.const 0) pt))
     (Primrec.ite (positivePR.comp pa)
       (onePR (tokPR (Primrec.const 6) (Primrec.const 0) (Primrec.const 0)
         (scalePR.comp (int_neg_primrec.comp pf) pt)))
       (twoPR (tokPR (Primrec.const 6) (Primrec.const 0) (Primrec.const 0)
         (Primrec.list_append.comp (scalePR.comp pf pt) (Primrec.const (Linear.lit 1))))
         (Primrec.const (Tok.op 3)))))
   (Primrec.ite (Primrec.eq.comp pg (Primrec.const 2))
     (onePR (tokPR (Primrec.const 2) pd' pa
       (scalePR.comp (int_ofNat_primrec.comp Primrec.fst) pt)))
     (onePR Primrec.snd))
private theorem rawNormalizePR : Primrec₂ (rawNormalize : ℕ → List (Tok α) → List (Tok α)) :=
 (Primrec.list_flatMap Primrec.snd
   (tokNormalizePR.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).to₂
private theorem rawNormalizedPR : Primrec (rawNormalized : List (Tok α) → List (Tok α)) := by
 have L : Primrec (prodFold (α := α) Tok.productFactor) := prodFoldPR factorPR
 exact Primrec.list_cons.comp
   (tokPR (Primrec.const 2) (Primrec.nat_sub.comp L (Primrec.const 1)) (Primrec.const 1)
     (Primrec.const []))
   (Primrec.list_append.comp (rawNormalizePR.comp L Primrec.id) (Primrec.const [Tok.op 4]))
private theorem rawCutsPR : Primrec (rawCuts : List (Tok α) → List (Linear α)) := by
 have h : Primrec (Tok.getCut : (Tok α) → Option (Linear α)) :=
   Primrec.ite (Primrec.eq.comp tagPR (Primrec.const 6))
     (Primrec.option_some.comp affinePR) (Primrec.const none)
 exact Primrec.listFilterMap Primrec.id (h.comp Primrec.snd).to₂
private theorem mkCandidatesPR : Primrec₂ (mkCandidates : ℕ → List (Linear α) → List (Linear α)) := by
 have r : Primrec (fun z : ℕ × List (Linear α) => List.range z.1) :=
   Primrec.list_range.comp Primrec.fst
 have litr : Primrec (fun z : (ℕ × List (Linear α)) × ℕ => (Linear.lit (z.2:ℤ) : (Linear α))) :=
   litPR.comp (int_ofNat_primrec.comp Primrec.snd)
 have base : Primrec (fun z : ℕ × List (Linear α) => (List.range z.1).map (fun i : ℕ => (Linear.lit (i:ℤ) : (Linear α)))) :=
   Primrec.list_map r litr.to₂
 have pairNear : Primrec (fun z : (Linear α) × ℕ =>
     [z.1 ++ Linear.lit (z.2:ℤ), z.1 ++ Linear.lit (-(z.2:ℤ)-1)]) :=
   twoPR (Primrec.list_append.comp Primrec.fst (litPR.comp (int_ofNat_primrec.comp Primrec.snd)))
     (Primrec.list_append.comp Primrec.fst
       (litPR.comp (int_add_primrec.comp (int_neg_primrec.comp (int_ofNat_primrec.comp Primrec.snd))
         (Primrec.const (-1)))))
 have near : Primrec (fun z : (ℕ × List (Linear α)) × (Linear α) =>
     (List.range z.1.1).flatMap (fun i : ℕ =>
       [z.2 ++ Linear.lit (i:ℤ), z.2 ++ Linear.lit (-(i:ℤ)-1)])) :=
   Primrec.list_flatMap (r.comp Primrec.fst)
     (pairNear.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
 exact (Primrec.list_append.comp base (Primrec.list_flatMap Primrec.snd near.to₂)).to₂
private theorem rawCandidatesPR : Primrec (rawCandidates : List (Tok α) → List (Linear α)) :=
 mkCandidatesPR.comp (prodFoldPR periodFactorPR) rawCutsPR
private theorem tokSubstitutePR :
   Primrec (fun z : (Linear α) × (Tok α) => Tok.substitute z.1 z.2) := by
 have pa : Primrec (fun z : (Linear α) × (Tok α) => z.2.coefficient) := coeffPR.comp Primrec.snd
 have pt : Primrec (fun z : (Linear α) × (Tok α) => z.2.affine) := affinePR.comp Primrec.snd
 have pg : Primrec (fun z : (Linear α) × (Tok α) => z.2.tag) := tagPR.comp Primrec.snd
 have pd : Primrec (fun z : (Linear α) × (Tok α) => z.2.modulus) := modulusPR.comp Primrec.snd
 exact Primrec.ite (Primrec.eq.comp pg (Primrec.const 6))
   (tokPR (Primrec.const 1) (Primrec.const 0) (Primrec.const 0)
     (Primrec.list_append.comp Primrec.fst (scalePR.comp (Primrec.const (-1)) pt)))
   (Primrec.ite (Primrec.eq.comp pg (Primrec.const 2))
     (tokPR (Primrec.const 2) pd (Primrec.const 0)
       (Primrec.list_append.comp (scalePR.comp pa Primrec.fst) pt))
     Primrec.snd)
private theorem rawSubstPR : Primrec₂ (rawSubst : (Linear α) → List (Tok α) → List (Tok α)) :=
 (Primrec.list_map Primrec.snd
   (tokSubstitutePR.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).to₂
private theorem rawNormEliminatePR :
   Primrec (rawNormEliminate : List (Tok α) → List (Tok α)) :=
 Primrec.list_foldr rawCandidatesPR (Primrec.const [Tok.op 0])
   (Primrec.list_append.comp
     (Primrec.list_append.comp (rawSubstPR.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
       (Primrec.snd.comp Primrec.snd))
     (Primrec.const [Tok.op 5])).to₂
theorem rawEliminate_primrec : Primrec (rawEliminate : List (Tok α) → List (Tok α)) :=
 rawNormEliminatePR.comp rawNormalizedPR
end RawCompiler
end PresQE
end
section
namespace PresQE
def Linear.relabel (f : α → β) (t : Linear α) : Linear β :=
 t.map (fun (c,u) => (c,u.map f))
@[simp] theorem Linear.relabel_nil (f : α → β) : Linear.relabel f ([] : Linear α) = [] := rfl
@[simp] theorem Linear.relabel_lit (f : α → β) (c : ℤ) : (Linear.lit c).relabel f = Linear.lit c := rfl
@[simp] theorem Linear.relabel_append (f : α → β) (A B : Linear α) :
   (A++B).relabel f = A.relabel f ++ B.relabel f := by simp [relabel]
@[simp] theorem Linear.relabel_scale (f : α → β) (c : ℤ) (A : Linear α) :
   (A.scale c).relabel f = (A.relabel f).scale c := by
 simp [relabel,scale,List.map_map,Function.comp_def]
@[simp] theorem Linear.eval_relabel (f : α → β) (z : β → ℤ) (A : Linear α) :
   (A.relabel f).eval z = A.eval (z ∘ f) := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c, u⟩
   cases u <;> simp [relabel,eval,Function.comp_def] at ih ⊢
def Expr.relabel (f : α → β) : Expr α → Expr β
 | .falsity => .falsity
 | .nonneg a t => .nonneg a (t.relabel f)
 | .dvd d a t => .dvd d a (t.relabel f)
 | .neg F => .neg (F.relabel f)
 | .conj F G => .conj (F.relabel f) (G.relabel f)
 | .disj F G => .disj (F.relabel f) (G.relabel f)
def Tok.relabel (f : α → β) (q : Tok α) : Tok β :=
 Tok.mk q.tag q.modulus q.coefficient (q.affine.relabel f)
@[simp] theorem Tok.relabel_mk (f : α → β) (i d : ℕ) (c : ℤ) (A : Linear α) :
   (Tok.mk i d c A).relabel f = Tok.mk i d c (A.relabel f) := rfl
@[simp] theorem Tok.relabel_op (f : α → β) (i : ℕ) :
   (Tok.op i : Tok α).relabel f = (Tok.op i : Tok β) := rfl
def Norm.relabel (f : α → β) : Norm α → Norm β
 | .falsity => .falsity
 | .constant t => .constant (t.relabel f)
 | .cut t => .cut (t.relabel f)
 | .dvd d a t => .dvd d a (t.relabel f)
 | .neg F => .neg (F.relabel f)
 | .conj F G => .conj (F.relabel f) (G.relabel f)
 | .disj F G => .disj (F.relabel f) (G.relabel f)
@[simp] theorem Expr.product_relabel (F : Expr α) (f : α → β) :
   (F.relabel f).product = F.product := by
 induction F <;> simp [relabel, product, *]
theorem Expr.normalize_relabel (F : Expr α) (f : α → β) (L : ℕ) :
   (F.relabel f).normalize L = (F.normalize L).relabel f := by
 induction F <;> simp [relabel, Norm.relabel, normalize, *]
 rename_i a t
 by_cases ha : a = 0 <;> by_cases hp : 0 < a <;> simp [ha, hp, Norm.relabel]
theorem Expr.normalized_relabel (F : Expr α) (f : α → β) :
   (F.relabel f).normalized = F.normalized.relabel f := by
 simp [normalized, Norm.relabel, normalize_relabel]
@[simp] theorem Norm.period_relabel (F : Norm α) (f : α → β) :
   (F.relabel f).period = F.period := by
 induction F <;> simp [relabel, period, *]
theorem Norm.cuts_relabel (F : Norm α) (f : α → β) :
   (F.relabel f).cuts = F.cuts.map (Linear.relabel f) := by
 induction F <;> simp [relabel, cuts, *]
theorem Norm.candidates_relabel (F : Norm α) (f : α → β) :
   (F.relabel f).candidates = F.candidates.map (Linear.relabel f) := by
 simp [candidates, cuts_relabel, List.map_map, List.map_flatMap, List.flatMap_map,
   Function.comp_def]
theorem Norm.substitute_relabel (F : Norm α) (a : Linear α) (f : α → β) :
   (F.relabel f).substitute (a.relabel f) = (F.substitute a).relabel f := by
 induction F <;> simp [relabel, substitute, Expr.relabel, *]
private theorem Norm.fold_relabel (F : Norm α) (C : List (Linear α)) (f : α → β) :
   (C.map (Linear.relabel f)).foldr
     (fun a G => Expr.disj ((F.relabel f).substitute a) G) .falsity =
   (C.foldr (fun a G => Expr.disj (F.substitute a) G) .falsity).relabel f := by
 induction C with
 | nil => rfl
 | cons a C ih =>
   simp only [List.map_cons,List.foldr_cons,Expr.relabel,F.substitute_relabel,ih]
theorem Norm.eliminate_relabel (F : Norm α) (f : α → β) :
   (F.relabel f).eliminate = F.eliminate.relabel f := by
 simp only [eliminate,candidates_relabel,F.fold_relabel]
theorem Expr.eliminate_relabel (F : Expr α) (f : α → β) :
   (F.relabel f).eliminate = F.eliminate.relabel f := by
 rw [eliminate,normalized_relabel,Norm.eliminate_relabel]
 rfl
namespace RawIndex
def isSlot (s : ℕ) : Prop := s.unpair.1 = 1 ∨ s.unpair.1 = 2
instance (s : ℕ) : Decidable (isSlot s) := inferInstanceAs
 (Decidable (s.unpair.1 = 1 ∨ s.unpair.1 = 2))
end RawIndex
end PresQE
end
section
namespace FixedPowerCover
theorem bounded_power_period (p m : ℕ) (hm : 0 < m) :
   ∃ start period : ℕ, start ≤ m ∧ 0 < period ∧ period ≤ m ∧
     ∀ k ≥ start, p^(k+period)%m = p^k%m := by
 let f : Fin (m+1) → Fin m := fun i => ⟨p^(i:ℕ)%m,Nat.mod_lt _ hm⟩
 obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
 have pair (u v : Fin (m+1)) (huv : (u:ℕ) < (v:ℕ)) (h : f u = f v) :
     ∃ start period : ℕ, start ≤ m ∧ 0 < period ∧ period ≤ m ∧
       ∀ k ≥ start, p^(k+period)%m = p^k%m := by
   let start : ℕ := u
   let period : ℕ := (v:ℕ)-u
   have hv : (v:ℕ) ≤ m := by simpa only [Nat.lt_succ_iff] using v.isLt
   have hu : start ≤ m := (Nat.le_of_lt huv).trans hv
   have hp0 : 0<period := Nat.sub_pos_of_lt huv
   have hp1 : period≤m := (Nat.sub_le _ _).trans hv
   have hpow : p^start%m = p^(v:ℕ)%m := congrArg Fin.val h
   refine ⟨start,period,hu,hp0,hp1,?_⟩
   intro k hk
   let s := k-start
   have h1 : start+s=k := by
     dsimp [s]
     omega
   have h2 : (v:ℕ)+s=k+period := by
     dsimp [s,start,period] at *
     omega
   have hc := congrArg (fun t : ℕ => (p^s*t)%m) hpow
   simpa only [Nat.mul_mod_mod,← pow_add,add_comm s start,
     add_comm s (v:ℕ),h1,h2] using hc.symm
 rcases lt_or_gt_of_ne (fun h : (i:ℕ) = j => hij (Fin.ext h)) with hijlt | hijgt
 · exact pair i j hijlt he
 · exact pair j i hijgt he.symm
private theorem period_multiple (p m start period : ℕ)
   (hperiod : ∀ k ≥ start, p^(k+period)%m = p^k%m) (k : ℕ)
   (hk : start ≤ k) (q : ℕ) :
   p^(k+period*q)%m = p^k%m := by
 induction q with
 | zero => simp
 | succ q ih =>
   rw [Nat.mul_succ, ←Nat.add_assoc, hperiod _ (by omega), ih]
theorem factorial_power_period (p m : ℕ) (hm : 0<m) :
   ∀ k ≥ m, p^(k+m.factorial)%m = p^k%m := by
 obtain ⟨start,period,hs,hp,hpm,hrel⟩ := bounded_power_period p m hm
 obtain ⟨q,hq⟩ := Nat.dvd_factorial hp hpm
 intro k hk
 rw [hq]
 exact period_multiple p m start period hrel k (hs.trans hk) q
theorem power_mod_tail_representative (p m : ℕ) (hm : 0<m) (k : ℕ) (hk : m≤k) :
   p^k%m = p^(m+(k-m)%m.factorial)%m := by
 let r := m+(k-m)%m.factorial
 let q := (k-m)/m.factorial
 have hr : m ≤ r := Nat.le_add_right _ _
 have dk : r+m.factorial*q=k := by
   dsimp [r,q]
   rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hk]
 have hh := period_multiple p m m m.factorial
   (factorial_power_period p m hm) r hr q
 rwa [dk] at hh
end FixedPowerCover
end
section
namespace FixedPowerCover
private lemma int_lower_natAbs (a : ℤ) : -(a.natAbs : ℤ) ≤ a := by
 have h := Int.le_natAbs (a := -a)
 rw [Int.natAbs_neg] at h
 omega
theorem dominated_by_coefficient (A R S Q : ℤ)
   (hQ : 0 < Q) (hA : A ≠ 0)
   (hR : 4*(R.natAbs : ℤ) ≤ Q) (hS : 2*(S.natAbs : ℤ) ≤ Q) :
   (A*Q+R+S < 0 ↔ A < 0) ∧ A*Q+R+S ≠ 0 := by
 rcases lt_or_gt_of_ne hA with hneg | hpos
 · have hA' : A ≤ -1 := by omega
   have hprod : A*Q ≤ -Q := by
     simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hA' hQ.le
   have htot : A*Q+R+S < 0 := by
     linarith only [hprod,hR,hS,hQ,Int.le_natAbs (a := R),Int.le_natAbs (a := S)]
   exact ⟨iff_of_true htot hneg, htot.ne⟩
 · have hA' : 1 ≤ A := by omega
   have hprod : Q ≤ A*Q := by
     simpa only [one_mul] using mul_le_mul_of_nonneg_right hA' hQ.le
   have htot : 0 < A*Q+R+S := by
     linarith only [hprod,hR,hS,hQ,int_lower_natAbs R,int_lower_natAbs S]
   exact ⟨iff_of_false (not_lt_of_ge htot.le) (not_lt_of_ge hpos.le), htot.ne'⟩
theorem dominated_by_parameter (A R S Q : ℤ)
   (hQ : 0 < Q) (hR : 4*(R.natAbs : ℤ) ≤ Q)
   (hS : ((A.natAbs : ℤ)+1)*Q ≤ (S.natAbs : ℤ)) :
   (A*Q+R+S < 0 ↔ S < 0) ∧ A*Q+R+S ≠ 0 := by
 have hn : (0 : ℤ) ≤ A.natAbs := Int.natCast_nonneg _
 have hpos : 0 < (S.natAbs : ℤ) :=
   (mul_pos (by omega : 0 < (A.natAbs : ℤ)+1) hQ).trans_le hS
 have hs : S ≠ 0 := by rintro rfl; simp at hpos
 rcases lt_or_gt_of_ne hs with hsneg | hspos
 · have hSa : (S.natAbs : ℤ) = -S := Int.ofNat_natAbs_of_nonpos hsneg.le
   have hprod := mul_le_mul_of_nonneg_right (Int.le_natAbs (a:=A)) hQ.le
   rw [hSa,add_mul,one_mul] at hS
   have htot : A*Q+R+S < 0 := by
     linarith only [hS,hR,hQ,hprod,Int.le_natAbs (a := R)]
   exact ⟨iff_of_true htot hsneg, htot.ne⟩
 · have hSa : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg hspos.le
   have hprod := mul_le_mul_of_nonneg_right (int_lower_natAbs A) hQ.le
   rw [neg_mul] at hprod
   rw [hSa,add_mul,one_mul] at hS
   have htot : 0 < A*Q+R+S := by
     linarith only [hS,hR,hQ,hprod,int_lower_natAbs R]
   exact ⟨iff_of_false (not_lt_of_ge htot.le) (not_lt_of_ge hspos.le), htot.ne'⟩
def logGuard (p : ℕ) (S : ℤ) (k : ℕ) : Prop :=
 (S=0 ∧ k=0) ∨ (S≠0 ∧ p^k ≤ S.natAbs ∧ S.natAbs < p^(k+1))
theorem logGuard_iff (p : ℕ) (hp : 1<p) (S : ℤ) (k : ℕ) :
   logGuard p S k ↔ k = Nat.log p S.natAbs := by
 by_cases h : S=0
 · simp [logGuard,h]
 have hn : S.natAbs ≠ 0 := Nat.ne_of_gt (Int.natAbs_pos.mpr h)
 simp only [logGuard,h,ne_eq,not_false_eq_true,false_and,false_or,true_and]
 exact ((Nat.log_eq_iff (Or.inr ⟨hp,hn⟩)).symm).trans eq_comm
end FixedPowerCover
end
section
namespace R11LogicComb
private theorem square_two (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
 obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n-4, by omega⟩
 induction k with
 | zero => decide
 | succ k ih =>
   have hg : (k+4+1)^2 ≤ 2*(k+4)^2 := by
     have hm : 4*(k+4) ≤ (k+4)*(k+4) :=
       Nat.mul_le_mul_right _ (by omega)
     nlinarith only [hm, show 4 ≤ k+4 by omega]
   calc
     (k+1+4)^2 = (k+4+1)^2 := by ring
     _ ≤ 2*(k+4)^2 := hg
     _ ≤ 2*2^(k+4) := Nat.mul_le_mul_left _ (ih (by omega))
     _ = 2^(k+1+4) := by rw [show k+1+4=k+4+1 by omega, pow_succ]; ring
def gap (B : ℕ) : ℕ := 8*B+8
theorem tail_bound (p B x : ℕ) (hp : 2≤p) (hx : gap B≤x) :
   4*(B*x+B*p^(x-gap B)) ≤ p^x := by
 have h1 : 8*(B*x) ≤ p^x := calc
   _ = (8*B)*x := by ring
   _ ≤ x*x := Nat.mul_le_mul_right _ (by dsimp [gap] at hx; omega)
   _ = x^2 := by ring
   _ ≤ 2^x := square_two _ (by dsimp [gap] at hx; omega)
   _ ≤ p^x := Nat.pow_le_pow_left hp _
 have hg : 8*B ≤ p^gap B := by
   have h : 8*B ≤ gap B := by dsimp [gap]; omega
   exact h.trans ((gap B).lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _))
 have h2 : 8*(B*p^(x-gap B)) ≤ p^x := calc
   _ = (8*B)*p^(x-gap B) := by ring
   _ ≤ p^gap B * p^(x-gap B) := Nat.mul_le_mul_right _ hg
   _ = p^x := by rw [←pow_add, show gap B+(x-gap B)=x by omega]
 omega
end R11LogicComb
namespace RadixElim.Flat
namespace PowerRemove
variable {m : ℕ}
def isPow (x : Fin m) : Symbol m → Bool
 | .powAbs y => decide (y=x)
 | _ => false
def NoPow (x : Fin m) (A : LTerm m) : Prop :=
 ∀ t ∈ A, isPow x t.2 = false
def strip (x : Fin m) (A : LTerm m) : LTerm m :=
 A.filter fun t => !isPow x t.2
def coeff (x : Fin m) (A : LTerm m) : ℤ :=
 (A.map fun t => if isPow x t.2 then t.1 else 0).sum
def mul (c : ℤ) (A : LTerm m) : LTerm m := A.map fun t => (c*t.1,t.2)
def diff (A B : LTerm m) : LTerm m := A ++ mul (-1) B
def powTerm (c : ℤ) (j : Fin m) : LTerm m := [(c,.powAbs j)]
def FormNoPow (x : Fin m) : Form m → Prop
 | .eq A B | .lt A B => NoPow x A ∧ NoPow x B
 | .dvd _ A => NoPow x A
 | .falsity => True
 | .neg F => FormNoPow x F
 | .conj F G | .disj F G => FormNoPow x F ∧ FormNoPow x G
 | .some _ => False
@[simp] theorem strip_noPow (x : Fin m) (A : LTerm m) : NoPow x (strip x A) := by
 intro t ht
 simpa only [Bool.not_eq_true'] using (List.mem_filter.mp ht).2
@[simp] theorem noPow_nil (x : Fin m) : NoPow x ([] : LTerm m) := by simp [NoPow]
@[simp] theorem noPow_append (x : Fin m) (A B : LTerm m) :
   NoPow x (A++B) ↔ NoPow x A ∧ NoPow x B := by
 simp only [NoPow,List.mem_append,or_imp,forall_and]
@[simp] theorem noPow_mul (x : Fin m) (c : ℤ) (A : LTerm m) :
   NoPow x (mul c A) ↔ NoPow x A := by
 constructor
 · intro h t ht
   exact h (c*t.1,t.2) (List.mem_map.mpr ⟨t,ht,rfl⟩)
 · intro h t ht
   obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
   exact h w hw
@[simp] theorem noPow_powTerm (x j : Fin m) (c : ℤ) : NoPow x (powTerm c j) ↔ j ≠ x := by
 simp [NoPow,powTerm,isPow]
@[simp] theorem noPow_var (x j : Fin m) : NoPow x (var j) := by
 simp [NoPow,var,isPow]
@[simp] theorem noPow_cnst (x : Fin m) (c : ℤ) : NoPow x (cnst c) := by
 simp [NoPow,cnst,isPow]
@[simp] theorem eval_append (p : ℕ) (z : Fin m → ℕ) (A B : LTerm m) :
   neval p z (A++B) = neval p z A + neval p z B := by
 simp [neval,List.sum_append]
@[simp] theorem eval_mul (p : ℕ) (z : Fin m → ℕ) (c : ℤ) (A : LTerm m) :
   neval p z (mul c A) = c * neval p z A := by
 induction A with
 | nil => simp [mul,neval]
 | cons a L ih =>
     simp only [mul,neval,List.map_cons,List.sum_cons,← mul_assoc,mul_add] at ih ⊢
     rw [ih]
@[simp] theorem eval_diff (p : ℕ) (z : Fin m → ℕ) (A B : LTerm m) :
   neval p z (diff A B) = neval p z A - neval p z B := by simp [diff,sub_eq_add_neg]
@[simp] theorem eval_powTerm (p : ℕ) (z : Fin m → ℕ) (c : ℤ) (j : Fin m) :
   neval p z (powTerm c j) = c * (p:ℤ)^(z j) := by simp [powTerm,neval,nval]
@[simp] theorem eval_var (p : ℕ) (z : Fin m → ℕ) (j : Fin m) : neval p z (var j) = z j := by
 simp [var,neval,nval]
@[simp] theorem eval_cnst (p : ℕ) (z : Fin m → ℕ) (c : ℤ) : neval p z (cnst c) = c := by
 simp [cnst,neval,nval]
theorem strip_decomposition (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (A : LTerm m) :
   neval p z A = coeff x A * (p:ℤ)^(z x) + neval p z (strip x A) := by
 induction A with
 | nil => simp [coeff,strip,neval]
 | cons a L ih =>
     rcases a with ⟨c,s⟩
     cases s with
     | v i =>
       simp [coeff,strip,neval,nval,isPow,List.filter_cons] at ih ⊢
       linarith only [ih]
     | one =>
       simp [coeff,strip,neval,nval,isPow,List.filter_cons] at ih ⊢
       linarith only [ih]
     | powAbs i =>
       by_cases he : i=x
       · subst i
         simp [coeff,strip,neval,nval,isPow,List.filter_cons,add_mul] at ih ⊢
         linarith only [ih]
       · simp [coeff,strip,neval,nval,isPow,List.filter_cons,he] at ih ⊢
         linarith only [ih]
def replace (x : Fin m) (A T : LTerm m) : LTerm m :=
 mul (coeff x A) T ++ strip x A
theorem replace_noPow (x : Fin m) (A T : LTerm m) (hT : NoPow x T) :
   NoPow x (replace x A T) := by simp [replace,hT]
theorem replace_correct (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (A T : LTerm m)
   (hT : neval p z T=(p:ℤ)^(z x)) : neval p z (replace x A T)=neval p z A := by
 rw [replace,eval_append,eval_mul,hT,←strip_decomposition]
def replaceScaled (c : ℤ) (x : Fin m) (A T : LTerm m) : LTerm m :=
 mul (coeff x A) T ++ mul c (strip x A)
theorem replaceScaled_noPow (c : ℤ) (x : Fin m) (A T : LTerm m) (hT : NoPow x T) :
   NoPow x (replaceScaled c x A T) := by simp [replaceScaled,hT]
theorem replaceScaled_correct (p : ℕ) (z : Fin m → ℕ) (c : ℤ) (x : Fin m) (A T : LTerm m)
   (hT : neval p z T=c*(p:ℤ)^(z x)) : neval p z (replaceScaled c x A T)=c*neval p z A := by
 rw [replaceScaled,eval_append,eval_mul,eval_mul,hT,strip_decomposition p z x A]
 ring
def isBound (b : Fin m → Bool) : Symbol m → Bool
 | .v i | .powAbs i => b i
 | .one => false
def select (b : Fin m → Bool) (A : LTerm m) : LTerm m := A.filter fun t => isBound b t.2
def external (b : Fin m → Bool) (A : LTerm m) : LTerm m := A.filter fun t => !isBound b t.2
theorem select_external (p : ℕ) (z : Fin m → ℕ) (b : Fin m → Bool) (A : LTerm m) :
   neval p z A = neval p z (select b A) + neval p z (external b A) := by
 induction A with
 | nil => simp [neval,select,external]
 | cons a L ih =>
     cases h : isBound b a.2 <;>
       simp [neval,select,external,List.filter_cons,h] at ih ⊢ <;>
       linarith only [ih]
theorem external_agrees (p : ℕ) (z w : Fin m → ℕ) (b : Fin m → Bool) (A : LTerm m)
   (h : ∀ i, b i = false → z i = w i) :
   neval p z (external b A) = neval p w (external b A) := by
 unfold neval
 congr 1
 refine List.map_congr_left ?_
 rintro ⟨c,s⟩ ht
 have hs : isBound b s = false := by
   simpa only [Bool.not_eq_true'] using (List.mem_filter.mp ht).2
 cases s with
 | v i => simpa [nval] using congrArg (fun k : ℕ => c*(k:ℤ)) (h i hs)
 | powAbs i => simp [nval,h i hs]
 | one => rfl
theorem external_noPow (b : Fin m → Bool) (A : LTerm m) (x : Fin m) (hx : b x = true) :
   NoPow x (external b A) := by
 rintro ⟨c,s⟩ ht
 have hs : isBound b s = false := by
   simpa only [Bool.not_eq_true'] using (List.mem_filter.mp ht).2
 cases s with
 | v _ | one => rfl
 | powAbs y =>
     have hne : y ≠ x := by intro h; subst y; change b x = false at hs; simp [hx] at hs
     simp [isPow,hne]
end PowerRemove
end RadixElim.Flat
namespace RadixElim.Flat.PowerRemove
open FixedPowerCover
variable {m : ℕ}
def any : List (Form m) → Form m
 | [] => .falsity
 | F::Fs => .disj F (any Fs)
@[simp] theorem any_holds (p : ℕ) (z : Fin m → ℕ) (Fs : List (Form m)) :
   (any Fs).natRealize p z ↔ ∃ F ∈ Fs, F.natRealize p z := by
 induction Fs with
 | nil => simp [any,Form.natRealize]
 | cons F Fs ih => simp [any,Form.natRealize,ih,or_and_right,exists_or]
@[simp] theorem any_noPow (x : Fin m) (Fs : List (Form m)) :
   FormNoPow x (any Fs) ↔ ∀ F ∈ Fs, FormNoPow x F := by
 induction Fs with
 | nil => simp [any,FormNoPow]
 | cons F Fs ih => simp [any,FormNoPow,ih]
theorem dvd_replace_residue (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (d q : ℕ)
   (A : LTerm m) (h : p^(z x)%d=q%d) :
   ((d:ℤ) ∣ neval p z (replace x A (cnst q))) ↔ (d:ℤ) ∣ neval p z A := by
 have h' : (((p:ℤ)^(z x)) ≡ (q:ℤ) [ZMOD (d:ℤ)]) := by
   exact_mod_cast (Int.natCast_modEq_iff.mpr (show p^(z x) ≡ q [MOD d] from h))
 have h'' := (h'.mul_left (coeff x A)).add_right (neval p z (strip x A))
 rw [replace,eval_append,eval_mul,eval_cnst,strip_decomposition p z x A]
 exact h''.dvd_iff.symm
private theorem tail_guard (d r k : ℕ) (hk : d ≤ k) (hr : r < d.factorial) :
   ((d.factorial:ℤ) ∣ (k:ℤ)-((d+r:ℕ):ℤ)) ↔ (k-d)%d.factorial=r := by
 rw [← Nat.modEq_iff_dvd]
 constructor
 · intro h
   have h' : d+r ≡ d+(k-d) [MOD d.factorial] := by simpa [Nat.add_sub_of_le hk] using h
   have he := Nat.ModEq.add_left_cancel' d h'
   change r%d.factorial=(k-d)%d.factorial at he
   simpa [Nat.mod_eq_of_lt hr] using he.symm
 · intro h
   have h' : r ≡ k-d [MOD d.factorial] := by
     change r%d.factorial=(k-d)%d.factorial
     rw [Nat.mod_eq_of_lt hr,h]
   simpa [Nat.add_sub_of_le hk] using h'.add_left d
def modSmall (p : ℕ) (x : Fin m) (d k : ℕ) (A : LTerm m) : Form m :=
 .conj (.eq (var x) (cnst k)) (.dvd d (replace x A (cnst ((p:ℤ)^k))))
def modTail (p : ℕ) (x : Fin m) (d r : ℕ) (A : LTerm m) : Form m :=
 .conj (.neg (.lt (var x) (cnst d)))
   (.conj (.dvd d.factorial (diff (var x) (cnst (d+r:ℕ))))
     (.dvd d (replace x A (cnst ((p:ℤ)^(d+r))))))
def modElim (p : ℕ) (x : Fin m) (d : ℕ) (A : LTerm m) : Form m :=
 any (((List.range d).map fun k => modSmall p x d k A) ++
   ((List.range d.factorial).map fun r => modTail p x d r A))
@[simp] theorem modSmall_noPow (p : ℕ) (x : Fin m) (d k : ℕ) (A : LTerm m) :
   FormNoPow x (modSmall p x d k A) := by
 simp [modSmall,FormNoPow,replace_noPow]
@[simp] theorem modTail_noPow (p : ℕ) (x : Fin m) (d r : ℕ) (A : LTerm m) :
   FormNoPow x (modTail p x d r A) := by
 simp [modTail,FormNoPow,diff,replace_noPow]
theorem modElim_noPow (p : ℕ) (x : Fin m) (d : ℕ) (A : LTerm m) :
   FormNoPow x (modElim p x d A) := by
 rw [modElim,any_noPow]
 intro F hF
 rcases List.mem_append.mp hF with hF|hF
 · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hF
   exact modSmall_noPow _ _ _ _ _
 · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hF
   exact modTail_noPow _ _ _ _ _
private theorem modSmall_holds (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (d k : ℕ) (A : LTerm m) :
   (modSmall p x d k A).natRealize p z ↔ z x=k ∧ (d:ℤ) ∣ neval p z A := by
 simp only [modSmall,Form.natRealize,eval_var,eval_cnst,Int.natCast_inj]
 exact and_congr_right fun h => by
   apply dvd_replace_residue
   simp [h]
private theorem modTail_holds (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (d r : ℕ) (A : LTerm m)
   (hd : 0<d) (hr : r<d.factorial) :
   (modTail p x d r A).natRealize p z ↔
     d ≤ z x ∧ (z x-d)%d.factorial=r ∧ (d:ℤ) ∣ neval p z A := by
 simp only [modTail,Form.natRealize,eval_var,eval_diff,eval_cnst,not_lt,Int.ofNat_le]
 apply and_congr_right
 intro hx
 rw [tail_guard _ _ _ hx hr]
 apply and_congr_right
 intro h
 rw [←Int.natCast_pow]
 apply dvd_replace_residue
 rw [power_mod_tail_representative p d hd _ hx,h]
theorem modElim_correct (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (d : ℕ)
   (A : LTerm m) (hd : 0<d) :
   (modElim p x d A).natRealize p z ↔ (d:ℤ) ∣ neval p z A := by
 rw [modElim,any_holds]
 constructor
 · rintro ⟨F,hF,hR⟩
   rcases List.mem_append.mp hF with hF|hF
   · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hF
     exact ((modSmall_holds p z x d k A).mp hR).2
   · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hF
     exact ((modTail_holds p z x d r A hd (List.mem_range.mp hr)).mp hR).2.2
 · intro h
   by_cases hx : z x < d
   · refine ⟨modSmall p x d (z x) A,List.mem_append_left _ ?_,?_⟩
     · exact List.mem_map.mpr ⟨_,List.mem_range.mpr hx,rfl⟩
     · exact (modSmall_holds p z x d _ A).mpr ⟨rfl,h⟩
   · let r := (z x-d)%d.factorial
     have hr : r<d.factorial := Nat.mod_lt _ (Nat.factorial_pos _)
     refine ⟨modTail p x d r A,List.mem_append_right _ ?_,?_⟩
     · exact List.mem_map.mpr ⟨r,List.mem_range.mpr hr,rfl⟩
     · exact (modTail_holds p z x d r A hd hr).mpr ⟨by omega,rfl,h⟩
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
open FixedPowerCover
variable {m : ℕ}
def compareZero (strict : Bool) (A : LTerm m) : Form m :=
 if strict then .lt A [] else .eq A []
def comparison (strict : Bool) (a : ℤ) : Prop := if strict then a<0 else a=0
@[simp] theorem compare_holds (p : ℕ) (z : Fin m → ℕ) (strict : Bool) (A : LTerm m) :
   (compareZero strict A).natRealize p z ↔ comparison strict (neval p z A) := by
 cases strict <;> simp [compareZero,comparison,Form.natRealize,neval]
@[simp] theorem compare_noPow (x : Fin m) (strict : Bool) (A : LTerm m) :
   FormNoPow x (compareZero strict A) ↔ NoPow x A := by
 cases strict <;> simp [compareZero,FormNoPow]
def nonstrict (A B : LTerm m) : Form m := .neg (.lt B A)
@[simp] theorem nonstrict_holds (p : ℕ) (z : Fin m → ℕ) (A B : LTerm m) :
   (nonstrict A B).natRealize p z ↔ neval p z A ≤ neval p z B := by
 simp [nonstrict,Form.natRealize]
@[simp] theorem nonstrict_noPow (x : Fin m) (A B : LTerm m) :
   FormNoPow x (nonstrict A B) ↔ NoPow x A ∧ NoPow x B := by simp [nonstrict,FormNoPow,and_comm]
def posLog (p : ℕ) (S : LTerm m) (l : Fin m) : Form m :=
 .conj (nonstrict (powTerm 1 l) S) (.lt S (powTerm p l))
def logGraph (p : ℕ) (S : LTerm m) (l : Fin m) : Form m :=
 .disj (.conj (.eq S []) (.eq (var l) []))
   (.disj (posLog p S l) (posLog p (mul (-1) S) l))
theorem logGraph_correct (p : ℕ) (hp : 1<p) (z : Fin m → ℕ) (S : LTerm m) (l : Fin m) :
   (logGraph p S l).natRealize p z ↔ logGuard p (neval p z S) (z l) := by
 simp only [logGraph,posLog,Form.natRealize,nonstrict_holds,eval_var,eval_powTerm,
   eval_mul,one_mul,neg_one_mul]
 have he : neval p z ([] : LTerm m) = 0 := rfl
 rw [he]
 let s := neval p z S
 have hq : 0 < (p:ℤ)^(z l) := pow_pos (by exact_mod_cast (show 0<p by omega)) _
 have hpow : ((p^(z l+1):ℕ):ℤ) = (p:ℤ) * (p:ℤ)^(z l) := by
   rw [Nat.cast_pow,pow_succ,mul_comm]
 change (s=0 ∧ (z l:ℤ)=0 ∨ ((p:ℤ)^(z l)≤s ∧ s < (p:ℤ)*(p:ℤ)^(z l)) ∨
   ((p:ℤ)^(z l)≤-s ∧ -s < (p:ℤ)*(p:ℤ)^(z l))) ↔ logGuard p s (z l)
 rcases lt_trichotomy s 0 with hs|hs|hs
 · have habs : (s.natAbs:ℤ) = -s := Int.ofNat_natAbs_of_nonpos hs.le
   have h1 : p^(z l) ≤ s.natAbs ↔ (p:ℤ)^(z l) ≤ -s := by
     rw [←habs,←Nat.cast_pow,Int.ofNat_le] <;> simp
   have h2 : s.natAbs < p^(z l+1) ↔ -s < (p:ℤ)*(p:ℤ)^(z l) := by
     rw [←hpow,←habs,Int.ofNat_lt] <;> simp
   simp [logGuard,hs.ne,not_le_of_gt (hq.trans' hs),h1,h2]
 · simp [logGuard,hs,not_le_of_gt hq]
 · have habs : (s.natAbs:ℤ) = s := Int.natAbs_of_nonneg hs.le
   have h1 : p^(z l) ≤ s.natAbs ↔ (p:ℤ)^(z l) ≤ s := by
     rw [←habs,←Nat.cast_pow,Int.ofNat_le] <;> simp [abs_of_pos hs]
   have h2 : s.natAbs < p^(z l+1) ↔ s < (p:ℤ)*(p:ℤ)^(z l) := by
     rw [←hpow,←habs,Int.ofNat_lt] <;> simp [abs_of_pos hs]
   have hbad : ¬(p:ℤ)^(z l) ≤ -s := by omega
   simp [logGuard,hs.ne',hbad,h1,h2]
def fixedCompare (p : ℕ) (x : Fin m) (k : ℕ) (q : Bool) (A : LTerm m) : Form m :=
 .conj (.eq (var x) (cnst k)) (compareZero q (replace x A (cnst ((p:ℤ)^k))))
def plusCompare (p : ℕ) (x y : Fin m) (k : ℕ) (q : Bool) (A : LTerm m) : Form m :=
 .conj (.eq (var x) (var y ++ cnst k))
   (compareZero q (replace x A (powTerm ((p:ℤ)^k) y)))
def minusCompare (p : ℕ) (x y : Fin m) (k : ℕ) (q : Bool) (A : LTerm m) : Form m :=
 .conj (.eq (var y) (var x ++ cnst k))
   (compareZero q (replaceScaled ((p:ℤ)^k) x A (powTerm 1 y)))
@[simp] theorem fixedCompare_noPow (p : ℕ) (x : Fin m) (k : ℕ) (q : Bool) (A : LTerm m) :
   FormNoPow x (fixedCompare p x k q A) := by
 simp [fixedCompare,FormNoPow,replace_noPow]
@[simp] theorem plusCompare_noPow (p : ℕ) (x y : Fin m) (k : ℕ) (q : Bool) (A : LTerm m)
   (hy : y ≠ x) : FormNoPow x (plusCompare p x y k q A) := by
 simp [plusCompare,FormNoPow,replace_noPow,hy]
@[simp] theorem minusCompare_noPow (p : ℕ) (x y : Fin m) (k : ℕ) (q : Bool) (A : LTerm m)
   (hy : y ≠ x) : FormNoPow x (minusCompare p x y k q A) := by
 simp [minusCompare,FormNoPow,replaceScaled_noPow,hy]
@[simp] theorem fixedCompare_holds (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (k : ℕ)
   (q : Bool) (A : LTerm m) : (fixedCompare p x k q A).natRealize p z ↔
   z x=k ∧ comparison q (neval p z A) := by
 simp only [fixedCompare,Form.natRealize,compare_holds,eval_var,eval_cnst,Int.natCast_inj]
 exact and_congr_right fun h => by rw [replace_correct _ _ _ _ _ (by simp [h])]
@[simp] theorem plusCompare_holds (p : ℕ) (z : Fin m → ℕ) (x y : Fin m) (k : ℕ)
   (q : Bool) (A : LTerm m) : (plusCompare p x y k q A).natRealize p z ↔
   z x=z y+k ∧ comparison q (neval p z A) := by
 simp only [plusCompare,Form.natRealize,compare_holds,eval_var,eval_cnst,eval_append,
   ← Int.natCast_add,Int.natCast_inj]
 exact and_congr_right fun h => by
   rw [replace_correct _ _ _ _ _ (by simp [h,pow_add,mul_comm])]
@[simp] theorem minusCompare_holds (p : ℕ) (hp : 0<p) (z : Fin m → ℕ) (x y : Fin m) (k : ℕ)
   (q : Bool) (A : LTerm m) : (minusCompare p x y k q A).natRealize p z ↔
   z y=z x+k ∧ comparison q (neval p z A) := by
 simp only [minusCompare,Form.natRealize,compare_holds,eval_var,eval_cnst,eval_append,
   ← Int.natCast_add,Int.natCast_inj]
 apply and_congr_right
 intro h
 rw [replaceScaled_correct _ _ _ _ _ _ (by simp [h,pow_add,mul_comm])]
 have hpp : 0 < (p:ℤ)^k := pow_pos (by exact_mod_cast hp) _
 cases q with
 | false => simp [comparison,mul_eq_zero,hpp.ne']
 | true =>
   change (p:ℤ)^k * neval p z A < 0 ↔ neval p z A < 0
   exact ⟨fun hz => neg_of_mul_neg_right hz hpp.le,mul_neg_of_pos_of_neg hpp⟩
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
open FixedPowerCover
variable {m : ℕ}
def signOnly (q : Bool) (S : LTerm m) : Form m := if q then compareZero true S else .falsity
@[simp] theorem signOnly_noPow (x : Fin m) (q : Bool) (S : LTerm m) (hS : NoPow x S) :
   FormNoPow x (signOnly q S) := by cases q <;> simp [signOnly,FormNoPow,hS]
@[simp] theorem signOnly_holds (p : ℕ) (z : Fin m → ℕ) (q : Bool) (S : LTerm m) :
   (signOnly q S).natRealize p z ↔ q=true ∧ neval p z S<0 := by
 cases q <;> simp [signOnly,Form.natRealize,comparison]
private theorem smallBound (p x l : ℕ) (hp : 1<p) (S : ℤ)
   (hlog : logGuard p S l) (h : l+2≤x) : 2*S.natAbs ≤ p^x := by
 rcases hlog with ⟨rfl,rfl⟩ | ⟨_,_,hhi⟩
 · simp
 calc
   2*S.natAbs ≤ 2*p^(l+1) := Nat.mul_le_mul_left 2 hhi.le
   _ ≤ p*p^(l+1) := Nat.mul_le_mul_right _ hp
   _ = p^(l+2) := by
     simpa only [pow_one, show 1+(l+1)=l+2 by omega] using (pow_add p 1 (l+1)).symm
   _ ≤ p^x := Nat.pow_le_pow_right (by omega) h
private theorem largeBound (p x l C : ℕ) (hp : 1<p) (hC0 : 0<C)
   (A S : ℤ) (hC : A.natAbs+1≤p^C) (hlog : logGuard p S l) (h : x+C≤l) :
   (A.natAbs+1)*p^x ≤ S.natAbs := by
 rcases hlog with ⟨rfl,rfl⟩ | ⟨_,hlo,_⟩
 · omega
 calc
   (A.natAbs+1)*p^x ≤ p^C*p^x := Nat.mul_le_mul_right _ hC
   _ = p^(x+C) := by rw [←pow_add,add_comm C x]
   _ ≤ p^l := Nat.pow_le_pow_right (by omega) h
   _ ≤ S.natAbs := hlo
def remoteSmall (q : Bool) (x l : Fin m) (a : ℤ) : Form m :=
 .conj (nonstrict (var l ++ cnst 2) (var x)) (signOnly q (cnst a))
def remoteLarge (q : Bool) (x l : Fin m) (S : LTerm m) (C : ℕ) : Form m :=
 .conj (nonstrict (var x ++ cnst C) (var l)) (signOnly q S)
def remote (p : ℕ) (q : Bool) (x l : Fin m) (A S : LTerm m) (C : ℕ) : Form m :=
 .disj (remoteSmall q x l (coeff x A))
   (.disj (remoteLarge q x l S C)
     (.disj (any ((List.range 2).map fun j => plusCompare p x l j q A))
       (any ((List.range C).map fun j => minusCompare p x l j q A))))
theorem remote_noPow (p : ℕ) (q : Bool) (x l : Fin m) (A S : LTerm m) (C : ℕ)
   (hl : l ≠ x) (hS : NoPow x S) : FormNoPow x (remote p q x l A S C) := by
 simp [remote,remoteSmall,remoteLarge,FormNoPow,hl,hS]
theorem remote_correct (p : ℕ) (hp : 1<p) (z : Fin m → ℕ) (q : Bool) (x l : Fin m)
   (A S : LTerm m) (C : ℕ) (hC0 : 0<C) (hC : (coeff x A).natAbs+1 ≤ p^C)
   (ha : coeff x A ≠ 0) (hl : logGuard p (neval p z S) (z l))
   (hR : 4*(neval p z (strip x A)-neval p z S).natAbs ≤ p^(z x)) :
   (remote p q x l A S C).natRealize p z ↔ comparison q (neval p z A) := by
 let r := neval p z (strip x A)-neval p z S
 let a := coeff x A
 let s := neval p z S
 let B := (p:ℤ)^(z x)
 have hB : 0<B := pow_pos (by exact_mod_cast (show 0<p by omega)) _
 have hr : 4*(r.natAbs:ℤ) ≤ B := by
   have h := Int.ofNat_le.mpr hR
   simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,r,B] using h
 have hsum : neval p z A=a*B+r+s := by
   rw [strip_decomposition p z x A]
   dsimp [a,B,r,s]
   ring
 have hsmall (g : z l+2≤z x) :
     (signOnly q (cnst a : LTerm m)).natRealize p z ↔ comparison q (neval p z A) := by
   have hh : 2*(s.natAbs:ℤ) ≤ B := by
     have h := Int.ofNat_le.mpr (smallBound p (z x) (z l) hp s hl g)
     simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,B] using h
   obtain ⟨hi,hne⟩ := dominated_by_coefficient a r s B hB ha hr hh
   cases q <;> simp [signOnly,Form.natRealize,comparison,hsum,hi,hne]
 have hlarge (g : z x+C≤z l) :
     (signOnly q S).natRealize p z ↔ comparison q (neval p z A) := by
   have hh : ((a.natAbs:ℤ)+1)*B ≤ (s.natAbs:ℤ) := by
     have h := Int.ofNat_le.mpr (largeBound p (z x) (z l) C hp hC0 a s hC hl g)
     simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,B] using h
   obtain ⟨hi,hne⟩ := dominated_by_parameter a r s B hB hr hh
   cases q <;> simp [signOnly,Form.natRealize,comparison,hsum,hi,hne,s]
 have hsmallAtom : (remoteSmall q x l (coeff x A)).natRealize p z ↔
     z l+2 ≤ z x ∧ comparison q (neval p z A) := by
   simp only [remoteSmall,Form.natRealize,nonstrict_holds,eval_append,eval_var,eval_cnst]
   have hcast : (z l:ℤ)+2 ≤ (z x:ℤ) ↔ z l+2 ≤ z x := by exact_mod_cast Iff.rfl
   rw [hcast]
   exact and_congr_right hsmall
 have hlargeAtom : (remoteLarge q x l S C).natRealize p z ↔
     z x+C ≤ z l ∧ comparison q (neval p z A) := by
   simp only [remoteLarge,Form.natRealize,nonstrict_holds,eval_append,eval_var,eval_cnst,
     ←Int.natCast_add,Int.ofNat_le]
   exact and_congr_right hlarge
 change ((remoteSmall q x l (coeff x A)).natRealize p z ∨ (remoteLarge q x l S C).natRealize p z ∨
   (any ((List.range 2).map fun j => plusCompare p x l j q A)).natRealize p z ∨
   (any ((List.range C).map fun j => minusCompare p x l j q A)).natRealize p z) ↔ _
 rw [hsmallAtom,hlargeAtom,any_holds,any_holds]
 constructor
 · rintro (⟨_,h⟩ | ⟨_,h⟩ | ⟨F,hF,h⟩ | ⟨F,hF,h⟩)
   · exact h
   · exact h
   · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hF
     exact ((plusCompare_holds p z x l k q A).mp h).2
   · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hF
     exact ((minusCompare_holds p (by omega) z x l k q A).mp h).2
 · intro h
   by_cases hs : z l+2 ≤ z x
   · exact Or.inl ⟨hs,h⟩
   by_cases ht : z x+C ≤ z l
   · exact Or.inr (Or.inl ⟨ht,h⟩)
   refine Or.inr (Or.inr ?_)
   by_cases hg : z l ≤ z x
   · let k := z x-z l
     have hk : k<2 := by dsimp [k]; omega
     exact Or.inl ⟨plusCompare p x l k q A,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,
       (plusCompare_holds p z x l k q A).mpr ⟨by dsimp [k]; omega,h⟩⟩
   · let k := z l-z x
     have hk : k<C := by dsimp [k]; omega
     exact Or.inr ⟨minusCompare p x l k q A,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,
       (minusCompare_holds p (by omega) z x l k q A).mpr ⟨by dsimp [k]; omega,h⟩⟩
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
open FixedPowerCover
variable {m : ℕ}
def others (b : Fin m → Bool) (x : Fin m) : List (Fin m) :=
 (List.finRange m).filter fun j => b j && decide (j ≠ x)
@[simp] theorem mem_others (b : Fin m → Bool) (x j : Fin m) :
   j ∈ others b x ↔ b j = true ∧ j ≠ x := by simp [others]
def weight (A : LTerm m) : ℕ := (A.map fun t => t.1.natAbs).sum
theorem weight_filter_le (A : LTerm m) (b : ℤ × Symbol m → Bool) :
   weight (A.filter b) ≤ weight A := by
 induction A with
 | nil => rfl
 | cons a L ih =>
   cases h : b a <;> simp [weight,List.filter_cons,h] at ih ⊢ <;> omega
theorem abs_le_weight (p : ℕ) (z : Fin m → ℕ) (A : LTerm m) (T : ℕ)
   (h : ∀ t∈A, (nval p z t.2).natAbs ≤ T) : (neval p z A).natAbs ≤ weight A*T := by
 induction A with
 | nil => simp [neval,weight]
 | cons a L ih =>
   obtain ⟨c,s⟩ := a
   have hi := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
   have hs := h (c,s) List.mem_cons_self
   calc
     _ ≤ (c*nval p z s).natAbs+(neval p z L).natAbs := Int.natAbs_add_le _ _
     _ ≤ c.natAbs*T+weight L*T := by
       rw [Int.natAbs_mul]
       exact Nat.add_le_add (Nat.mul_le_mul_left _ hs) hi
     _ = _ := by simp [weight,add_mul]
def chosenGap (x : Fin m) (A : LTerm m) := R11LogicComb.gap (weight (strip x A))
def shellHeight (x : Fin m) (A : LTerm m) := (coeff x A).natAbs+1
private theorem remote_bound (p : ℕ) (hp : 1<p) (z : Fin m → ℕ)
   (b : Fin m → Bool) (x : Fin m) (A : LTerm m)
   (hMax : ∀ j, b j=true → z j≤z x)
   (hK : chosenGap x A ≤ z x)
   (hfar : ∀ j∈others b x, z j+chosenGap x A≤z x) :
   4*(neval p z (strip x A)-neval p z (external b (strip x A))).natAbs ≤ p^(z x) := by
 let K := chosenGap x A
 let B := weight (strip x A)
 have hbound : (neval p z (select b (strip x A))).natAbs ≤ B*(z x+p^(z x-K)) := by
   apply (abs_le_weight p z (select b (strip x A)) _ ?_).trans
   · exact Nat.mul_le_mul_right _ (weight_filter_le _ _)
   · intro a ha
     have hn := strip_noPow x A a (List.mem_filter.mp ha).1
     have hb : isBound b a.2 = true := (List.mem_filter.mp ha).2
     rcases a with ⟨c,s⟩
     cases s with
     | one => simp [isBound] at hb
     | v i => simpa [nval] using (hMax i hb).trans (Nat.le_add_right _ _)
     | powAbs i =>
       have hi : i ≠ x := by simpa [isPow] using hn
       have hf := hfar i ((mem_others b x i).mpr ⟨hb,hi⟩)
       have hle : z i ≤ z x-K := by change z i+K ≤ z x at hf; omega
       have hz : p^(z i) ≤ p^(z x-K) := Nat.pow_le_pow_right (by omega) hle
       change ((p:ℤ)^(z i)).natAbs ≤ _
       rw [←Nat.cast_pow,Int.natAbs_natCast]
       exact hz.trans (Nat.le_add_left _ _)
 have htail := R11LogicComb.tail_bound p B (z x) hp hK
 rw [select_external p z b (strip x A),add_sub_cancel_right]
 exact (Nat.mul_le_mul_left 4 hbound).trans (by rw [mul_add]; exact htail)
def all : List (Form m) → Form m
 | [] => .neg .falsity
 | F::Fs => .conj F (all Fs)
@[simp] theorem all_holds (p : ℕ) (z : Fin m → ℕ) (Fs : List (Form m)) :
   (all Fs).natRealize p z ↔ ∀ F∈Fs, F.natRealize p z := by
 induction Fs <;> simp [all,Form.natRealize, *]
@[simp] theorem all_noPow (x : Fin m) (Fs : List (Form m)) :
   FormNoPow x (all Fs) ↔ ∀ F∈Fs, FormNoPow x F := by
 induction Fs <;> simp [all,FormNoPow, *]
def separated (x : Fin m) (ys : List (Fin m)) (K : ℕ) : Form m :=
 .conj (nonstrict (cnst K) (var x))
   (all (ys.map fun y => nonstrict (var y ++ cnst K) (var x)))
@[simp] theorem separated_noPow (x : Fin m) (ys : List (Fin m)) (K : ℕ) :
   FormNoPow x (separated x ys K) := by
 simp [separated,FormNoPow,List.mem_map]
@[simp] theorem separated_holds (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (ys : List (Fin m)) (K : ℕ) :
   (separated x ys K).natRealize p z ↔ K ≤ z x ∧ ∀ y∈ys, z y+K≤z x := by
 simp only [separated,Form.natRealize,nonstrict_holds,eval_cnst,eval_var,Int.ofNat_le,all_holds]
 apply and_congr_right
 intro _
 constructor
 · intro h y hy
   have hh := h _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
   simpa only [nonstrict_holds,eval_append,eval_var,eval_cnst,←Int.natCast_add,Int.ofNat_le] using hh
 · intro h F hF
   obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hF
   simpa only [nonstrict_holds,eval_append,eval_var,eval_cnst,←Int.natCast_add,Int.ofNat_le] using h y hy
def compareElim (p : ℕ) (q : Bool) (b : Fin m → Bool) (x l : Fin m) (A : LTerm m) : Form m :=
 if coeff x A = 0 then compareZero q (strip x A) else
   let K := chosenGap x A
   let ys := others b x
   .disj (any ((List.range K).map fun k => fixedCompare p x k q A))
     (.disj (any (ys.flatMap fun y => (List.range K).map fun k => plusCompare p x y k q A))
       (.conj (separated x ys K) (remote p q x l A (external b (strip x A)) (shellHeight x A))))
theorem compareElim_noPow (p : ℕ) (q : Bool) (b : Fin m → Bool) (x l : Fin m) (A : LTerm m)
   (hx : b x=true) (hl : l ≠ x) : FormNoPow x (compareElim p q b x l A) := by
 unfold compareElim
 split
 · simp
 · simp only [FormNoPow,any_noPow,separated_noPow,true_and]
   refine ⟨?_,?_,remote_noPow _ _ _ _ _ _ _ hl (external_noPow b _ _ hx)⟩
   · intro F hF
     obtain ⟨k,_,rfl⟩ := List.mem_map.mp hF
     exact fixedCompare_noPow _ _ _ _ _
   · intro F hF
     obtain ⟨y,hy,hF⟩ := List.mem_flatMap.mp hF
     obtain ⟨k,_,rfl⟩ := List.mem_map.mp hF
     exact plusCompare_noPow _ _ _ _ _ _ ((mem_others b x y).mp hy).2
theorem compareElim_correct (p : ℕ) (hp : 1<p) (z : Fin m → ℕ) (q : Bool)
   (b : Fin m → Bool) (x l : Fin m) (A : LTerm m)
   (hMax : ∀ j, b j=true → z j≤z x)
   (hlog : logGuard p (neval p z (external b (strip x A))) (z l)) :
   (compareElim p q b x l A).natRealize p z ↔ comparison q (neval p z A) := by
 unfold compareElim
 split
 · rename_i hzero
   simp only [compare_holds]
   conv_rhs => rw [strip_decomposition p z x A,hzero,zero_mul,zero_add]
 · rename_i hnonzero
   let K := chosenGap x A
   let C := shellHeight x A
   let ys := others b x
   let S := external b (strip x A)
   have hC0 : 0<C := Nat.succ_pos _
   have hC : (coeff x A).natAbs+1 ≤ p^C :=
     C.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp C)
   have hf (h : K≤z x) (g : ∀ j∈ys, z j+K≤z x) :
       (remote p q x l A S C).natRealize p z ↔ comparison q (neval p z A) :=
     remote_correct p hp z q x l A S C hC0 hC hnonzero hlog (remote_bound p hp z b x A hMax h g)
   simp only [Form.natRealize,any_holds,separated_holds]
   constructor
   · rintro (⟨F,hF,h⟩|⟨F,hF,h⟩|⟨⟨hK,hfar⟩,h⟩)
     · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hF
       exact ((fixedCompare_holds p z x k q A).mp h).2
     · obtain ⟨y,_,hF⟩ := List.mem_flatMap.mp hF
       obtain ⟨k,_,rfl⟩ := List.mem_map.mp hF
       exact ((plusCompare_holds p z x y k q A).mp h).2
     · exact (hf hK hfar).mp h
   · intro h
     by_cases hk : z x < K
     · exact Or.inl ⟨fixedCompare p x (z x) q A,
         List.mem_map.mpr ⟨_,List.mem_range.mpr hk,rfl⟩,
         (fixedCompare_holds p z x _ q A).mpr ⟨rfl,h⟩⟩
     refine Or.inr ?_
     by_cases hsep : ∀ j∈ys, z j+K≤z x
     · exact Or.inr ⟨⟨by omega,hsep⟩,(hf (by omega) hsep).mpr h⟩
     · push Not at hsep
       obtain ⟨j,hj,hh⟩ := hsep
       let k := z x-z j
       have hm := hMax j ((mem_others b x j).mp hj).1
       have hk' : k < K := by dsimp [k]; omega
       refine Or.inl ⟨plusCompare p x j k q A,?_,(plusCompare_holds p z x j k q A).mpr ⟨by dsimp [k]; omega,h⟩⟩
       exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨k,List.mem_range.mpr hk',rfl⟩⟩
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
variable {m : ℕ}
def isVar (x : Fin m) : Symbol m → Bool
 | .v j => decide (j=x)
 | _ => false
def allowed (x : Fin m) (s : Symbol m) : Bool := !(isVar x s || isPow x s)
abbrev Param (x : Fin m) := {s : Symbol m // allowed x s = true}
def paramEval (p : ℕ) (z : Fin m → ℕ) (x : Fin m) : Param x → ℤ :=
 fun s => nval p z s.val
def linCoeff (x : Fin m) (A : LTerm m) : ℤ :=
 (A.map fun a => if isVar x a.2 then a.1 else 0).sum
def linParam (x : Fin m) : LTerm m → PresQE.Linear (Param x)
 | [] => []
 | (c,s)::A => if h : allowed x s=true then (c,some ⟨s,h⟩)::linParam x A else linParam x A
private theorem paramEval_update (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (k : ℕ) :
   paramEval p (Function.update z x k) x = paramEval p z x := by
 funext a
 rcases a with ⟨s,hs⟩
 cases s with
 | one => rfl
 | v j =>
   have h : j ≠ x := by simpa [allowed,isVar,isPow] using hs
   simp [paramEval,nval,Function.update_of_ne h]
 | powAbs j =>
   have h : j ≠ x := by simpa [allowed,isVar,isPow] using hs
   simp [paramEval,nval,Function.update_of_ne h]
theorem linSplit (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (A : LTerm m) (hA : NoPow x A) :
   linCoeff x A*(z x:ℤ)+(linParam x A).eval (paramEval p z x) = neval p z A := by
 induction A with
 | nil => simp [linCoeff,linParam,PresQE.Linear.eval,neval]
 | cons a L ih0 =>
   have ih := ih0 fun t ht => hA t (List.mem_cons_of_mem _ ht)
   rcases a with ⟨c,s⟩
   cases s with
   | one =>
     simp [linCoeff,linParam,allowed,isVar,isPow,PresQE.Linear.eval,Option.elim,paramEval,nval,neval] at ih ⊢
     linarith only [ih]
   | powAbs j =>
     have hj : j ≠ x := by simpa [isPow] using hA (c,.powAbs j) List.mem_cons_self
     simp [linCoeff,linParam,allowed,isVar,isPow,PresQE.Linear.eval,Option.elim,paramEval,nval,neval,hj] at ih ⊢
     linarith only [ih]
   | v j =>
     by_cases hj : j=x
     · subst j
       simp [linCoeff,linParam,allowed,isVar,isPow,PresQE.Linear.eval,Option.elim,paramEval,nval,neval,add_mul] at ih ⊢
       linarith only [ih]
     · simp [linCoeff,linParam,allowed,isVar,isPow,PresQE.Linear.eval,Option.elim,paramEval,nval,neval,hj] at ih ⊢
       linarith only [ih]
def qeNonneg (x : Fin m) (A : LTerm m) : PresQE.Expr (Param x) :=
 .nonneg (linCoeff x A) (linParam x A)
def qeEqZero (x : Fin m) (A : LTerm m) : PresQE.Expr (Param x) :=
 .conj (qeNonneg x A) (qeNonneg x (mul (-1) A))
@[simp] theorem qeNonneg_holds (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (A : LTerm m) (h : NoPow x A) :
   (qeNonneg x A).holds (paramEval p z x) (z x) ↔ 0 ≤ neval p z A := by
 rw [qeNonneg,PresQE.Expr.holds,linSplit p z x A h]
@[simp] theorem qeEqZero_holds (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (A : LTerm m) (h : NoPow x A) :
   (qeEqZero x A).holds (paramEval p z x) (z x) ↔ neval p z A=0 := by
 have h' : NoPow x (mul (-1) A) := by simpa
 simp only [qeEqZero,PresQE.Expr.holds,qeNonneg_holds p z x _ h,qeNonneg_holds p z x _ h',eval_mul,neg_one_mul]
 omega
def toPres (x : Fin m) : Form m → PresQE.Expr (Param x)
 | .eq A B => qeEqZero x (diff A B)
 | .lt A B => qeNonneg x (diff B A ++ cnst (-1))
 | .dvd d A => if d=0 then qeEqZero x A else .dvd (d-1) (linCoeff x A) (linParam x A)
 | .falsity => .falsity
 | .neg F => .neg (toPres x F)
 | .conj F G => .conj (toPres x F) (toPres x G)
 | .disj F G => .disj (toPres x F) (toPres x G)
 | .some _ => .falsity
theorem toPres_correct (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (F : Form m) (h : FormNoPow x F) :
   (toPres x F).holds (paramEval p z x) (z x) ↔ F.natRealize p z := by
 induction F with
 | eq A B =>
   have hh : NoPow x A ∧ NoPow x B := h
   have h' : NoPow x (diff A B) := by simp [diff,hh.1,hh.2]
   simp [toPres,qeEqZero_holds p z x _ h',Form.natRealize,sub_eq_zero]
 | lt A B =>
   have h' : NoPow x (diff B A ++ cnst (-1)) := by
     have hh : NoPow x A ∧ NoPow x B := h
     simp [diff,hh.1,hh.2]
   simp only [toPres,qeNonneg_holds p z x _ h',eval_append,eval_diff,eval_cnst,Form.natRealize]
   omega
 | dvd d A =>
   have hA : NoPow x A := h
   by_cases hd : d=0
   · subst d; simp [toPres,qeEqZero_holds p z x A hA,Form.natRealize]
   · have hd' : d-1+1=d := by omega
     simp only [toPres,if_neg hd,PresQE.Expr.holds,Form.natRealize,hd',linSplit p z x A hA]
 | falsity => rfl
 | neg F ih => exact not_congr (ih z x h)
 | conj F G ihF ihG => exact and_congr (ihF z x h.1) (ihG z x h.2)
 | disj F G ihF ihG => exact or_congr (ihF z x h.1) (ihG z x h.2)
 | some F _ => exact False.elim h
def unparam (x : Fin m) (T : PresQE.Linear (Param x)) : LTerm m :=
 T.map fun (c,opt) => (c,opt.elim .one Subtype.val)
@[simp] theorem unparam_eval (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (T : PresQE.Linear (Param x)) :
   neval p z (unparam x T) = T.eval (paramEval p z x) := by
 induction T with
 | nil => rfl
 | cons t T ih =>
   rcases t with ⟨c,a⟩
   cases a <;> simp [unparam,neval,nval,PresQE.Linear.eval,paramEval] at ih ⊢ <;> rw [ih]
theorem unparam_allowed (x : Fin m) (T : PresQE.Linear (Param x)) :
   ∀ a∈unparam x T, allowed x a.2=true := by
 intro a ha
 obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
 rcases b with ⟨c,v⟩
 cases v with
 | none => rfl
 | some s => exact s.property
@[simp] theorem unparam_noPow (x : Fin m) (T : PresQE.Linear (Param x)) : NoPow x (unparam x T) := by
 intro a ha
 have h := unparam_allowed x T a ha
 have h' : (isVar x a.2 || isPow x a.2) = false := by simpa only [allowed,Bool.not_eq_true'] using h
 exact (Bool.or_eq_false_iff.mp h').2
def fromPres (x : Fin m) : PresQE.Expr (Param x) → Form m
 | .falsity => .falsity
 | .nonneg _ T => nonstrict [] (unparam x T)
 | .dvd d _ T => .dvd (d+1) (unparam x T)
 | .neg F => .neg (fromPres x F)
 | .conj F G => .conj (fromPres x F) (fromPres x G)
 | .disj F G => .disj (fromPres x F) (fromPres x G)
theorem fromPres_correct (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (F : PresQE.Expr (Param x)) :
   (fromPres x F).natRealize p z ↔ F.holds (paramEval p z x) 0 := by
 have hnil : neval p z ([] : LTerm m) = 0 := rfl
 induction F <;> simp [fromPres,PresQE.Expr.holds,Form.natRealize,hnil, *]
@[simp] theorem fromPres_noPow (x : Fin m) (F : PresQE.Expr (Param x)) : FormNoPow x (fromPres x F) := by
 induction F <;> simp [fromPres,FormNoPow, *]
def projectNat (x : Fin m) (F : Form m) : Form m :=
 fromPres x (PresQE.Expr.eliminate (.conj (.nonneg 1 []) (toPres x F)))
theorem projectNat_correct (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (F : Form m)
   (h : FormNoPow x F) : (projectNat x F).natRealize p z ↔
     ∃ k : ℕ, F.natRealize p (Function.update z x k) := by
 rw [projectNat,fromPres_correct,PresQE.Expr.eliminate_correct]
 simp only [PresQE.Expr.holds,one_mul,PresQE.Linear.eval,List.map_nil,List.sum_nil,add_zero]
 constructor
 · rintro ⟨j,hj,hF⟩
   refine ⟨j.toNat, (toPres_correct p (Function.update z x j.toNat) x F h).mp ?_⟩
   simpa [paramEval_update,Int.toNat_of_nonneg hj] using hF
 · rintro ⟨k,hF⟩
   refine ⟨k,Int.natCast_nonneg _,?_⟩
   simpa [paramEval_update] using (toPres_correct p (Function.update z x k) x F h).mpr hF
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
open FixedPowerCover
variable {m : ℕ}
inductive Logged (m : ℕ) where
 | compare (strict : Bool) (A : LTerm m) (logSlot : Fin m)
 | divides (modulus : ℕ) (A : LTerm m) (logSlot : Fin m)
 | falsity
 | neg (F : Logged m)
 | conj (F G : Logged m)
 | disj (F G : Logged m)
def Logged.original : Logged m → Form m
 | .compare q A _ => compareZero q A
 | .divides d A _ => .dvd d A
 | .falsity => .falsity
 | .neg F => .neg F.original
 | .conj F G => .conj F.original G.original
 | .disj F G => .disj F.original G.original
def Logged.requests : Logged m → List (LTerm m × Fin m)
 | .compare _ A l => [(A,l)]
 | .divides d A l => if d=0 then [(A,l)] else []
 | .falsity => []
 | .neg F => F.requests
 | .conj F G | .disj F G => F.requests ++ G.requests
def Logged.goodLogs (p : ℕ) (z : Fin m → ℕ) (b : Fin m → Bool) (x : Fin m) (F : Logged m) : Prop :=
 ∀ s∈F.requests, logGuard p (neval p z (external b (strip x s.1))) (z s.2)
def Logged.outerLogs (b : Fin m → Bool) (F : Logged m) : Prop :=
 ∀ s∈F.requests, b s.2=false
def Logged.rewrite (p : ℕ) (b : Fin m → Bool) (x : Fin m) : Logged m → Form m
 | .compare q A l => compareElim p q b x l A
 | .divides d A l => if d=0 then compareElim p false b x l A else modElim p x d A
 | .falsity => .falsity
 | .neg F => .neg (F.rewrite p b x)
 | .conj F G => .conj (F.rewrite p b x) (G.rewrite p b x)
 | .disj F G => .disj (F.rewrite p b x) (G.rewrite p b x)
theorem Logged.rewrite_noPow (p : ℕ) (b : Fin m → Bool) (x : Fin m) (hx : b x=true)
   (F : Logged m) (h : F.outerLogs b) : FormNoPow x (F.rewrite p b x) := by
 have nne (l : Fin m) (hl : b l=false) : l ≠ x := by
   intro he
   subst l
   simp [hx] at hl
 induction F with
 | compare q A l => exact compareElim_noPow _ _ _ _ _ _ hx (nne l (h (A,l) List.mem_cons_self))
 | divides d A l =>
   by_cases hd : d=0
   · have hh : (A,l) ∈ (Logged.divides d A l).requests := by simp [Logged.requests,hd]
     simpa only [Logged.rewrite,if_pos hd] using compareElim_noPow p false b x l A hx (nne l (h (A,l) hh))
   · simpa only [Logged.rewrite,if_neg hd] using modElim_noPow p x d A
 | falsity => trivial
 | neg F ih => exact ih h
 | conj F G ihF ihG =>
   exact ⟨ihF (fun s hs => h s (List.mem_append_left _ hs)),
     ihG (fun s hs => h s (List.mem_append_right _ hs))⟩
 | disj F G ihF ihG =>
   exact ⟨ihF (fun s hs => h s (List.mem_append_left _ hs)),
     ihG (fun s hs => h s (List.mem_append_right _ hs))⟩
theorem Logged.rewrite_correct (p : ℕ) (hp : 1<p) (z : Fin m → ℕ) (b : Fin m → Bool) (x : Fin m)
   (F : Logged m) (hMax : ∀ j, b j=true → z j≤z x) (h : F.goodLogs p z b x) :
   (F.rewrite p b x).natRealize p z ↔ F.original.natRealize p z := by
 induction F with
 | compare q A l =>
   exact (compareElim_correct p hp z q b x l A hMax (h (A,l) List.mem_cons_self)).trans
     (compare_holds p z q A).symm
 | divides d A l =>
   by_cases hd : d=0
   · subst d
     have hh : (A,l) ∈ (Logged.divides 0 A l).requests := by simp [Logged.requests]
     have he := compareElim_correct p hp z false b x l A hMax (h (A,l) hh)
     simpa [Logged.rewrite,Logged.original,Form.natRealize,comparison] using he
   · have he := modElim_correct p z x d A (by omega)
     simpa only [Logged.rewrite,if_neg hd,Logged.original,Form.natRealize] using he
 | falsity => rfl
 | neg F ih => exact not_congr (ih h)
 | conj F G ihF ihG =>
   exact and_congr (ihF (fun s hs => h s (List.mem_append_left _ hs)))
     (ihG (fun s hs => h s (List.mem_append_right _ hs)))
 | disj F G ihF ihG =>
   exact or_congr (ihF (fun s hs => h s (List.mem_append_left _ hs)))
     (ihG (fun s hs => h s (List.mem_append_right _ hs)))
theorem Logged.goodLogs_update (p : ℕ) (z : Fin m → ℕ) (b : Fin m → Bool) (x : Fin m)
   (hx : b x=true) (F : Logged m) (hb : F.outerLogs b) (hl : F.goodLogs p z b x) (k : ℕ) :
   F.goodLogs p (Function.update z x k) b x := by
 intro s hs
 have ne (j : Fin m) (hj : b j=false) : j ≠ x := by
   intro h
   subst j
   simp [hx] at hj
 rw [external_agrees p (Function.update z x k) z b _ (fun j hj => Function.update_of_ne (ne j hj) _ _),
   Function.update_of_ne (ne s.2 (hb s hs))]
 exact hl s hs
def maximum (b : Fin m → Bool) (x : Fin m) : Form m :=
 all ((others b x).map fun y => nonstrict (var y) (var x))
@[simp] theorem maximum_noPow (b : Fin m → Bool) (x : Fin m) : FormNoPow x (maximum b x) := by
 rw [maximum,all_noPow]
 intro F hF
 obtain ⟨j,_,rfl⟩ := List.mem_map.mp hF
 simp
@[simp] theorem maximum_holds (p : ℕ) (z : Fin m → ℕ) (b : Fin m → Bool) (x : Fin m) :
   (maximum b x).natRealize p z ↔ ∀ y, b y=true → z y≤z x := by
 simp only [maximum,all_holds]
 constructor
 · intro h y hy
   by_cases he : y=x
   · subst y; rfl
   · have hh := h _ (List.mem_map.mpr ⟨y,(mem_others b x y).mpr ⟨hy,he⟩,rfl⟩)
     simpa only [nonstrict_holds,eval_var,Int.ofNat_le] using hh
 · intro h G hG
   obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hG
   simpa only [nonstrict_holds,eval_var,Int.ofNat_le] using h y ((mem_others b x y).mp hy).1
def Logged.project (p : ℕ) (b : Fin m → Bool) (x : Fin m) (F : Logged m) : Form m :=
 projectNat x (.conj (maximum b x) (F.rewrite p b x))
theorem Logged.project_correct (p : ℕ) (hp : 1<p) (z : Fin m → ℕ) (b : Fin m → Bool) (x : Fin m)
   (hx : b x=true) (F : Logged m) (hb : F.outerLogs b) (hl : F.goodLogs p z b x) :
   (F.project p b x).natRealize p z ↔ ∃ k : ℕ,
     (maximum b x).natRealize p (Function.update z x k) ∧
     F.original.natRealize p (Function.update z x k) := by
 have hN : FormNoPow x (.conj (maximum b x) (F.rewrite p b x)) := by
   change FormNoPow x (maximum b x) ∧ FormNoPow x (F.rewrite p b x)
   exact ⟨maximum_noPow _ _,F.rewrite_noPow p b x hx hb⟩
 rw [Logged.project,projectNat_correct p z x _ hN]
 apply exists_congr
 intro k
 simp only [Form.natRealize]
 exact and_congr_right fun h => F.rewrite_correct p hp (Function.update z x k) b x
   ((maximum_holds p _ b x).mp h) (F.goodLogs_update p z b x hx hb hl k)
theorem some_maximum (p : ℕ) (z : Fin m → ℕ) (b : Fin m → Bool) (hb : ∃ y, b y=true) :
   ∃ x, b x=true ∧ (maximum b x).natRealize p z := by
 classical
 let I := Finset.univ.filter fun y : Fin m => b y=true
 have hI : I.Nonempty := by
   obtain ⟨y,hy⟩ := hb
   exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
 obtain ⟨x,hx,hM⟩ := Finset.exists_max_image I z hI
 exact ⟨x,(Finset.mem_filter.mp hx).2,(maximum_holds p z b x).mpr fun y hy =>
   hM y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩
end RadixElim.Flat.PowerRemove
end
section
namespace RadixElim.Flat.PowerRemove
open PresQE
namespace FlatEmit
def atomFalse : ℕ := Nat.pair 4 0
def atomOne : ℕ := Nat.pair 3 0
def termZero : ℕ := Encodable.encode ([] : List (ℕ × ℕ))
def atomLt (a b : ℕ) : ℕ := Nat.pair 2 (Nat.pair a b)
def atomDvd (d a : ℕ) : ℕ := Nat.pair 3 (Nat.pair d a)
def qNeg (c : ℕ) : ℕ := Nat.pair 5 c
def qConj (c d : ℕ) : ℕ := Nat.pair 6 (Nat.pair c d)
def qDisj (c d : ℕ) : ℕ := Nat.pair 7 (Nat.pair c d)
def affineCode (A : Linear ℕ) : ℕ :=
 Encodable.encode (A.map (fun (c,u) => (Encodable.encode c, u.getD atomOne)))
theorem affineCode_unparam {m : ℕ} (x : Fin m) (A : Linear (Param x)) :
   affineCode (A.relabel (fun s => s.val.code)) = lcode (unparam x A) := by
 suffices h : (A.relabel (fun s => s.val.code)).map
     (fun (c,u) => (Encodable.encode c,u.getD atomOne)) =
     (unparam x A).map (fun (c,u) => (Encodable.encode c,u.code)) by
   simp only [affineCode,lcode,h]
 induction A with
 | nil => rfl
 | cons t A ih =>
   rcases t with ⟨c,u⟩
   cases u <;> simp [Linear.relabel,unparam,atomOne,Symbol.code] at ih ⊢ <;> exact ih
def step (S : List ℕ) (q : Tok ℕ) : List ℕ :=
 let a := S.getD 0 atomFalse
 let b := S.getD 1 atomFalse
 if q.tag = 0 then atomFalse :: S
 else if q.tag = 1 then qNeg (atomLt (affineCode q.affine) termZero) :: S
 else if q.tag = 2 then atomDvd (q.modulus+1) (affineCode q.affine) :: S
 else if q.tag = 3 then qNeg a :: S.tail
 else if q.tag = 4 then qConj b a :: S.tail.tail
 else if q.tag = 5 then qDisj b a :: S.tail.tail
 else atomFalse :: S
def emitFlat (T : List (Tok ℕ)) : ℕ :=
 (T.foldl step []).getD 0 atomFalse
private theorem fromPres_stack {m : ℕ} (x : Fin m) (F : Expr (Param x)) (S : List ℕ) :
   ((F.relabel (fun s => s.val.code)).tokenize.foldl step S) = (fromPres x F).code :: S := by
 induction F generalizing S with
 | falsity => rfl
 | nonneg a t =>
   simp [Expr.relabel,Expr.tokenize,step,affineCode_unparam,fromPres,Form.code,
     nonstrict,qNeg,atomLt,termZero,lcode]
 | dvd d a t =>
   simp [Expr.relabel,Expr.tokenize,step,affineCode_unparam,fromPres,Form.code,atomDvd]
 | neg F ih =>
   simp [Expr.relabel,Expr.tokenize,List.foldl_append,ih,step,fromPres,Form.code,qNeg]
 | conj F G ihF ihG =>
   simp [Expr.relabel,Expr.tokenize,List.foldl_append,ihF,ihG,step,fromPres,Form.code,qConj]
 | disj F G ihF ihG =>
   simp [Expr.relabel,Expr.tokenize,List.foldl_append,ihF,ihG,step,fromPres,Form.code,qDisj]
theorem emitFlat_fromPres {m : ℕ} (x : Fin m) (F : Expr (Param x)) :
   emitFlat (F.relabel (fun s => s.val.code)).tokenize = (fromPres x F).code := by
 simp [emitFlat,fromPres_stack]
private theorem nodePR (t : ℕ) : Primrec (Nat.pair t) :=
 Primrec₂.natPair.comp (Primrec.const t) Primrec.id
private theorem binaryPR (t : ℕ) : Primrec₂ (fun a b => Nat.pair t (Nat.pair a b)) :=
 (nodePR t).comp₂ Primrec₂.natPair
private theorem affineCodePR : Primrec affineCode := by
 have hval : Primrec (fun v : ℤ × Option ℕ => (Encodable.encode v.1,v.2.getD atomOne)) :=
   (Primrec.encode.comp Primrec.fst).pair (Primrec.option_getD.comp Primrec.snd (Primrec.const atomOne))
 exact Primrec.encode.comp (Primrec.list_map Primrec.id (hval.comp Primrec.snd).to₂)
set_option maxHeartbeats 900000 in
private theorem stepPR : Primrec₂ step := by
 have ht : Primrec (fun z : List ℕ × Tok ℕ => z.2.tag) :=
   Primrec.fst.comp Primrec.snd
 have hd : Primrec (fun z : List ℕ × Tok ℕ => z.2.modulus+1) :=
   Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
 have hA : Primrec (fun z : List ℕ × Tok ℕ => affineCode z.2.affine) :=
   affineCodePR.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
 have ha : Primrec (fun z : List ℕ × Tok ℕ => z.1.getD 0 atomFalse) :=
   (Primrec.list_getD atomFalse).comp Primrec.fst (Primrec.const 0)
 have hb : Primrec (fun z : List ℕ × Tok ℕ => z.1.getD 1 atomFalse) :=
   (Primrec.list_getD atomFalse).comp Primrec.fst (Primrec.const 1)
 have ht1 : Primrec (fun z : List ℕ × Tok ℕ => z.1.tail) :=
   Primrec.list_tail.comp Primrec.fst
 have ht2 : Primrec (fun z : List ℕ × Tok ℕ => z.1.tail.tail) :=
   Primrec.list_tail.comp ht1
 have h0 : Primrec (fun z : List ℕ × Tok ℕ => atomFalse :: z.1) :=
   Primrec.list_cons.comp (Primrec.const atomFalse) Primrec.fst
 have h1 : Primrec (fun z : List ℕ × Tok ℕ => qNeg (atomLt (affineCode z.2.affine) termZero) :: z.1) :=
   Primrec.list_cons.comp ((nodePR 5).comp ((binaryPR 2).comp hA (Primrec.const termZero))) Primrec.fst
 have h2 : Primrec (fun z : List ℕ × Tok ℕ => atomDvd (z.2.modulus+1) (affineCode z.2.affine) :: z.1) :=
   Primrec.list_cons.comp ((binaryPR 3).comp hd hA) Primrec.fst
 have h3 : Primrec (fun z : List ℕ × Tok ℕ => qNeg (z.1.getD 0 atomFalse) :: z.1.tail) :=
   Primrec.list_cons.comp ((nodePR 5).comp ha) ht1
 have h4 : Primrec (fun z : List ℕ × Tok ℕ =>
     qConj (z.1.getD 1 atomFalse) (z.1.getD 0 atomFalse) :: z.1.tail.tail) :=
   Primrec.list_cons.comp ((binaryPR 6).comp hb ha) ht2
 have h5 : Primrec (fun z : List ℕ × Tok ℕ =>
     qDisj (z.1.getD 1 atomFalse) (z.1.getD 0 atomFalse) :: z.1.tail.tail) :=
   Primrec.list_cons.comp ((binaryPR 7).comp hb ha) ht2
 exact (Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) h0
   (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) h1
   (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) h2
   (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) h3
   (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) h4
   (Primrec.ite (Primrec.eq.comp ht (Primrec.const 5)) h5 h0)))))).to₂
theorem emitFlat_primrec : Primrec emitFlat := by
 have hfold : Primrec (fun T => (T : List (Tok ℕ)).foldl step ([] : List ℕ)) :=
   Primrec.list_foldl Primrec.id (Primrec.const []) (stepPR.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
 exact (Primrec.list_getD atomFalse).comp hfold (Primrec.const 0)
def inputTokens {m : ℕ} (x : Fin m) (F : Form m) : List (Tok ℕ) :=
 ((Expr.conj (.nonneg 1 []) (toPres x F)).relabel (fun s => s.val.code)).tokenize
def emitProject (T : List (Tok ℕ)) : ℕ :=
 emitFlat (rawEliminate T)
theorem emitProject_correct {m : ℕ} (x : Fin m) (F : Form m) :
   emitProject (inputTokens x F) = (projectNat x F).code := by
 rw [emitProject,inputTokens,Expr.tokenEliminate,Expr.eliminate_relabel,emitFlat_fromPres]
 rfl
theorem emitProject_primrec : Primrec emitProject :=
 emitFlat_primrec.comp RawCompiler.rawEliminate_primrec
end FlatEmit
end RadixElim.Flat.PowerRemove
end
section
namespace LTS.NatFlatAux
open RadixElim.Flat
abbrev Batch (n : ℕ) := Σ m, Chain n m
def Batch.add {n : ℕ} (B : Batch n) (A : LTerm n) : Batch n :=
 ⟨B.1+1, B.2.append (.cons (renameTerm B.2.base A) .nil)⟩
theorem Batch.add_run {n : ℕ} (p : ℕ) (B : Batch n) (A : LTerm n) (v : Fin n → ℕ) :
   (B.add A).2.run p v = Fin.snoc (B.2.run p v) (logVal p v A) := by
 simp [Batch.add,Chain.run_append,Chain.run,logVal,Chain.base_correct]
def Batch.addAll {n : ℕ} (B : Batch n) (L : List (LTerm n)) : Batch n :=
 L.foldl Batch.add B
def Batch.fromList {n : ℕ} (L : List (LTerm n)) : Batch n :=
 Batch.addAll ⟨n,.nil⟩ L
private theorem ofFn_snoc {n : ℕ} (v : Fin n → ℕ) (x : ℕ) :
   List.ofFn (Fin.snoc v x) = List.ofFn v ++ [x] := by
 rw [List.ofFn_succ_last]
 simp
theorem Batch.addAll_run {n : ℕ} (p : ℕ) (B : Batch n) (L : List (LTerm n))
   (v : Fin n → ℕ) : List.ofFn ((B.addAll L).2.run p v) =
     List.ofFn (B.2.run p v) ++ L.map (logVal p v) := by
 induction L generalizing B with
 | nil => simp [Batch.addAll]
 | cons A L ih =>
   change List.ofFn (((B.add A).addAll L).2.run p v) =
     List.ofFn (B.2.run p v) ++ (A::L).map (logVal p v)
   have he : List.ofFn ((B.add A).2.run p v) =
       List.ofFn (B.2.run p v) ++ [logVal p v A] :=
     (congrArg (@List.ofFn ℕ (B.1+1)) (B.add_run p A v)).trans
       (ofFn_snoc (B.2.run p v) (logVal p v A))
   rw [ih,he]
   simp [List.append_assoc]
theorem Batch.fromList_run {n : ℕ} (p : ℕ) (L : List (LTerm n)) (v : Fin n → ℕ) :
   List.ofFn ((Batch.fromList L).2.run p v) = List.ofFn v ++ L.map (logVal p v) :=
 Batch.addAll_run p ⟨n,.nil⟩ L v
theorem Batch.fromList_size {n : ℕ} (L : List (LTerm n)) :
   (Batch.fromList L).1 = n + L.length := by
 have h := congrArg List.length (Batch.fromList_run 2 L (fun _ => 0))
 simpa only [List.length_ofFn,List.length_append,List.length_map] using h
def Batch.newSlot {n : ℕ} (L : List (LTerm n)) (i : Fin L.length) :
   Fin (Batch.fromList L).1 :=
 ⟨n+i.val, by rw [Batch.fromList_size]; exact Nat.add_lt_add_left i.isLt n⟩
theorem Batch.newSlot_correct {n : ℕ} (p : ℕ) (L : List (LTerm n)) (v : Fin n → ℕ)
   (i : Fin L.length) :
   (Batch.fromList L).2.run p v (Batch.newSlot L i) = logVal p v L[i.val] := by
 have hm : n + i.val < (Batch.fromList L).1 := (Batch.newSlot L i).isLt
 have h := congrArg (fun a : List ℕ => a[n+i.val]?) (Batch.fromList_run p L v)
 have hr : (List.ofFn v).length ≤ n+i.val := by simp
 simp only [List.getElem?_ofFn, dif_pos hm, List.getElem?_append_right hr, List.length_ofFn,
   Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
   Option.map_some, Option.some.injEq] at h
 exact h
end LTS.NatFlatAux
end
section
namespace LTS.NatFlatAux
open RadixElim.Flat
def emitLog (p : ℕ) {n : ℕ} (A : LTerm n) : Form (n+1) :=
 PowerRemove.logGraph p (renameTerm Fin.castSucc A) (Fin.last n)
theorem emitLog_correct (p : ℕ) (hp : 1 < p) {n : ℕ} (A : LTerm n)
   (v : Fin n → ℕ) (x : ℕ) :
   (emitLog p A).natRealize p (Fin.snoc v x) ↔ x = logVal p v A := by
 rw [emitLog,PowerRemove.logGraph_correct p hp,FixedPowerCover.logGuard_iff p hp,
   renameTerm_correct]
 have h : (Fin.snoc v x) ∘ Fin.castSucc = v := by
   funext i
   simp
 simp [h,logVal]
theorem emitLog_qf (p : ℕ) {n : ℕ} (A : LTerm n) : QF (emitLog p A) := by
 simp [emitLog,QF,PowerRemove.logGraph,PowerRemove.posLog,PowerRemove.nonstrict]
end LTS.NatFlatAux
end
section
namespace RadixElim.Flat.PowerRemove
open FixedPowerCover
open LTS.NatFlatAux
abbrev Scope (n m : ℕ) := Fin m → Option (Fin n)
def mask {n m : ℕ} (σ : Scope n m) : Fin m → Bool := fun i => (σ i).isNone
def agrees {n m : ℕ} (σ : Scope n m) (v : Fin n → ℕ) (w : Fin m → ℕ) : Prop :=
 ∀ i j, σ i = some j → w i = v j
def scopeSymbol {n m : ℕ} (σ : Scope n m) : Symbol m → Option (Symbol n)
 | .one => some .one
 | .v i => (σ i).map .v
 | .powAbs i => (σ i).map .powAbs
def scopeTerm {n m : ℕ} (σ : Scope n m) (A : LTerm m) : LTerm n :=
 A.filterMap fun (c,s) => (scopeSymbol σ s).map (fun t => (c,t))
theorem scopeTerm_correct {n m : ℕ} (p : ℕ) (σ : Scope n m) (v : Fin n → ℕ)
   (w : Fin m → ℕ) (hσ : agrees σ v w) (A : LTerm m) :
   neval p v (scopeTerm σ A) = neval p w (external (mask σ) A) := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c,s⟩
   cases s with
   | one =>
     simp [scopeTerm,scopeSymbol,external,isBound,neval,nval] at ih ⊢
     linarith only [ih]
   | v i =>
     cases h : σ i with
     | none => simpa [scopeTerm,scopeSymbol,external,isBound,mask,neval,nval,h] using ih
     | some j =>
       have hv := hσ i j h
       simp [scopeTerm,scopeSymbol,external,isBound,mask,neval,nval,h,hv] at ih ⊢
       linarith only [ih]
   | powAbs i =>
     cases h : σ i with
     | none => simpa [scopeTerm,scopeSymbol,external,isBound,mask,neval,nval,h] using ih
     | some j =>
       have hv := hσ i j h
       simp [scopeTerm,scopeSymbol,external,isBound,mask,neval,nval,h,hv] at ih ⊢
       linarith only [ih]
theorem external_strip_eq {m : ℕ} (b : Fin m → Bool) (x : Fin m) (A : LTerm m)
   (hx : b x=true) : external b (strip x A) = external b A := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c,s⟩
   cases s with
   | one => simp [external,strip,isBound,isPow] at ih ⊢; exact ih
   | v i =>
     cases h : b i <;> simp [external,strip,isBound,isPow,h] at ih ⊢ <;> exact ih
   | powAbs i =>
     by_cases h : i=x
     · subst i
       simpa [external,strip,isBound,isPow,hx] using ih
     · cases hi : b i <;> simp [external,strip,isBound,isPow,h,hi] at ih ⊢ <;> exact ih
theorem external_rename {m t : ℕ} (f : Fin m → Fin t) (b : Fin m → Bool)
   (c : Fin t → Bool) (hf : ∀ i, c (f i)=b i) (A : LTerm m) :
   external c (renameTerm f A) = renameTerm f (external b A) := by
 have hs (s : Symbol m) : isBound c (renameSym f s) = isBound b s := by cases s <;> simp [isBound,renameSym,hf]
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨k,s⟩
   cases h : isBound b s <;> simp [external,renameTerm,hs,h] at ih ⊢ <;> exact ih
def collect {m : ℕ} : Form m → List (LTerm m)
 | .eq A B | .lt A B => [diff A B]
 | .dvd _ A => [A]
 | .falsity => []
 | .neg F => collect F
 | .conj F G | .disj F G => collect F ++ collect G
 | .some _ => []
def idxL {α : Type} (L M : List α) (i : Fin L.length) : Fin (L++M).length :=
 ⟨i.val, by simp only [List.length_append]; omega⟩
def idxR {α : Type} (L M : List α) (i : Fin M.length) : Fin (L++M).length :=
 ⟨L.length+i.val, by simp only [List.length_append]; omega⟩
@[simp] theorem get_idxL {α : Type} (L M : List α) (i : Fin L.length) :
   (L++M).get (idxL L M i)=L.get i := by
 simp [List.get_eq_getElem,idxL,List.getElem_append_left,i.isLt]
@[simp] theorem get_idxR {α : Type} (L M : List α) (i : Fin M.length) :
   (L++M).get (idxR L M i)=M.get i := by
 rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_append_right]
 · congr 1
   change L.length+(i:ℕ)-L.length=i
   omega
 · change L.length ≤ L.length+(i:ℕ)
   omega
def tag {m : ℕ} (F : Form m) {t : ℕ} (f : Fin m → Fin t)
   (g : Fin (collect F).length → Fin t) : Logged t :=
 match F with
 | .eq A B => .compare false (renameTerm f (diff A B)) (g ⟨0,by simp [collect]⟩)
 | .lt A B => .compare true (renameTerm f (diff A B)) (g ⟨0,by simp [collect]⟩)
 | .dvd d A => .divides d (renameTerm f A) (g ⟨0,by simp [collect]⟩)
 | .falsity => .falsity
 | .neg A => .neg (tag A f g)
 | .conj A B => .conj (tag A f (g ∘ idxL (collect A) (collect B)))
     (tag B f (g ∘ idxR (collect A) (collect B)))
 | .disj A B => .disj (tag A f (g ∘ idxL (collect A) (collect B)))
     (tag B f (g ∘ idxR (collect A) (collect B)))
 | .some _ => .falsity
theorem tag_original {m t : ℕ} (p : ℕ) (F : Form m) (f : Fin m → Fin t)
   (g : Fin (collect F).length → Fin t) (w : Fin t → ℕ) (h : QF F) :
   (tag F f g).original.natRealize p w ↔ F.natRealize p (w ∘ f) := by
 induction F with
 | eq A B => simp [tag,Logged.original,comparison,Form.natRealize,sub_eq_zero]
 | lt A B => simp [tag,Logged.original,comparison,Form.natRealize,sub_neg]
 | dvd d A => simp [tag,Logged.original,Form.natRealize]
 | falsity => simp [tag,Logged.original,Form.natRealize]
 | neg F ih => simpa only [tag,Logged.original,Form.natRealize] using not_congr (ih f g h)
 | conj F G ihF ihG =>
   simpa only [tag,Logged.original,Form.natRealize] using and_congr (ihF f _ h.1) (ihG f _ h.2)
 | disj F G ihF ihG =>
   simpa only [tag,Logged.original,Form.natRealize] using or_congr (ihF f _ h.1) (ihG f _ h.2)
 | some F _ => exact False.elim h
theorem tag_request {m t : ℕ} (F : Form m) (f : Fin m → Fin t)
   (g : Fin (collect F).length → Fin t) (s : LTerm t × Fin t)
   (h : s∈(tag F f g).requests) :
   ∃ j : Fin (collect F).length, s=(renameTerm f ((collect F).get j),g j) := by
 induction F with
 | eq A B =>
   refine ⟨⟨0,by simp [collect]⟩,?_⟩
   simpa [tag,Logged.requests,collect] using h
 | lt A B =>
   refine ⟨⟨0,by simp [collect]⟩,?_⟩
   simpa [tag,Logged.requests,collect] using h
 | dvd d A =>
   by_cases hd : d=0
   · refine ⟨⟨0,by simp [collect]⟩,?_⟩
     simpa [tag,Logged.requests,collect,hd] using h
   · simp [tag,Logged.requests,hd] at h
 | falsity => simp [tag,Logged.requests] at h
 | neg F ih => exact ih f g (by simpa only [tag,Logged.requests] using h)
 | conj F G ihF ihG =>
   simp only [tag,Logged.requests] at h
   rcases List.mem_append.mp h with h|h
   · obtain ⟨j,hj⟩ := ihF f (g ∘ idxL (collect F) (collect G)) h
     change s=(renameTerm f ((collect F).get j),g (idxL (collect F) (collect G) j)) at hj
     exact ⟨idxL (collect F) (collect G) j,by simpa only [collect,get_idxL] using hj⟩
   · obtain ⟨j,hj⟩ := ihG f (g ∘ idxR (collect F) (collect G)) h
     change s=(renameTerm f ((collect G).get j),g (idxR (collect F) (collect G) j)) at hj
     exact ⟨idxR (collect F) (collect G) j,by simpa only [collect,get_idxR] using hj⟩
 | disj F G ihF ihG =>
   simp only [tag,Logged.requests] at h
   rcases List.mem_append.mp h with h|h
   · obtain ⟨j,hj⟩ := ihF f (g ∘ idxL (collect F) (collect G)) h
     change s=(renameTerm f ((collect F).get j),g (idxL (collect F) (collect G) j)) at hj
     exact ⟨idxL (collect F) (collect G) j,by simpa only [collect,get_idxL] using hj⟩
   · obtain ⟨j,hj⟩ := ihG f (g ∘ idxR (collect F) (collect G)) h
     change s=(renameTerm f ((collect G).get j),g (idxR (collect F) (collect G) j)) at hj
     exact ⟨idxR (collect F) (collect G) j,by simpa only [collect,get_idxR] using hj⟩
 | some F _ => simp [tag,Logged.requests] at h
def definitions {n m : ℕ} (σ : Scope n m) (F : Form m) : List (LTerm n) :=
 (collect F).map (scopeTerm σ)
def widenedMask {n m : ℕ} (σ : Scope n m) (F : Form m) : Fin (m+(collect F).length) → Bool :=
 Fin.addCases (mask σ) (fun _ => false)
def allocated {m : ℕ} (F : Form m) : Logged (m+(collect F).length) :=
 tag F (Fin.castAdd _) (Fin.natAdd m)
def logAt {n m : ℕ} (p : ℕ) (σ : Scope n m) (F : Form m) (v : Fin n → ℕ)
   (j : Fin (collect F).length) : ℕ := Nat.log p (neval p v (scopeTerm σ ((collect F).get j))).natAbs
def widenedEnv {n m : ℕ} (p : ℕ) (σ : Scope n m) (F : Form m) (v : Fin n → ℕ) (w : Fin m → ℕ) :
   Fin (m+(collect F).length) → ℕ := Fin.addCases w (logAt p σ F v)
@[simp] theorem widenedEnv_old {n m : ℕ} (p : ℕ) (σ : Scope n m) (F : Form m)
   (v : Fin n → ℕ) (w : Fin m → ℕ) : widenedEnv p σ F v w ∘ Fin.castAdd _ = w := by
 funext i
 simp [widenedEnv,Function.comp_def]
theorem allocated_original {n m : ℕ} (p : ℕ) (σ : Scope n m) (F : Form m)
   (v : Fin n → ℕ) (w : Fin m → ℕ) (hq : QF F) :
   (allocated F).original.natRealize p (widenedEnv p σ F v w) ↔ F.natRealize p w := by
 rw [allocated,tag_original p F _ _ _ hq,widenedEnv_old]
theorem allocated_outerLogs {n m : ℕ} (σ : Scope n m) (F : Form m) :
   (allocated F).outerLogs (widenedMask σ F) := by
 intro s hs
 obtain ⟨j,rfl⟩ := tag_request F _ _ s hs
 simp [widenedMask]
theorem allocated_goodLogs {n m : ℕ} (p : ℕ) (hp : 1<p) (σ : Scope n m) (F : Form m)
   (v : Fin n → ℕ) (w : Fin m → ℕ) (ha : agrees σ v w)
   (x : Fin (m+(collect F).length)) (hx : widenedMask σ F x=true) :
   (allocated F).goodLogs p (widenedEnv p σ F v w) (widenedMask σ F) x := by
 intro s hs
 obtain ⟨j,rfl⟩ := tag_request F _ _ s hs
 change logGuard p (neval p (widenedEnv p σ F v w)
   (external (widenedMask σ F) (strip x (renameTerm (Fin.castAdd _) ((collect F).get j)))))
   (widenedEnv p σ F v w (Fin.natAdd m j))
 rw [external_strip_eq _ _ _ hx,
   external_rename (Fin.castAdd _) (mask σ) _ (by intro i; simp [widenedMask]),
   renameTerm_correct,widenedEnv_old,←scopeTerm_correct p σ v w ha]
 exact (logGuard_iff p hp _ _).mpr (by simp [widenedEnv,logAt])
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
variable {n m : ℕ}
def widenedScope (σ : Scope n m) (F : Form m) :
   Scope (n+(collect F).length) (m+(collect F).length) :=
 Fin.addCases (fun i => (σ i).map (Fin.castAdd _)) (fun j => some (Fin.natAdd n j))
def widenedOuter (p : ℕ) (σ : Scope n m) (F : Form m) (v : Fin n → ℕ) :
   Fin (n+(collect F).length) → ℕ := Fin.addCases v (logAt p σ F v)
theorem mask_widenedScope (σ : Scope n m) (F : Form m) :
   mask (widenedScope σ F) = widenedMask σ F := by
 funext i
 refine Fin.addCases ?_ ?_ i
 · intro j
   cases h : σ j <;> simp [mask,widenedScope,widenedMask,h]
 · intro j
   simp [mask,widenedScope,widenedMask]
theorem widened_agrees (p : ℕ) (σ : Scope n m) (F : Form m) (v : Fin n → ℕ)
   (w : Fin m → ℕ) (h : agrees σ v w) :
   agrees (widenedScope σ F) (widenedOuter p σ F v) (widenedEnv p σ F v w) := by
 intro i
 refine Fin.addCases ?_ ?_ i
 · intro j k hk
   cases hs : σ j with
   | none => simp [widenedScope,hs] at hk
   | some l =>
     have hk' : Fin.castAdd (collect F).length l = k := by simpa [widenedScope,hs] using hk
     subst k
     simpa [widenedEnv,widenedOuter] using h j l hs
 · intro j k hk
   have hk' : Fin.natAdd n j = k := by simpa [widenedScope] using hk
   subst k
   simp [widenedEnv,widenedOuter]
theorem definitions_logAt (p : ℕ) (σ : Scope n m) (F : Form m) (v : Fin n → ℕ)
   (j : Fin (collect F).length) :
   let k : Fin (definitions σ F).length := ⟨j.val,by simpa [definitions] using j.isLt⟩
   logAt p σ F v j = Nat.log p (neval p v ((definitions σ F).get k)).natAbs := by
 simp [logAt,definitions,List.get_eq_getElem]
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
open LTS.NatFlatAux
variable {n m : ℕ}
def scopeExists (p : ℕ) (σ : Scope n m) (F : Form m) (v : Fin n → ℕ) : Prop :=
 ∃ w, agrees σ v w ∧ F.natRealize p w
private theorem agrees_update (σ : Scope n m) (v : Fin n → ℕ) (w : Fin m → ℕ)
   (h : agrees σ v w) (x : Fin m) (hx : mask σ x=true) (k : ℕ) :
   agrees σ v (Function.update w x k) := by
 intro i j hij
 have hne : i ≠ x := by
   intro he
   subst i
   simp [mask,hij] at hx
 rw [Function.update_of_ne hne]
 exact h i j hij
theorem widened_recovers (p : ℕ) (σ : Scope n m) (F : Form m) (v : Fin n → ℕ)
   (u : Fin (m+(collect F).length) → ℕ)
   (hu : agrees (widenedScope σ F) (widenedOuter p σ F v) u) :
   ∃ w, agrees σ v w ∧ u=widenedEnv p σ F v w := by
 refine ⟨u ∘ Fin.castAdd _, ?_, ?_⟩
 · intro i j hij
   have h' : widenedScope σ F (Fin.castAdd _ i) = some (Fin.castAdd _ j) := by
     simp [widenedScope,hij]
   simpa [widenedOuter,Function.comp_def] using hu _ _ h'
 · funext i
   refine Fin.addCases ?_ ?_ i
   · intro j
     simp [widenedEnv,Function.comp_def]
   · intro j
     have h' : widenedScope σ F (Fin.natAdd m j) = some (Fin.natAdd n j) := by simp [widenedScope]
     simpa [widenedEnv,widenedOuter] using hu _ _ h'
theorem one_scoped_projection (p : ℕ) (hp : 1<p) (σ : Scope n m) (F : Form m)
   (v : Fin n → ℕ) (hq : QF F) (x : Fin (m+(collect F).length))
   (hx : widenedMask σ F x=true) :
   scopeExists p (widenedScope σ F) ((allocated F).project p (widenedMask σ F) x)
     (widenedOuter p σ F v) ↔ ∃ w, agrees σ v w ∧ F.natRealize p w ∧
       (maximum (widenedMask σ F) x).natRealize p (widenedEnv p σ F v w) := by
 let B := widenedMask σ F
 let Q := allocated F
 have ho := allocated_outerLogs σ F
 constructor
 · rintro ⟨u,ha,hF⟩
   obtain ⟨w,hw,rfl⟩ := widened_recovers p σ F v u ha
   have hlog := allocated_goodLogs p hp σ F v w hw x hx
   obtain ⟨k,hmax,hQ⟩ := (Logged.project_correct p hp _ B x hx Q ho hlog).mp hF
   let u' := Function.update (widenedEnv p σ F v w) x k
   have hu' : agrees (widenedScope σ F) (widenedOuter p σ F v) u' :=
     agrees_update _ _ _ ha x (by rw [mask_widenedScope]; exact hx) k
   obtain ⟨w',hw',he⟩ := widened_recovers p σ F v u' hu'
   change (maximum B x).natRealize p u' at hmax
   change Q.original.natRealize p u' at hQ
   rw [he] at hmax hQ
   exact ⟨w',hw',(allocated_original p σ F v w' hq).mp hQ,hmax⟩
 · rintro ⟨w,hw,hF,hmax⟩
   let u := widenedEnv p σ F v w
   refine ⟨u,widened_agrees p σ F v w hw,?_⟩
   apply (Logged.project_correct p hp u B x hx Q ho (allocated_goodLogs p hp σ F v w hw x hx)).mpr
   refine ⟨u x,?_⟩
   have he : Function.update u x (u x)=u := by
     funext i
     by_cases h : i=x
     · subst i; simp
     · simp [Function.update_of_ne h]
   rw [he]
   exact ⟨hmax,(allocated_original p σ F v w hq).mpr hF⟩
theorem scoped_maxSplit (p : ℕ) (hp : 1<p) (σ : Scope n m) (F : Form m)
   (v : Fin n → ℕ) (hq : QF F) (hn : ∃ j, mask σ j=true) : scopeExists p σ F v ↔
     ∃ x, widenedMask σ F x=true ∧
       scopeExists p (widenedScope σ F) ((allocated F).project p (widenedMask σ F) x)
         (widenedOuter p σ F v) := by
 constructor
 · rintro ⟨w,hw,hF⟩
   have hb : ∃ j, widenedMask σ F j=true := by
     obtain ⟨j,hj⟩ := hn
     exact ⟨Fin.castAdd _ j,by simpa [widenedMask] using hj⟩
   obtain ⟨x,hx,hmax⟩ := some_maximum p (widenedEnv p σ F v w) (widenedMask σ F) hb
   exact ⟨x,hx,(one_scoped_projection p hp σ F v hq x hx).mpr ⟨w,hw,hF,hmax⟩⟩
 · rintro ⟨x,hx,h⟩
   obtain ⟨w,hw,hF,_⟩ := (one_scoped_projection p hp σ F v hq x hx).mp h
   exact ⟨w,hw,hF⟩
theorem fromPres_qf (x : Fin m) (F : PresQE.Expr (Param x)) : QF (fromPres x F) := by
 induction F <;> simp [fromPres,QF,nonstrict, *]
theorem Logged.project_qf (p : ℕ) (b : Fin m → Bool) (x : Fin m) (F : Logged m) :
   QF (F.project p b x) := fromPres_qf x _
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
variable {m : ℕ}
def NoRead (x : Fin m) (A : LTerm m) : Prop := ∀ a∈A, allowed x a.2=true
def MatrixNoRead (x : Fin m) : Form m → Prop
 | .eq A B | .lt A B => NoRead x A ∧ NoRead x B
 | .dvd _ A => NoRead x A
 | .falsity => True
 | .neg F => MatrixNoRead x F
 | .conj F G | .disj F G => MatrixNoRead x F ∧ MatrixNoRead x G
 | .some _ => False
@[simp] theorem noRead_empty (x : Fin m) : NoRead x ([] : LTerm m) := by simp [NoRead]
@[simp] theorem unparam_noRead (x : Fin m) (T : PresQE.Linear (Param x)) : NoRead x (unparam x T) :=
 unparam_allowed x T
theorem fromPres_noRead (x : Fin m) (F : PresQE.Expr (Param x)) : MatrixNoRead x (fromPres x F) := by
 induction F <;> simp [fromPres,nonstrict,MatrixNoRead, *]
@[simp] theorem projectNat_noRead (x : Fin m) (F : Form m) : MatrixNoRead x (projectNat x F) :=
 fromPres_noRead x _
@[simp] theorem Logged.project_noRead (p : ℕ) (b : Fin m → Bool) (x : Fin m) (F : Logged m) :
   MatrixNoRead x (F.project p b x) := projectNat_noRead x _
private theorem noRead_eval (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (k : ℕ) (A : LTerm m)
   (h : NoRead x A) : neval p (Function.update z x k) A = neval p z A := by
 unfold neval
 congr 1
 apply List.map_congr_left
 rintro ⟨c,s⟩ ht
 have hs : allowed x s=true := h _ ht
 cases s with
 | one => rfl
 | v j =>
   have hne : j ≠ x := by simpa [allowed,isVar,isPow] using hs
   simp [nval,Function.update_of_ne hne]
 | powAbs j =>
   have hne : j ≠ x := by simpa [allowed,isVar,isPow] using hs
   simp [nval,Function.update_of_ne hne]
theorem matrixNoRead_update (p : ℕ) (z : Fin m → ℕ) (x : Fin m) (k : ℕ) (F : Form m)
   (h : MatrixNoRead x F) : F.natRealize p (Function.update z x k) ↔ F.natRealize p z := by
 induction F with
 | eq A B =>
   have h' : NoRead x A ∧ NoRead x B := h
   simp only [Form.natRealize,noRead_eval p z x k A h'.1,noRead_eval p z x k B h'.2]
 | lt A B =>
   have h' : NoRead x A ∧ NoRead x B := h
   simp only [Form.natRealize,noRead_eval p z x k A h'.1,noRead_eval p z x k B h'.2]
 | dvd d A =>
   have h' : NoRead x A := h
   simp only [Form.natRealize,noRead_eval p z x k A h']
 | falsity => rfl
 | neg F ih => exact not_congr (ih z x h)
 | conj F G ihF ihG => exact and_congr (ihF z x h.1) (ihG z x h.2)
 | disj F G ihF ihG => exact or_congr (ihF z x h.1) (ihG z x h.2)
 | some F _ => exact False.elim h
end RadixElim.Flat.PowerRemove
namespace RadixElim.Flat.PowerRemove
open LTS.NatFlatAux
variable {n m : ℕ}
def fixedScope (σ : Scope n m) (x : Fin m) : Scope (n+1) m := fun i =>
 if i=x then some (Fin.last n) else (σ i).map Fin.castSucc
def fixedOuter (v : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.snoc (α := fun _ => ℕ) v 0
@[simp] theorem mask_fixedScope (σ : Scope n m) (x i : Fin m) :
   mask (fixedScope σ x) i = if i=x then false else mask σ i := by
 by_cases h : i=x
 · simp [mask,fixedScope,h]
 · cases hs : σ i <;> simp [mask,fixedScope,h,hs]
theorem scopeExists_fixed (p : ℕ) (σ : Scope n m) (x : Fin m) (F : Form m)
   (v : Fin n → ℕ) (hx : mask σ x=true) (hF : MatrixNoRead x F) :
   scopeExists p (fixedScope σ x) F (fixedOuter v) ↔ scopeExists p σ F v := by
 constructor
 · rintro ⟨w,ha,hFw⟩
   refine ⟨w,?_,hFw⟩
   intro i j hij
   have hne : i≠x := by intro he; subst i; simp [mask,hij] at hx
   have hij' : fixedScope σ x i=some j.castSucc := by simp [fixedScope,hne,hij]
   simpa [fixedOuter] using ha i _ hij'
 · rintro ⟨w,ha,hFw⟩
   refine ⟨Function.update w x 0,?_,(matrixNoRead_update p w x 0 F hF).mpr hFw⟩
   intro i j hij
   by_cases hne : i=x
   · subst i
     have hj : Fin.last n = j := by simpa [fixedScope] using hij
     subst j
     simp [fixedOuter]
   · cases hh : σ i with
     | none => simp [fixedScope,hne,hh] at hij
     | some k =>
       have hj : k.castSucc = j := by simpa [fixedScope,hne,hh] using hij
       subst j
       simpa [fixedOuter,Function.update_of_ne hne] using ha i k hh
theorem scoped_maxSplit_fixed (p : ℕ) (hp : 1<p) (σ : Scope n m) (F : Form m)
   (v : Fin n → ℕ) (hq : QF F) (hn : ∃ j, mask σ j=true) : scopeExists p σ F v ↔
     ∃ x, widenedMask σ F x=true ∧
       scopeExists p (fixedScope (widenedScope σ F) x)
         ((allocated F).project p (widenedMask σ F) x) (fixedOuter (widenedOuter p σ F v)) := by
 rw [scoped_maxSplit p hp σ F v hq hn]
 apply exists_congr
 intro x
 apply and_congr_right
 intro hx
 exact (scopeExists_fixed p (widenedScope σ F) x _ _
   (by simpa [mask_widenedScope] using hx) ((allocated F).project_noRead p (widenedMask σ F) x)).symm
theorem fixedOuter_log (p : ℕ) (v : Fin n → ℕ) :
   fixedOuter v = Fin.snoc (α := fun _ => ℕ) v (logVal p v []) := by
 simp [fixedOuter,logVal,neval]
end RadixElim.Flat.PowerRemove
namespace LTS.NatFlatAux
open RadixElim.Flat RadixElim.Flat.PowerRemove
structure Work (n : ℕ) where
 out : ℕ
 full : ℕ
 chain : Chain n out
 scope : Scope out full
 matrix : Form full
 qf : QF matrix
def Work.sat (p : ℕ) {n : ℕ} (S : Work n) (v : Fin n → ℕ) : Prop :=
 scopeExists p S.scope S.matrix (S.chain.run p v)
def active {n m : ℕ} (σ : Scope n m) : Finset (Fin m) := Finset.univ.filter fun i => mask σ i=true
def Work.level {n : ℕ} (S : Work n) := (active S.scope).card
@[simp] theorem mem_active {n m : ℕ} (σ : Scope n m) (i : Fin m) :
   i∈active σ ↔ mask σ i=true := by simp [active]
theorem active_fixed {n m : ℕ} (σ : Scope n m) (x : Fin m) :
   active (fixedScope σ x) = (active σ).erase x := by
 ext i
 by_cases h : i=x <;> simp [h]
theorem active_widened {n m : ℕ} (σ : Scope n m) (F : Form m) :
   active (widenedScope σ F) = (active σ).map (Fin.castAddEmb (collect F).length) := by
 ext i
 refine Fin.addCases ?_ ?_ i
 · intro j
   constructor
   · intro h
     exact Finset.mem_map.mpr ⟨j,by simpa [mask_widenedScope,widenedMask] using h,rfl⟩
   · intro h
     obtain ⟨k,hk,he⟩ := Finset.mem_map.mp h
     have hj : k=j := (Fin.castAddEmb (collect F).length).injective he
     subst k
     simpa [mask_widenedScope,widenedMask] using hk
 · intro j
   constructor
   · intro h
     simp [mask_widenedScope,widenedMask] at h
   · intro h
     obtain ⟨k,_,he⟩ := Finset.mem_map.mp h
     have hi := congrArg Fin.val he
     change (k:ℕ)=m+j.val at hi
     omega
private theorem Chain.cast_run {a b c : ℕ} (p : ℕ) (D : Chain a b) (h : b=c)
   (v : Fin a → ℕ) (i : Fin c) :
   ((h ▸ D : Chain a c).run p v) i = D.run p v (Fin.cast h.symm i) := by subst c; rfl
def Work.batchTerms {n : ℕ} (S : Work n) : List (LTerm S.out) := definitions S.scope S.matrix
theorem Work.batchSize {n : ℕ} (S : Work n) :
   (Batch.fromList S.batchTerms).1 = S.out+(collect S.matrix).length := by
 simpa [Work.batchTerms,definitions] using Batch.fromList_size S.batchTerms
def Work.typedBatch {n : ℕ} (S : Work n) : Chain S.out (S.out+(collect S.matrix).length) :=
 S.batchSize ▸ (Batch.fromList S.batchTerms).2
theorem Work.typedBatch_run {n : ℕ} (p : ℕ) (S : Work n) (v : Fin S.out → ℕ) :
   S.typedBatch.run p v = widenedOuter p S.scope S.matrix v := by
 funext i
 refine Fin.addCases ?_ ?_ i
 · intro j
   have hb : S.typedBatch.base j = Fin.castAdd _ j := Fin.ext (S.typedBatch.base_val j)
   have hr := congrFun (S.typedBatch.base_correct p v) j
   change S.typedBatch.run p v (S.typedBatch.base j) = v j at hr
   simpa [hb,widenedOuter] using hr
 · intro j
   let j' : Fin S.batchTerms.length := ⟨j.val,by simpa [Work.batchTerms,definitions] using j.isLt⟩
   have hi : Fin.cast S.batchSize.symm (Fin.natAdd S.out j)=Batch.newSlot S.batchTerms j' := rfl
   rw [Work.typedBatch,Chain.cast_run,hi,Batch.newSlot_correct]
   simpa [widenedOuter,logVal,Work.batchTerms,j',List.get_eq_getElem] using
     (definitions_logAt p S.scope S.matrix v j).symm
def Work.chainNext {n : ℕ} (S : Work n) : Chain n (S.out+(collect S.matrix).length+1) :=
 S.chain.append (S.typedBatch.append (.cons [] .nil))
theorem Work.chainNext_run {n : ℕ} (p : ℕ) (S : Work n) (v : Fin n → ℕ) :
   S.chainNext.run p v = fixedOuter (widenedOuter p S.scope S.matrix (S.chain.run p v)) := by
 simp only [Work.chainNext,Chain.run_append,Work.typedBatch_run,Chain.run,←fixedOuter_log]
def Work.next (p : ℕ) {n : ℕ} (S : Work n) (x : Fin (S.full+(collect S.matrix).length)) : Work n :=
 ⟨_,_,S.chainNext,fixedScope (widenedScope S.scope S.matrix) x,
   (allocated S.matrix).project p (widenedMask S.scope S.matrix) x,
   (allocated S.matrix).project_qf p (widenedMask S.scope S.matrix) x⟩
def Work.step (p : ℕ) {n : ℕ} (S : Work n) : List (Work n) :=
 ((List.finRange _).filter (widenedMask S.scope S.matrix)).map (S.next p)
theorem Work.next_decrease (p : ℕ) {n : ℕ} (S : Work n) (x : Fin (S.full+(collect S.matrix).length))
   (hx : widenedMask S.scope S.matrix x=true) : (S.next p x).level+1=S.level := by
 change (active (fixedScope (widenedScope S.scope S.matrix) x)).card+1=(active S.scope).card
 rw [active_fixed,Finset.card_erase_add_one]
 · simp [active_widened]
 · simpa [mask_widenedScope] using hx
theorem Work.step_decrease (p : ℕ) {n : ℕ} (S T : Work n) (h : T∈S.step p) : T.level+1=S.level := by
 obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
 exact S.next_decrease p x (List.mem_filter.mp hx).2
theorem Work.step_sound (p : ℕ) (hp : 1<p) {n : ℕ} (S : Work n) (v : Fin n → ℕ)
   (h : 0<S.level) : S.sat p v ↔ ∃ T∈S.step p, T.sat p v := by
 have hne : ∃ x, mask S.scope x=true := by
   obtain ⟨x,hx⟩ := Finset.card_pos.mp h
   exact ⟨x,(mem_active _ _).mp hx⟩
 rw [Work.sat,scoped_maxSplit_fixed p hp S.scope S.matrix (S.chain.run p v) S.qf hne]
 have hn (x : Fin (S.full+(collect S.matrix).length)) : (S.next p x).sat p v ↔
     scopeExists p (fixedScope (widenedScope S.scope S.matrix) x)
       ((allocated S.matrix).project p (widenedMask S.scope S.matrix) x)
       (fixedOuter (widenedOuter p S.scope S.matrix (S.chain.run p v))) := by
   simp [Work.sat,Work.next,Work.chainNext_run]
 constructor
 · rintro ⟨x,hx,hT⟩
   exact ⟨S.next p x,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨by simp,hx⟩,rfl⟩,(hn x).mpr hT⟩
 · rintro ⟨T,hT,h⟩
   obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hT
   exact ⟨x,(List.mem_filter.mp hx).2,(hn x).mp h⟩
def qfShadow : {m : ℕ} → Form m → Form m
 | _, .eq A B => .eq A B
 | _, .lt A B => .lt A B
 | _, .dvd d A => .dvd d A
 | _, .falsity => .falsity
 | _, .neg F => .neg (qfShadow F)
 | _, .conj F G => .conj (qfShadow F) (qfShadow G)
 | _, .disj F G => .disj (qfShadow F) (qfShadow G)
 | _, .some _ => .falsity
theorem qfShadow_qf {m : ℕ} (F : Form m) : QF (qfShadow F) := by
 induction F <;> simp [qfShadow,QF, *]
theorem qfShadow_eq {m : ℕ} (F : Form m) (h : QF F) : qfShadow F=F := by
 induction F with
 | eq A B => rfl
 | lt A B => rfl
 | dvd d A => rfl
 | falsity => rfl
 | neg F ih => simp [qfShadow,ih h]
 | conj F G ihF ihG => simp [qfShadow,ihF h.1,ihG h.2]
 | disj F G ihF ihG => simp [qfShadow,ihF h.1,ihG h.2]
 | some F _ => exact False.elim h
theorem Chain.guards_qf' (p : ℕ) {n m : ℕ} (D : Chain n m) : QF (D.guards (@emitLog p)) := by
 induction D with
 | nil => trivial
 | cons A D ih => simpa [Chain.guards,QF,rename_qf,emitLog_qf] using ih
def startScope (n m : ℕ) : Scope n m := fun i => if h:i.val<n then some ⟨i.val,h⟩ else none
def Work.initial (p : ℕ) {n : ℕ} (P : Packet (n+1)) : Work n :=
 ⟨n,P.size,.nil,startScope n P.size,
   .conj (P.chain.guards (@emitLog p)) (qfShadow P.matrix),
   ⟨P.chain.guards_qf' p,qfShadow_qf _⟩⟩
theorem startScope_agrees {n : ℕ} (P : Packet (n+1)) (v : Fin n → ℕ) (w : Fin P.size → ℕ) :
   agrees (startScope n P.size) v w ↔ ∀ i : Fin n, w (P.chain.base i.castSucc)=v i := by
 constructor
 · intro h i
   apply h _ i
   have hi : (P.chain.base i.castSucc).val=i.val := P.chain.base_val i.castSucc
   simp [startScope,hi,i.isLt]
 · intro h i j hij
   have hi : i.val<n := by
     by_contra! hin
     simp [startScope,show ¬i.val<n by omega] at hij
   have hj : i.val=j.val := by
     have hfin : (⟨i.val,hi⟩:Fin n)=j := by simpa [startScope,hi] using hij
     exact congrArg Fin.val hfin
   have hidx : i=P.chain.base j.castSucc := Fin.ext (hj.trans (P.chain.base_val j.castSucc).symm)
   rw [hidx]
   exact h j
theorem Work.start_sound (p : ℕ) (hp : 1<p) {n : ℕ} (P : Packet (n+1))
   (v : Fin n → ℕ) (hq : QF P.matrix) : (Work.initial p P).sat p v ↔ ∃ x, P.holds p (Fin.snoc v x) := by
 rw [P.oneBinderBlock p (@emitLog p) (@emitLog_correct p hp) v]
 simp only [Work.sat,Work.initial,Chain.run,scopeExists,startScope_agrees,qfShadow_eq _ hq]
end LTS.NatFlatAux
namespace LTS.CertificateSearch
end LTS.CertificateSearch
end
section
namespace SemBlock
section Driver
variable {σ : Type}
def expand (step : σ → List σ) (q : List σ) : List σ :=
 q.flatMap step
def roll (step : σ → List σ) (n : ℕ) (q : List σ) : List σ :=
 (expand step)^[n] q
theorem roll_succ (step : σ → List σ) (n : ℕ) (q : List σ) :
   roll step (n+1) q = roll step n (expand step q) := by
 simp [roll, Function.iterate_succ_apply]
theorem roll_zero (step : σ → List σ) (q : List σ) :
   roll step 0 q = q := rfl
theorem roll_terminal (step : σ → List σ) (level : σ → ℕ)
   (hstep : ∀ s t, t ∈ step s → level t + 1 = level s)
   (n : ℕ) (q : List σ) (hlevel : ∀ s ∈ q, level s = n) :
   ∀ t ∈ roll step n q, level t = 0 := by
 induction n generalizing q with
 | zero => simpa only [roll_zero] using hlevel
 | succ n ih =>
   have hnew : ∀ s ∈ expand step q, level s = n := by
     intro s hs
     obtain ⟨r,hr,hr'⟩ := List.mem_flatMap.mp hs
     have h := hstep r s hr'
     rw [hlevel r hr] at h
     omega
   rw [roll_succ]
   exact ih _ hnew
theorem roll_truth (step : σ → List σ) (level : σ → ℕ) (P : σ → Prop)
   (hrank : ∀ s t, t ∈ step s → level t + 1 = level s)
   (hstep : ∀ s, 0 < level s → (P s ↔ ∃ t ∈ step s, P t))
   (n : ℕ) (q : List σ) (hlevel : ∀ s ∈ q, level s = n) :
   (∃ t ∈ roll step n q, P t) ↔ ∃ t ∈ q, P t := by
 induction n generalizing q with
 | zero => rw [roll_zero]
 | succ n ih =>
   have hnew : ∀ s ∈ expand step q, level s = n := by
     intro s hs
     obtain ⟨r,hr,hr'⟩ := List.mem_flatMap.mp hs
     have h := hrank r s hr'
     rw [hlevel r hr] at h
     omega
   rw [roll_succ, ih _ hnew]
   constructor
   · rintro ⟨t,ht,hP⟩
     obtain ⟨s,hs,hst⟩ := List.mem_flatMap.mp ht
     exact ⟨s,hs,(hstep s (by rw [hlevel s hs]; omega)).mpr ⟨t,hst,hP⟩⟩
   · rintro ⟨s,hs,hP⟩
     obtain ⟨t,ht,hP⟩ := (hstep s (by rw [hlevel s hs]; omega)).mp hP
     exact ⟨t,List.mem_flatMap.mpr ⟨s,hs,ht⟩,hP⟩
theorem roll_primrec [Primcodable σ] {step : σ → List σ} (h : Primrec step) :
   Primrec₂ (roll step) := by
 have he : Primrec (expand step) :=
   Primrec.list_flatMap Primrec.id (h.comp Primrec.snd).to₂
 have hg : Primrec (fun z : (ℕ×List σ) × (ℕ×List σ) => expand step z.2.2) :=
   he.comp (Primrec.snd.comp Primrec.snd)
 refine (Primrec.nat_rec' Primrec.fst Primrec.snd hg.to₂).to₂.of_eq ?_
 intro n q
 induction n with
 | zero => rfl
 | succ n ih =>
   change expand step _ = _
   rw [ih]
   exact (Function.iterate_succ_apply' _ _ _).symm
end Driver
end SemBlock
end
section
namespace LTS.NatFlatAux
open RadixElim.Flat
def Packet.join {n : ℕ} : List (Packet n) → Packet n
 | [] => Packet.pure .falsity
 | P::Q => Packet.merge (@Form.disj) P (Packet.join Q)
theorem Packet.join_correct {n : ℕ} (p : ℕ) (L : List (Packet n)) (v : Fin n → ℕ) :
   (Packet.join L).holds p v ↔ ∃ P ∈ L, P.holds p v := by
 induction L with
 | nil => simp [Packet.join,Packet.pure,Packet.holds,Chain.run,Form.natRealize]
 | cons P Q ih =>
   rw [Packet.join,Packet.merge_correct p _ _ _ (@Form.disj) Or (fun _ _ _ => Iff.rfl),ih]
   simp [List.mem_cons,exists_or,or_and_right]
theorem Packet.join_qf {n : ℕ} (L : List (Packet n))
   (h : ∀ P ∈ L, QF P.matrix) : QF (Packet.join L).matrix := by
 induction L with
 | nil => trivial
 | cons P Q ih =>
   have hP := h P (by simp)
   have hQ := ih (fun X hX => h X (by simp [hX]))
   simpa [Packet.join,Packet.merge,QF,rename_qf] using And.intro hP hQ
structure BlockEngine (p n : ℕ) where
 State : Type
 initial : Packet (n+1) → State
 level : State → ℕ
 step : State → List State
 finish : State → Packet n
 sat : State → (Fin n → ℕ) → Prop
 decrease : ∀ s t, t ∈ step s → level t + 1 = level s
 step_sound : ∀ s v, 0 < level s → (sat s v ↔ ∃ t ∈ step s, sat t v)
 start_sound : ∀ P v, QF P.matrix → (sat (initial P) v ↔ ∃ x, P.holds p (Fin.snoc v x))
 finish_sound : ∀ s v, level s = 0 → ((finish s).holds p v ↔ sat s v)
 finish_qf : ∀ s, level s = 0 → QF (finish s).matrix
def BlockEngine.results {p n : ℕ} (E : BlockEngine p n) (P : Packet (n+1)) : List E.State :=
 SemBlock.roll E.step (E.level (E.initial P)) [E.initial P]
theorem BlockEngine.results_terminal {p n : ℕ} (E : BlockEngine p n) (P : Packet (n+1)) :
   ∀ s ∈ E.results P, E.level s = 0 :=
 SemBlock.roll_terminal E.step E.level E.decrease _ _ (by simp)
def BlockEngine.project {p n : ℕ} (E : BlockEngine p n) (P : Packet (n+1)) : Packet n :=
 Packet.join ((E.results P).map E.finish)
theorem BlockEngine.project_qf {p n : ℕ} (E : BlockEngine p n) (P : Packet (n+1)) :
   QF (E.project P).matrix := by
 apply Packet.join_qf
 intro A hA
 obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hA
 exact E.finish_qf s (E.results_terminal P s hs)
theorem BlockEngine.project_sound {p n : ℕ} (E : BlockEngine p n) (P : Packet (n+1))
   (v : Fin n → ℕ) (hq : QF P.matrix) :
   (E.project P).holds p v ↔ ∃ x, P.holds p (Fin.snoc v x) := by
 rw [BlockEngine.project, Packet.join_correct]
 have h : (∃ A ∈ (E.results P).map E.finish, A.holds p v) ↔
     ∃ s ∈ E.results P, E.sat s v := by
   constructor
   · rintro ⟨A,hA,h⟩
     obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hA
     exact ⟨s,hs,(E.finish_sound s v (E.results_terminal P s hs)).mp h⟩
   · rintro ⟨s,hs,h⟩
     exact ⟨_,List.mem_map.mpr ⟨s,hs,rfl⟩,(E.finish_sound s v (E.results_terminal P s hs)).mpr h⟩
 rw [h]
 have hroll := SemBlock.roll_truth E.step E.level (fun s => E.sat s v)
   E.decrease (fun s => E.step_sound s v)
   (E.level (E.initial P)) [E.initial P] (by simp)
 simpa [BlockEngine.results, E.start_sound P v hq] using hroll
def evalWithEngine (p : ℕ) (E : (n : ℕ) → BlockEngine p n) (F : Form 0) : Bool :=
 closedEval p (fun {j} => (E j).project) F
theorem evalWithEngine_sound (p : ℕ) (E : (n : ℕ) → BlockEngine p n) (F : Form 0) :
   evalWithEngine p E F = true ↔ F.natRealize p Fin.elim0 :=
 closedEval_guarded_sound p (fun {j} => (E j).project)
   (fun {j} => (E j).project_sound) (fun {j} P _ => (E j).project_qf P) F
end LTS.NatFlatAux
end
section
namespace LTS.NatFlatAux.RawWorkCode
open RadixElim.Flat RadixElim.Flat.PowerRemove
abbrev Code := ℕ × (ℕ × (List ℕ × (List (Option ℕ) × ℕ)))
abbrev PacketCode := ℕ × (List ℕ × ℕ)
def chainCodes : {n m : ℕ} → Chain n m → List ℕ
 | _,_,.nil => []
 | _,_,.cons t D => lcode t :: chainCodes D
@[simp] theorem chainCodes_append {n m k : ℕ} (D : Chain n m) (E : Chain m k) :
   chainCodes (D.append E) = chainCodes D ++ chainCodes E := by
 induction D <;> simp [Chain.append,chainCodes, *]
@[simp] theorem chainCodes_cast {a b c : ℕ} (D : Chain a b) (h : b=c) :
   chainCodes (h ▸ D : Chain a c) = chainCodes D := by subst c; rfl
theorem lcode_stable {n m : ℕ} (A : LTerm n) (f : Fin n → Fin m)
   (h : ∀ i,(f i).val=i.val) : lcode (renameTerm f A) = lcode A := by
 have hs (t : Symbol n) : (renameSym f t).code=t.code := by
   cases t <;> simp [renameSym,Symbol.code,h]
 simp [lcode,renameTerm,List.map_map,Function.comp_def,hs]
theorem batchCodes_add {n : ℕ} (B : Batch n) (A : LTerm n) :
   chainCodes (B.add A).2 = chainCodes B.2 ++ [lcode A] := by
 have h := lcode_stable A B.2.base B.2.base_val
 simp [Batch.add,chainCodes,h]
theorem batchCodes_addAll {n : ℕ} (B : Batch n) (L : List (LTerm n)) :
   chainCodes (B.addAll L).2 = chainCodes B.2 ++ L.map lcode := by
 induction L generalizing B with
 | nil => simp [Batch.addAll]
 | cons A L ih =>
   change chainCodes (((B.add A).addAll L).2) = chainCodes B.2 ++ (A::L).map lcode
   rw [ih,batchCodes_add]
   simp
theorem batchCodes_list {n : ℕ} (L : List (LTerm n)) :
   chainCodes (Batch.fromList L).2 = L.map lcode := by
 simp [Batch.fromList,batchCodes_addAll,chainCodes]
theorem chainCodes_next {n : ℕ} (S : Work n) :
   chainCodes S.chainNext =
     chainCodes S.chain ++ S.batchTerms.map lcode ++ [FlatEmit.termZero] := by
 simp [Work.chainNext,Work.typedBatch,batchCodes_list,chainCodes,FlatEmit.termZero,lcode]
def scopeCodes {n m : ℕ} (s : Scope n m) : List (Option ℕ) :=
 List.ofFn (fun i => (s i).map Fin.val)
@[simp] theorem scopeCodes_len {n m : ℕ} (s : Scope n m) : (scopeCodes s).length=m := by
 simp [scopeCodes]
def scopeMask (a : List (Option ℕ)) : List Bool := a.map Option.isNone
theorem maskCodes {n m : ℕ} (s : Scope n m) :
   scopeMask (scopeCodes s) = List.ofFn (mask s) := by
 have h : ∀ (a : Option (Fin n)), (a.map Fin.val).isNone=a.isNone := by
   intro a
   cases a <;> rfl
 simp only [scopeMask,scopeCodes,List.map_ofFn]
 congr 1
 funext i
 exact h (s i)
def ofWork {n : ℕ} (S : Work n) : Code :=
 (S.out,S.full,chainCodes S.chain,scopeCodes S.scope,S.matrix.code)
def ofPacket {n : ℕ} (P : Packet n) : PacketCode :=
 (P.size,chainCodes P.chain,P.matrix.code)
def rank (s : Code) : ℕ :=
 (s.2.2.2.1.filter Option.isNone).length
theorem rank_ofWork {n : ℕ} (S : Work n) : rank (ofWork S) = S.level := by
 let L := (List.finRange S.full).filter (mask S.scope)
 have hL : L.toFinset = active S.scope := by
   ext i
   simp [L,active]
 have hN : L.Nodup := (List.nodup_finRange _).filter _
 have hC : rank (ofWork S)=L.length := by
   have h (a : Fin S.full) : ((S.scope a).map Fin.val).isNone = mask S.scope a := by
     cases e : S.scope a <;> simp [mask,e]
   simp [rank,ofWork,scopeCodes,List.ofFn_eq_map,List.filter_map,L,Function.comp_def,h]
 rw [hC,←List.toFinset_card_of_nodup hN,hL]
 rfl
theorem nonePR : Primrec (@Option.isNone ℕ) :=
 (Primrec.not.comp Primrec.option_isSome).of_eq (fun a => by cases a <;> rfl)
theorem maskPR : Primrec scopeMask :=
 Primrec.list_map Primrec.id (nonePR.comp Primrec.snd).to₂
theorem rankPR : Primrec rank := by
 have h : Primrec (fun a : List (Option ℕ) => a.filter Option.isNone) := by
   have h' := Primrec.listFilter (Primrec.eq.comp nonePR (Primrec.const true))
   refine h'.of_eq ?_
   intro a
   congr 1
   funext q
   cases q <;> rfl
 exact Primrec.list_length.comp <|
   h.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
theorem roll_code {σ ρ : Type} (f : σ → ρ) (ts : σ → List σ) (rs : ρ → List ρ)
   (hs : ∀ s, rs (f s) = (ts s).map f) (d : ℕ) (q : List σ) :
   SemBlock.roll rs d (q.map f) = (SemBlock.roll ts d q).map f := by
 have hq (L : List σ) :
     SemBlock.expand rs (L.map f) = (SemBlock.expand ts L).map f := by
   simp [SemBlock.expand,List.flatMap_map,List.map_flatMap,hs]
 induction d generalizing q with
 | zero => rfl
 | succ d ih =>
   rw [SemBlock.roll_succ,SemBlock.roll_succ,hq,ih]
def results (step : Code → List Code) (s : Code) : List Code :=
 SemBlock.roll step (rank s) [s]
theorem results_primrec {step : Code → List Code} (h : Primrec step) :
   Primrec (results step) :=
 (SemBlock.roll_primrec h).comp rankPR
   (Primrec.list_cons.comp Primrec.id (Primrec.const []))
theorem results_code (p : ℕ) {n : ℕ} (S : Work n) {step : Code → List Code}
   (h : ∀ T : Work n, step (ofWork T) = (T.step p).map ofWork) :
   results step (ofWork S) =
     (SemBlock.roll (Work.step p) S.level [S]).map ofWork := by
 rw [results,rank_ofWork]
 exact roll_code ofWork (Work.step p) step h S.level [S]
def project (init : PacketCode → Code) (step : Code → List Code)
   (finish : Code → PacketCode) (join : List PacketCode → PacketCode) (c : PacketCode) :
   PacketCode :=
 join ((results step (init c)).map finish)
theorem project_code (p : ℕ) {n : ℕ} (P : Packet (n+1))
   {init : PacketCode → Code} {step : Code → List Code} {finish : Code → PacketCode}
   {join : List PacketCode → PacketCode} (fin : Work n → Packet n)
   (hi : init (ofPacket P) = ofWork (Work.initial p P))
   (hs : ∀ T : Work n, step (ofWork T) = (T.step p).map ofWork)
   (hf : ∀ T, T.level=0 → finish (ofWork T) = ofPacket (fin T))
   (hf_qf : ∀ T, T.level=0 → QF (fin T).matrix)
   (hj : ∀ L : List (Packet n), (∀ A∈L, QF A.matrix) →
     join (L.map ofPacket) = ofPacket (Packet.join L)) :
   project init step finish join (ofPacket P) =
     ofPacket (Packet.join
       ((SemBlock.roll (Work.step p) (Work.initial p P).level [Work.initial p P]).map fin)) := by
 let W := Work.initial p P
 let Q := SemBlock.roll (Work.step p) W.level [W]
 rw [project,hi,results_code p W hs]
 have he : (Q.map ofWork).map finish = (Q.map fin).map ofPacket := by
   rw [List.map_map,List.map_map]
   apply List.map_congr_left
   intro T hT
   exact hf T (SemBlock.roll_terminal (Work.step p) Work.level (Work.step_decrease p)
     W.level [W] (by simp) T hT)
 have hqf : ∀ A∈Q.map fin, QF A.matrix := by
   intro A hA
   obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hA
   exact hf_qf T (SemBlock.roll_terminal (Work.step p) Work.level (Work.step_decrease p)
     W.level [W] (by simp) T hT)
 change join ((Q.map ofWork).map finish) = _
 rw [he,hj _ hqf]
end LTS.NatFlatAux.RawWorkCode
end
section
namespace RadixElim.Flat.PowerRemove
open PresQE
namespace FlatRead
abbrev Post := List (Tok ℕ)
abbrev TermPayload := List (ℕ × ℕ)
def fallback : Post := [Tok.op 0]
def codeLin {m : ℕ} (A : LTerm m) : Linear ℕ :=
 A.map fun (c,s) => (c,some s.code)
def readLin (c : ℕ) : Linear ℕ :=
 ((Encodable.decode c : Option TermPayload).getD []).map
   (fun (i,u) => ((Encodable.decode i : Option ℤ).getD 0,some u))
@[simp] theorem readLin_lcode {m : ℕ} (A : LTerm m) : readLin (lcode A) = codeLin A := by
 unfold readLin lcode codeLin
 simp only [Encodable.encodek,Option.getD_some,List.map_map]
 apply List.map_congr_left
 rintro ⟨a,b⟩ _
 simp only [Function.comp_apply,Encodable.encodek,Option.getD_some]
@[simp] theorem codeLin_append {m : ℕ} (A B : LTerm m) :
   codeLin (A++B) = codeLin A ++ codeLin B := by simp [codeLin]
@[simp] theorem codeLin_mul {m : ℕ} (c : ℤ) (A : LTerm m) :
   codeLin (mul c A) = (codeLin A).scale c := by
 simp [codeLin,mul,Linear.scale,List.map_map,Function.comp_def]
def splitOne (x : ℕ) (a : ℤ × Option ℕ) (q : ℤ × Linear ℕ) : ℤ × Linear ℕ :=
 if a.2 = some (Nat.pair 1 x) then (a.1+q.1,q.2)
 else if a.2 = some (Nat.pair 2 x) then q
 else (q.1,a::q.2)
def splitTerm (x : ℕ) (A : Linear ℕ) : ℤ × Linear ℕ :=
 A.foldr (splitOne x) (0,[])
theorem splitTerm_code {m : ℕ} (x : Fin m) (A : LTerm m) :
   splitTerm x.val (codeLin A) =
     (linCoeff x A, (linParam x A).relabel (fun s => s.val.code)) := by
 induction A with
 | nil => rfl
 | cons a A ih =>
   rcases a with ⟨c,s⟩
   have hh : splitTerm x.val (codeLin ((c,s)::A)) =
       splitOne x.val (c,some s.code) (splitTerm x.val (codeLin A)) := rfl
   rw [hh,ih]
   cases s with
   | one =>
     simp [splitOne,Symbol.code,Nat.pair_eq_pair,linCoeff,linParam,
       allowed,isVar,isPow,Linear.relabel,Option.unattach] <;> exact ⟨_,rfl,rfl⟩
   | v j =>
     by_cases h : j=x
     · subst j; simp [splitOne,Symbol.code,linCoeff,linParam,
         allowed,isVar,isPow,Linear.relabel,Option.unattach]
     · have hn : j.val ≠ x.val := fun h' => h (Fin.ext h')
       simp [splitOne,Symbol.code,Nat.pair_eq_pair,linCoeff,linParam,
         allowed,isVar,isPow,Linear.relabel,Option.unattach,h,hn] <;> exact ⟨_,rfl,rfl⟩
   | powAbs j =>
     by_cases h : j=x
     · subst j; simp [splitOne,Symbol.code,Nat.pair_eq_pair,linCoeff,linParam,
         allowed,isVar,isPow,Linear.relabel,Option.unattach]
     · have hn : j.val ≠ x.val := fun h' => h (Fin.ext h')
       simp [splitOne,Symbol.code,Nat.pair_eq_pair,linCoeff,linParam,
         allowed,isVar,isPow,Linear.relabel,Option.unattach,h,hn] <;> exact ⟨_,rfl,rfl⟩
def nonnegToken (x : ℕ) (A : Linear ℕ) : Tok ℕ :=
 let q := splitTerm x A
 Tok.mk 1 0 q.1 q.2
def eqZeroTokens (x : ℕ) (A : Linear ℕ) : Post :=
 [nonnegToken x A, nonnegToken x (A.scale (-1)), Tok.op 4]
def ltTokens (x : ℕ) (A B : Linear ℕ) : Post :=
 [nonnegToken x (B ++ A.scale (-1) ++ [(-1,some FlatEmit.atomOne)])]
def dvdTokens (x d : ℕ) (A : Linear ℕ) : Post :=
 if d = 0 then eqZeroTokens x A
 else let q := splitTerm x A
      [Tok.mk 2 (d-1) q.1 q.2]
private theorem nonnegToken_eq {m : ℕ} (x : Fin m) (A : LTerm m) :
   ((qeNonneg x A).relabel (fun s => s.val.code)).tokenize =
     [nonnegToken x.val (codeLin A)] := by
 simp [qeNonneg,Expr.relabel,Expr.tokenize,nonnegToken,splitTerm_code]
private theorem eqZeroTokens_eq {m : ℕ} (x : Fin m) (A : LTerm m) :
   (qeEqZero x A |>.relabel (fun s => s.val.code)).tokenize =
     eqZeroTokens x.val (codeLin A) := by
 simp only [qeEqZero,Expr.relabel,Expr.tokenize, nonnegToken_eq, eqZeroTokens, codeLin_mul]
 rfl
private theorem ltTokens_eq {m : ℕ} (x : Fin m) (A B : LTerm m) :
   ((toPres x (.lt A B)).relabel (fun s => s.val.code)).tokenize =
     ltTokens x.val (codeLin A) (codeLin B) := by
 rw [toPres,nonnegToken_eq]
 have hc : codeLin (cnst (m:=m) (-1)) = [(-1,some FlatEmit.atomOne)] := rfl
 simp [diff,ltTokens,hc]
private theorem dvdTokens_eq {m : ℕ} (x : Fin m) (d : ℕ) (A : LTerm m) :
   ((toPres x (.dvd d A)).relabel (fun s => s.val.code)).tokenize =
     dvdTokens x.val d (codeLin A) := by
 by_cases h : d = 0
 · simp [toPres,dvdTokens,h,eqZeroTokens_eq]
 · simp [toPres,dvdTokens,h,Expr.relabel,Expr.tokenize,splitTerm_code]
def scanNode (x c : ℕ) (Q : List Post) : Post :=
 let tag := c.unpair.1
 let u := c.unpair.2
 let a := u.unpair.1
 let b := u.unpair.2
 if tag = 1 then eqZeroTokens x (readLin a ++ (readLin b).scale (-1))
 else if tag = 2 then ltTokens x (readLin a) (readLin b)
 else if tag = 3 then dvdTokens x a (readLin b)
 else if tag = 5 then Q.getD u fallback ++ [Tok.op 3]
 else if tag = 6 then Q.getD a fallback ++ Q.getD b fallback ++ [Tok.op 4]
 else if tag = 7 then Q.getD a fallback ++ Q.getD b fallback ++ [Tok.op 5]
 else fallback
def table (x : ℕ) : ℕ → List Post
 | 0 => []
 | n+1 =>
   let q := table x n
   q ++ [scanNode x n q]
def scan (x c : ℕ) : Post :=
 scanNode x c (table x c)
@[simp] theorem table_length (x n : ℕ) : (table x n).length = n := by
 induction n <;> simp [table, *]
theorem table_get (x n i : ℕ) (h : i < n) :
   (table x n).getD i fallback = scan x i := by
 induction n with
 | zero => omega
 | succ n ih =>
   rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi | hn
   · have hh : i < (table x n).length := by simpa using hi
     rw [table, List.getD_eq_getElem?_getD, List.getElem?_append_left hh,
       ← List.getD_eq_getElem?_getD]
     exact ih hi
   · subst i
     simp only [table, List.getD_eq_getElem?_getD,
       List.getElem?_append_right (le_of_eq (table_length x n)), table_length,
       Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, scan]
private theorem right_lt_pair (tag c : ℕ) (h : 0 < tag) :
   c < Nat.pair tag c := by
 unfold Nat.pair
 split
 · have hc : 1 ≤ c := by omega
   have he : c ≤ c*c := by simpa using Nat.mul_le_mul_right c hc
   omega
 · omega
theorem scan_code {m : ℕ} (x : Fin m) (F : Form m) :
   scan x.val F.code = ((toPres x F).relabel (fun s => s.val.code)).tokenize := by
 induction F with
 | eq A B =>
   simp [scan,scanNode,Form.code, toPres, eqZeroTokens_eq, diff]
 | lt A B =>
   simp [scan,scanNode,Form.code,ltTokens_eq]
 | dvd d A =>
   simp [scan,scanNode,Form.code,dvdTokens_eq]
 | falsity =>
   simp [scan,scanNode,Form.code,toPres,Expr.relabel,Expr.tokenize,fallback]
 | neg F ih =>
   have h : F.code < Nat.pair 5 F.code := right_lt_pair _ _ (by decide)
   have ht := (table_get x.val _ _ h).trans (ih x)
   simp only [List.getD_eq_getElem?_getD] at ht
   simp [scan,scanNode,Form.code,ht,toPres,Expr.relabel,Expr.tokenize]
 | conj F G ihF ihG =>
   have hb := right_lt_pair 6 (Nat.pair F.code G.code) (by decide)
   have hF := (Nat.left_le_pair F.code G.code).trans_lt hb
   have hG := (Nat.right_le_pair F.code G.code).trans_lt hb
   have htF := (table_get x.val _ _ hF).trans (ihF x)
   have htG := (table_get x.val _ _ hG).trans (ihG x)
   simp only [List.getD_eq_getElem?_getD] at htF htG
   simp [scan,scanNode,Form.code,htF,htG,toPres,Expr.relabel,Expr.tokenize]
 | disj F G ihF ihG =>
   have hb := right_lt_pair 7 (Nat.pair F.code G.code) (by decide)
   have hF := (Nat.left_le_pair F.code G.code).trans_lt hb
   have hG := (Nat.right_le_pair F.code G.code).trans_lt hb
   have htF := (table_get x.val _ _ hF).trans (ihF x)
   have htG := (table_get x.val _ _ hG).trans (ihG x)
   simp only [List.getD_eq_getElem?_getD] at htF htG
   simp [scan,scanNode,Form.code,htF,htG,toPres,Expr.relabel,Expr.tokenize]
 | some F ih =>
   simp [scan,scanNode,Form.code,toPres,Expr.relabel,Expr.tokenize,fallback]
def input (x c : ℕ) : Post :=
 Tok.mk 1 0 1 [] :: (scan x c ++ [Tok.op 4])
theorem input_code {m : ℕ} (x : Fin m) (F : Form m) :
   input x.val F.code = FlatEmit.inputTokens x F := by
 simp [input,FlatEmit.inputTokens,scan_code,Expr.relabel,Expr.tokenize]
def rawProject (x c : ℕ) : ℕ :=
 FlatEmit.emitProject (input x c)
theorem rawProject_code {m : ℕ} (x : Fin m) (F : Form m) :
   rawProject x.val F.code = (projectNat x F).code := by
 rw [rawProject,input_code,FlatEmit.emitProject_correct]
section Primitive
open RadixRaw
private theorem onePR {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
   (h : Primrec f) : Primrec (fun z => [f z]) :=
 Primrec.list_cons.comp h (Primrec.const [])
private theorem nodePR (t : ℕ) : Primrec (Nat.pair t) :=
 Primrec₂.natPair.comp (Primrec.const t) Primrec.id
private theorem readLinPR : Primrec readLin := by
 have hList : Primrec (fun c : ℕ => (Encodable.decode c : Option TermPayload).getD []) :=
   Primrec.option_getD.comp Primrec.decode (Primrec.const [])
 have hInt : Primrec (fun c : ℕ => (Encodable.decode c : Option ℤ).getD 0) :=
   Primrec.option_getD.comp Primrec.decode (Primrec.const 0)
 have hCell : Primrec (fun z : ℕ × ℕ => ((Encodable.decode z.1 : Option ℤ).getD 0,some z.2)) :=
   (hInt.comp Primrec.fst).pair (Primrec.option_some.comp Primrec.snd)
 exact Primrec.list_map hList (hCell.comp Primrec.snd).to₂
private theorem splitOnePR :
   Primrec (fun z : ℕ × ((ℤ × Option ℕ) × (ℤ × Linear ℕ)) => splitOne z.1 z.2.1 z.2.2) := by
 have a : Primrec (fun z : ℕ × ((ℤ × Option ℕ) × (ℤ × Linear ℕ)) => z.2.1) :=
   Primrec.fst.comp Primrec.snd
 have q : Primrec (fun z : ℕ × ((ℤ × Option ℕ) × (ℤ × Linear ℕ)) => z.2.2) :=
   Primrec.snd.comp Primrec.snd
 exact Primrec.ite
   (Primrec.eq.comp (Primrec.snd.comp a) (Primrec.option_some.comp ((nodePR 1).comp Primrec.fst)))
   ((int_add_primrec.comp (Primrec.fst.comp a) (Primrec.fst.comp q)).pair (Primrec.snd.comp q))
   (Primrec.ite
     (Primrec.eq.comp (Primrec.snd.comp a) (Primrec.option_some.comp ((nodePR 2).comp Primrec.fst)))
     q ((Primrec.fst.comp q).pair (Primrec.list_cons.comp a (Primrec.snd.comp q))))
private theorem splitTermPR : Primrec₂ splitTerm :=
 (Primrec.list_foldr Primrec.snd (Primrec.const (0,[]))
   (splitOnePR.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).to₂
private theorem nonnegTokenPR : Primrec₂ nonnegToken :=
 ((Primrec.const 1).pair ((Primrec.const 0).pair (splitTermPR.comp Primrec.fst Primrec.snd))).to₂
private theorem negScalePR : Primrec (fun A : Linear ℕ => A.scale (-1)) := by
 exact Primrec.list_map Primrec.id
   ((int_mul_primrec.comp (Primrec.const (-1)) (Primrec.fst.comp Primrec.snd)).pair
     (Primrec.snd.comp Primrec.snd)).to₂
private theorem eqZeroTokensPR : Primrec₂ eqZeroTokens :=
 (Primrec.list_cons.comp (nonnegTokenPR.comp Primrec.fst Primrec.snd)
   (Primrec.list_cons.comp (nonnegTokenPR.comp Primrec.fst (negScalePR.comp Primrec.snd))
     (Primrec.const [Tok.op 4]))).to₂
private theorem ltTokensPR :
   Primrec (fun z : ℕ × (Linear ℕ × Linear ℕ) => ltTokens z.1 z.2.1 z.2.2) := by
 have a : Primrec (fun z : ℕ × (Linear ℕ × Linear ℕ) => z.2.1) := Primrec.fst.comp Primrec.snd
 have b : Primrec (fun z : ℕ × (Linear ℕ × Linear ℕ) => z.2.2) := Primrec.snd.comp Primrec.snd
 exact onePR <| nonnegTokenPR.comp Primrec.fst
   (Primrec.list_append.comp
     (Primrec.list_append.comp b (negScalePR.comp a)) (Primrec.const [(-1,some FlatEmit.atomOne)]))
private theorem dvdTokensPR :
   Primrec (fun z : ℕ × (ℕ × Linear ℕ) => dvdTokens z.1 z.2.1 z.2.2) := by
 have d : Primrec (fun z : ℕ × (ℕ × Linear ℕ) => z.2.1) := Primrec.fst.comp Primrec.snd
 have a : Primrec (fun z : ℕ × (ℕ × Linear ℕ) => z.2.2) := Primrec.snd.comp Primrec.snd
 exact Primrec.ite (Primrec.eq.comp d (Primrec.const 0))
   (eqZeroTokensPR.comp Primrec.fst a)
   (onePR ((Primrec.const 2).pair
     ((Primrec.nat_sub.comp d (Primrec.const 1)).pair (splitTermPR.comp Primrec.fst a))))
set_option maxHeartbeats 1200000 in
private theorem scanNodePR :
   Primrec (fun z : ℕ × (ℕ × List Post) => scanNode z.1 z.2.1 z.2.2) := by
 let S := ℕ × (ℕ × List Post)
 have c : Primrec (fun z : S => z.2.1) := Primrec.fst.comp Primrec.snd
 have Q : Primrec (fun z : S => z.2.2) := Primrec.snd.comp Primrec.snd
 have k : Primrec (fun z : S => z.2.1.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp c)
 have u : Primrec (fun z : S => z.2.1.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp c)
 have a : Primrec (fun z : S => z.2.1.unpair.2.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp u)
 have b : Primrec (fun z : S => z.2.1.unpair.2.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp u)
 have A := readLinPR.comp a
 have B := readLinPR.comp b
 have g (v : S → ℕ) (hv : Primrec v) :
     Primrec (fun z : S => z.2.2.getD (v z) fallback) :=
   (Primrec.list_getD fallback).comp Q hv
 have app (t : ℕ) :
     Primrec (fun z : S => z.2.2.getD z.2.1.unpair.2.unpair.1 fallback ++
       z.2.2.getD z.2.1.unpair.2.unpair.2 fallback ++ [Tok.op t]) :=
   Primrec.list_append.comp (Primrec.list_append.comp (g _ a) (g _ b)) (Primrec.const [Tok.op t])
 exact Primrec.ite (Primrec.eq.comp k (Primrec.const 1))
   (eqZeroTokensPR.comp Primrec.fst (Primrec.list_append.comp A (negScalePR.comp B)))
   (Primrec.ite (Primrec.eq.comp k (Primrec.const 2))
     (ltTokensPR.comp (Primrec.fst.pair (A.pair B)))
     (Primrec.ite (Primrec.eq.comp k (Primrec.const 3))
       (dvdTokensPR.comp (Primrec.fst.pair (a.pair B)))
       (Primrec.ite (Primrec.eq.comp k (Primrec.const 5))
         (Primrec.list_append.comp (g _ u) (Primrec.const [Tok.op 3]))
         (Primrec.ite (Primrec.eq.comp k (Primrec.const 6)) (app 4)
           (Primrec.ite (Primrec.eq.comp k (Primrec.const 7)) (app 5) (Primrec.const fallback))))))
private theorem tablePR : Primrec₂ table := by
 let D := (ℕ × ℕ) × (ℕ × List Post)
 have hq : Primrec (fun z : D => z.2.2) := Primrec.snd.comp Primrec.snd
 have hi : Primrec (fun z : D => z.2.1) := Primrec.fst.comp Primrec.snd
 have hx : Primrec (fun z : D => z.1.1) := Primrec.fst.comp Primrec.fst
 have hh : Primrec (fun z : D => z.2.2 ++ [scanNode z.1.1 z.2.1 z.2.2]) :=
   Primrec.list_concat.comp hq (scanNodePR.comp (hx.pair (hi.pair hq)))
 refine (Primrec.nat_rec' Primrec.snd (Primrec.const []) hh.to₂).to₂.of_eq ?_
 intro x n
 induction n with
 | zero => rfl
 | succ n ih =>
   change (Nat.rec (motive := fun _ => List Post) []
     (fun i q => q ++ [scanNode x i q]) n) ++
     [scanNode x n (Nat.rec (motive := fun _ => List Post) []
       (fun i q => q ++ [scanNode x i q]) n)] = table x (n+1)
   rw [ih]; rfl
theorem scan_primrec : Primrec₂ scan :=
 (scanNodePR.comp (Primrec.fst.pair (Primrec.snd.pair tablePR))).to₂
theorem input_primrec : Primrec₂ input :=
 (Primrec.list_cons.comp (Primrec.const (Tok.mk 1 0 1 []))
   (Primrec.list_append.comp scan_primrec (Primrec.const [Tok.op 4]))).to₂
theorem rawProject_primrec : Primrec₂ rawProject :=
 FlatEmit.emitProject_primrec.comp₂ input_primrec
end Primitive
end FlatRead
end RadixElim.Flat.PowerRemove
end
section
namespace LTS.NatFlatAux.RawWorkCode
open RadixElim.Flat RadixElim.Flat.PowerRemove
structure Ops where
 defsC : List (Option ℕ) → ℕ → List ℕ
 maxC : ℕ → ℕ → List Bool → ℕ
 rewriteC : ℕ → ℕ → ℕ → List Bool → ℕ → ℕ
structure Ops.Correct (p : ℕ) (O : Ops) : Prop where
 defs_eq : ∀ {n m : ℕ} (σ : Scope n m) (F : Form m), QF F →
   O.defsC (scopeCodes σ) F.code = (definitions σ F).map lcode
 max_eq : ∀ {n m : ℕ} (σ : Scope n m) (F : Form m) (x : Fin (m+(collect F).length)),
   QF F → widenedMask σ F x=true →
   O.maxC (m+(collect F).length) x.val (List.ofFn (mask σ)) = (maximum (widenedMask σ F) x).code
 rewrite_eq : ∀ {n m : ℕ} (σ : Scope n m) (F : Form m) (x : Fin (m+(collect F).length)),
   QF F → widenedMask σ F x=true →
   O.rewriteC (m+(collect F).length) x.val m (List.ofFn (mask σ)) F.code =
     ((allocated F).rewrite p (widenedMask σ F) x).code
def activeAt (s : Code) (i : ℕ) : Bool :=
 (scopeMask s.2.2.2.1).getD i false
def widenCell (s : Code) (i : ℕ) : Option ℕ :=
 if i<s.2.1 then s.2.2.2.1.getD i none
 else some (s.1+(i-s.2.1))
def pinCell (s : Code) (d x i : ℕ) : Option ℕ :=
 if i=x then some (s.1+d) else widenCell s i
def pinScope (s : Code) (d x : ℕ) : List (Option ℕ) :=
 (List.range (s.2.1+d)).map (pinCell s d x)
private theorem val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
 apply List.ext_getElem
 · simp
 · intro i hi hj
   simp [List.finRange]
theorem activeAt_code {n : ℕ} (S : Work n) (i : Fin (S.full+(collect S.matrix).length)) :
   activeAt (ofWork S) i.val = widenedMask S.scope S.matrix i := by
 refine Fin.addCases ?_ ?_ i
 · intro j
   simp [activeAt,ofWork,maskCodes,widenedMask,List.getD_eq_getElem?_getD,j.isLt]
 · intro j
   have hj : ¬ S.full+j.val<S.full := by omega
   simp [activeAt,ofWork,maskCodes,widenedMask,List.getD_eq_getElem?_getD,hj]
theorem widenCell_code {n : ℕ} (S : Work n) (i : Fin (S.full+(collect S.matrix).length)) :
   widenCell (ofWork S) i.val = (widenedScope S.scope S.matrix i).map Fin.val := by
 refine Fin.addCases ?_ ?_ i
 · intro j
   cases h : S.scope j <;>
     simp [widenCell,ofWork,widenedScope,scopeCodes,j.isLt,h]
 · intro j
   have hj : ¬ S.full+j.val<S.full := by omega
   simp [widenCell,ofWork,widenedScope,hj]
theorem pinCell_code {n : ℕ} (S : Work n) (x i : Fin (S.full+(collect S.matrix).length)) :
   pinCell (ofWork S) (collect S.matrix).length x.val i.val =
     (fixedScope (widenedScope S.scope S.matrix) x i).map Fin.val := by
 by_cases h : i=x
 · subst i
   simp [pinCell,ofWork,fixedScope]
 · have hval : i.val ≠ x.val := fun e => h (Fin.ext e)
   simp only [pinCell,if_neg hval,fixedScope,if_neg h,widenCell_code]
   cases e : widenedScope S.scope S.matrix i <;> rfl
theorem pinScope_code {n : ℕ} (S : Work n) (x : Fin (S.full+(collect S.matrix).length)) :
   pinScope (ofWork S) (collect S.matrix).length x.val =
     scopeCodes (fixedScope (widenedScope S.scope S.matrix) x) := by
 change (List.range (S.full+(collect S.matrix).length)).map
   (pinCell (ofWork S) (collect S.matrix).length x.val) =
     List.ofFn (fun i => (fixedScope (widenedScope S.scope S.matrix) x i).map Fin.val)
 rw [←val_finRange (S.full+(collect S.matrix).length),List.map_map,List.ofFn_eq_map]
 apply List.map_congr_left
 intro i _
 exact pinCell_code S x i
def makeNext (O : Ops) (s : Code) (D : List ℕ) (x : ℕ) : Code :=
 let m := scopeMask s.2.2.2.1
 let total := s.2.1+D.length
 let z := FlatEmit.qConj (O.maxC total x m) (O.rewriteC total x s.2.1 m s.2.2.2.2)
 (s.1+D.length+1,s.2.1+D.length,
   s.2.2.1 ++ D ++ [FlatEmit.termZero],pinScope s D.length x,FlatRead.rawProject x z)
def stepWith (O : Ops) (s : Code) : List Code :=
 let D := O.defsC s.2.2.2.1 s.2.2.2.2
 ((List.range (s.2.1+D.length)).filter (activeAt s)).map (makeNext O s D)
theorem next_code (p : ℕ) {O : Ops} (h : O.Correct p) {n : ℕ} (S : Work n)
   (x : Fin (S.full+(collect S.matrix).length)) (hx : widenedMask S.scope S.matrix x = true) :
   makeNext O (ofWork S) (O.defsC (scopeCodes S.scope) S.matrix.code) x.val =
     ofWork (S.next p x) := by
 have hd := h.defs_eq S.scope S.matrix S.qf
 have hl : ((definitions S.scope S.matrix).map lcode).length=(collect S.matrix).length := by
   simp [definitions]
 have hm := h.max_eq S.scope S.matrix x S.qf hx
 have hr := h.rewrite_eq S.scope S.matrix x S.qf hx
 have hc : FlatRead.rawProject x.val
     (FlatEmit.qConj (maximum (widenedMask S.scope S.matrix) x).code
       ((allocated S.matrix).rewrite p (widenedMask S.scope S.matrix) x).code) =
         ((allocated S.matrix).project p (widenedMask S.scope S.matrix) x).code :=
   FlatRead.rawProject_code x
     (.conj (maximum (widenedMask S.scope S.matrix) x)
       ((allocated S.matrix).rewrite p (widenedMask S.scope S.matrix) x))
 have hs := pinScope_code S x
 simp only [ofWork] at hs
 simp only [makeNext,ofWork,hd,hl,maskCodes,hm,hr,hs,hc,Work.next,chainCodes_next,Work.batchTerms]
theorem stepWith_code (p : ℕ) {O : Ops} (h : O.Correct p) {n : ℕ} (S : Work n) :
   stepWith O (ofWork S) = (S.step p).map ofWork := by
 let D := O.defsC (scopeCodes S.scope) S.matrix.code
 have hl : D.length=(collect S.matrix).length := by
   simp [D,h.defs_eq S.scope S.matrix S.qf,definitions]
 show ((List.range (S.full+D.length)).filter (activeAt (ofWork S))).map
   (makeNext O (ofWork S) D) = _
 rw [hl,←val_finRange,List.filter_map,List.map_map,Work.step,List.map_map]
 have hv : (activeAt (ofWork S) ∘ Fin.val) = widenedMask S.scope S.matrix := by
   funext i
   exact activeAt_code S i
 rw [hv]
 apply List.map_congr_left
 intro i hi
 exact next_code p h S i (List.mem_filter.mp hi).2
structure Ops.Effective (O : Ops) : Prop where
 defs_pr : Primrec₂ O.defsC
 max_pr : Primrec (fun z : ℕ × (ℕ × List Bool) => O.maxC z.1 z.2.1 z.2.2)
 rewrite_pr : Primrec (fun z : ℕ × (ℕ × (ℕ × (List Bool × ℕ))) =>
   O.rewriteC z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
private theorem out_pr : Primrec (fun S : Code => S.1) := Primrec.fst
private theorem full_pr : Primrec (fun S : Code => S.2.1) := Primrec.fst.comp Primrec.snd
private theorem chain_pr : Primrec (fun S : Code => S.2.2.1) :=
 Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
private theorem scope_pr : Primrec (fun S : Code => S.2.2.2.1) :=
 Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
private theorem matrix_pr : Primrec (fun S : Code => S.2.2.2.2) :=
 Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
private theorem activeAt_pr : Primrec₂ activeAt :=
 ((Primrec.list_getD false).comp (maskPR.comp (scope_pr.comp Primrec.fst)) Primrec.snd).to₂
private theorem widenCell_pr : Primrec₂ widenCell := by
 have hm : Primrec (fun z : Code × ℕ => z.1.2.1) := full_pr.comp Primrec.fst
 have hn : Primrec (fun z : Code × ℕ => z.1.1) := out_pr.comp Primrec.fst
 have hs : Primrec (fun z : Code × ℕ => z.1.2.2.2.1) := scope_pr.comp Primrec.fst
 exact (Primrec.ite (Primrec.nat_lt.comp Primrec.snd hm)
   ((Primrec.list_getD none).comp hs Primrec.snd)
   (Primrec.option_some.comp (Primrec.nat_add.comp hn
     (Primrec.nat_sub.comp Primrec.snd hm)))).to₂
private theorem pinCell_pr :
   Primrec (fun z : (Code × (ℕ × ℕ)) × ℕ => pinCell z.1.1 z.1.2.1 z.1.2.2 z.2) := by
 let X := (Code × (ℕ × ℕ)) × ℕ
 have hs : Primrec (fun z : X => z.1.1) := Primrec.fst.comp Primrec.fst
 have hd : Primrec (fun z : X => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have hx : Primrec (fun z : X => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
 exact Primrec.ite (Primrec.eq.comp Primrec.snd hx)
   (Primrec.option_some.comp (Primrec.nat_add.comp (out_pr.comp hs) hd))
   (widenCell_pr.comp hs Primrec.snd)
private theorem pinScope_pr :
   Primrec (fun z : Code × (ℕ × ℕ) => pinScope z.1 z.2.1 z.2.2) :=
 Primrec.list_map
   (Primrec.list_range.comp (Primrec.nat_add.comp (full_pr.comp Primrec.fst)
     (Primrec.fst.comp Primrec.snd))) pinCell_pr.to₂
private theorem rawConj_pr : Primrec₂ FlatEmit.qConj :=
 (Primrec₂.natPair.comp (Primrec.const 6) Primrec.id).comp₂ Primrec₂.natPair
set_option maxHeartbeats 1400000 in
theorem makeNext_primrec {O : Ops} (h : O.Effective) :
   Primrec (fun z : Code × (List ℕ × ℕ) => makeNext O z.1 z.2.1 z.2.2) := by
 let X := Code × (List ℕ × ℕ)
 have hD : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have hd : Primrec (fun z : X => z.2.1.length) := Primrec.list_length.comp hD
 have hx : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
 have hm : Primrec (fun z : X => z.1.2.1) := full_pr.comp Primrec.fst
 have hn : Primrec (fun z : X => z.1.1) := out_pr.comp Primrec.fst
 have hmask : Primrec (fun z : X => scopeMask z.1.2.2.2.1) :=
   maskPR.comp (scope_pr.comp Primrec.fst)
 have hmat : Primrec (fun z : X => z.1.2.2.2.2) := matrix_pr.comp Primrec.fst
 have ht := Primrec.nat_add.comp hm hd
 have hmax := h.max_pr.comp (ht.pair (hx.pair hmask))
 have hrewrite := h.rewrite_pr.comp (ht.pair (hx.pair (hm.pair (hmask.pair hmat))))
 have hscope := pinScope_pr.comp (Primrec.fst.pair (hd.pair hx))
 have hchain := Primrec.list_append.comp (Primrec.list_append.comp
   (chain_pr.comp (@Primrec.fst Code (List ℕ × ℕ) _ _)) hD)
     (Primrec.const [FlatEmit.termZero])
 have hout := Primrec.succ.comp (Primrec.nat_add.comp hn hd)
 exact hout.pair (ht.pair (hchain.pair (hscope.pair
   (FlatRead.rawProject_primrec.comp hx (rawConj_pr.comp hmax hrewrite)))))
private theorem filterMap_as_map {α β : Type} (L : List α) (g : α → Bool) (f : α → β) :
   L.filterMap (fun i => bif g i then some (f i) else none) = (L.filter g).map f := by
 induction L with
 | nil => rfl
 | cons a L ih => cases h : g a <;> simp [h,ih]
set_option maxHeartbeats 1200000 in
theorem stepWith_primrec {O : Ops} (h : O.Effective) : Primrec (stepWith O) := by
 have hD : Primrec (fun S : Code => O.defsC S.2.2.2.1 S.2.2.2.2) :=
   h.defs_pr.comp scope_pr matrix_pr
 have hR : Primrec (fun S : Code => List.range (S.2.1+(O.defsC S.2.2.2.1 S.2.2.2.2).length)) :=
   Primrec.list_range.comp (Primrec.nat_add.comp full_pr (Primrec.list_length.comp hD))
 have hN : Primrec (fun z : Code × ℕ => makeNext O z.1 (O.defsC z.1.2.2.2.1 z.1.2.2.2.2) z.2) :=
   (makeNext_primrec h).comp (Primrec.fst.pair ((hD.comp Primrec.fst).pair Primrec.snd))
 have hF : Primrec (fun z : Code × ℕ => bif activeAt z.1 z.2 then
     some (makeNext O z.1 (O.defsC z.1.2.2.2.1 z.1.2.2.2.2) z.2) else none) :=
   Primrec.cond activeAt_pr (Primrec.option_some.comp hN) (Primrec.const none)
 refine (Primrec.listFilterMap hR hF.to₂).of_eq ?_
 intro s
 rw [filterMap_as_map]
 rfl
end LTS.NatFlatAux.RawWorkCode
end
section
namespace LTS.NatFlatAux
open RadixElim.Flat RadixElim.Flat.PowerRemove
def scopeFormula {n m : ℕ} (σ : Scope n m) : Form m → Form n
 | .eq A B => .eq (scopeTerm σ A) (scopeTerm σ B)
 | .lt A B => .lt (scopeTerm σ A) (scopeTerm σ B)
 | .dvd d A => .dvd d (scopeTerm σ A)
 | .falsity => .falsity
 | .neg A => .neg (scopeFormula σ A)
 | .conj A B => .conj (scopeFormula σ A) (scopeFormula σ B)
 | .disj A B => .disj (scopeFormula σ A) (scopeFormula σ B)
 | .some _ => .falsity
theorem scopeFormula_qf {n m : ℕ} (σ : Scope n m) (F : Form m) :
   QF (scopeFormula σ F) := by
 induction F <;> simp_all [scopeFormula,QF]
theorem external_all_outer {n m : ℕ} (σ : Scope n m)
   (h : ∀ i, mask σ i = false) (A : LTerm m) :
   external (mask σ) A = A := by
 apply List.filter_eq_self.mpr
 intro a _
 cases a.2 <;> simp [isBound,h]
theorem scopeFormula_correct {n m : ℕ} (p : ℕ) (σ : Scope n m)
   (hout : ∀ i, mask σ i = false) (F : Form m) (hQ : QF F)
   (v : Fin n → ℕ) (w : Fin m → ℕ) (h : agrees σ v w) :
   (scopeFormula σ F).natRealize p v ↔ F.natRealize p w := by
 have ht : ∀ A : LTerm m, neval p v (scopeTerm σ A) = neval p w A := by
   intro A
   rw [scopeTerm_correct p σ v w h,external_all_outer σ hout]
 induction F with
 | eq A B => simp [scopeFormula,Form.natRealize,ht]
 | lt A B => simp [scopeFormula,Form.natRealize,ht]
 | dvd d A => simp [scopeFormula,Form.natRealize,ht]
 | falsity => rfl
 | neg A ih =>
   apply not_congr
   apply ih <;> assumption
 | conj A B ihA ihB =>
   have hA := hQ.1
   have hB := hQ.2
   apply and_congr
   · apply ihA <;> assumption
   · apply ihB <;> assumption
 | disj A B ihA ihB =>
   have hA := hQ.1
   have hB := hQ.2
   apply or_congr
   · apply ihA <;> assumption
   · apply ihB <;> assumption
 | some A => exact False.elim hQ
theorem scopeFormula_end {n m : ℕ} (p : ℕ) (σ : Scope n m)
   (hout : ∀ i, mask σ i = false) (F : Form m) (hQ : QF F) (v : Fin n → ℕ) :
   (scopeFormula σ F).natRealize p v ↔ ∃ w, agrees σ v w ∧ F.natRealize p w := by
 constructor
 · intro hf
   let w (i : Fin m) := (σ i).elim 0 v
   have h : agrees σ v w := by intro i j h; simp [w,h]
   exact ⟨w,h,(scopeFormula_correct p σ hout F hQ v w h).mp hf⟩
 · rintro ⟨w,h,hw⟩
   exact (scopeFormula_correct p σ hout F hQ v w h).mpr hw
end LTS.NatFlatAux
end
section
namespace LTS.NatFlatAux
open RadixElim.Flat RadixElim.Flat.PowerRemove
def Work.finish {n : ℕ} (S : Work n) : Packet n :=
 ⟨S.out,S.chain,scopeFormula S.scope S.matrix⟩
theorem Work.finish_qf {n : ℕ} (S : Work n) : QF S.finish.matrix :=
 scopeFormula_qf S.scope S.matrix
theorem Work.mask_false {n : ℕ} (S : Work n) (h : S.level = 0) :
   ∀ i, mask S.scope i = false := by
 intro i
 cases e : mask S.scope i with
 | false => rfl
 | true =>
   have hi : i ∈ active S.scope := (mem_active S.scope i).2 e
   have hp : 0 < S.level := Finset.card_pos.mpr ⟨i,hi⟩
   exact False.elim ((Nat.ne_of_gt hp) h)
theorem Work.finish_sound (p : ℕ) {n : ℕ} (S : Work n)
   (v : Fin n → ℕ) (h : S.level = 0) :
   S.finish.holds p v ↔ S.sat p v :=
 scopeFormula_end p S.scope (S.mask_false h) S.matrix S.qf (S.chain.run p v)
def concreteEngine (p : ℕ) (hp : 1 < p) (n : ℕ) : BlockEngine p n where
 State := Work n
 initial := Work.initial p
 level := Work.level
 step := Work.step p
 finish := Work.finish
 sat := Work.sat p
 decrease := Work.step_decrease p
 step_sound := Work.step_sound p hp
 start_sound := Work.start_sound p hp
 finish_sound := Work.finish_sound p
 finish_qf := fun s _ => s.finish_qf
def evalConcrete (p : ℕ) (hp : 1 < p) (F : Form 0) : Bool :=
 evalWithEngine p (concreteEngine p hp) F
theorem evalConcrete_sound (p : ℕ) (hp : 1 < p) (F : Form 0) :
   evalConcrete p hp F = true ↔ F.natRealize p Fin.elim0 :=
 evalWithEngine_sound p (concreteEngine p hp) F
end LTS.NatFlatAux
end
section
namespace LTS.NatFlatAux.RawWorkCode
open RadixElim.Flat RadixElim.Flat.PowerRemove
def startCodes (n m : ℕ) : List (Option ℕ) :=
 (List.range m).map (fun i => if i<n then some i else none)
theorem startCodes_eq (n m : ℕ) : startCodes n m = scopeCodes (startScope n m) := by
 apply List.ext_getElem
 · simp [startCodes,scopeCodes]
 · intro i h₁ h₂
   by_cases h : i<n
   · simp [startCodes,scopeCodes,startScope,h]
   · simp [startCodes,scopeCodes,startScope,h]
theorem startCodes_primrec : Primrec₂ startCodes := by
 have s : Primrec (fun z : (ℕ × ℕ) × ℕ => if z.2<z.1.1 then some z.2 else none) :=
   Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
     (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
 exact (Primrec.list_map (Primrec.list_range.comp Primrec.snd) s.to₂).to₂
def initWith (guards : ℕ → List ℕ → ℕ) (n : ℕ) (P : PacketCode) : Code :=
 (n,P.1,[],startCodes n P.1,
   FlatEmit.qConj (guards (n+1) P.2.1) P.2.2)
theorem initWith_code (p n : ℕ) (guards : ℕ → List ℕ → ℕ)
   (hg : ∀ {a b : ℕ} (D : Chain a b),
     guards a (chainCodes D) = (D.guards (@emitLog p)).code)
   (P : Packet (n+1)) (h : QF P.matrix) :
   initWith guards n (ofPacket P) = ofWork (Work.initial p P) := by
 simp [initWith,ofPacket,ofWork,Work.initial,hg,startCodes_eq,
   qfShadow_eq _ h,chainCodes,FlatEmit.qConj,Form.code]
theorem initWith_primrec {guards : ℕ → List ℕ → ℕ} (hg : Primrec₂ guards) :
   Primrec₂ (initWith guards) := by
 let X := ℕ × PacketCode
 have hₙ : Primrec (fun x : X => x.1) := Primrec.fst
 have hsz : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
 have hc : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have hm : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 have hconj : Primrec₂ FlatEmit.qConj :=
   (Primrec₂.natPair.comp (Primrec.const 6) Primrec.id).comp₂ Primrec₂.natPair
 exact (hₙ.pair (hsz.pair ((Primrec.const []).pair
   ((startCodes_primrec.comp hₙ hsz).pair
     (hconj.comp (hg.comp (Primrec.succ.comp hₙ) hc) hm))))).to₂
def finishWith (scopeForm : List (Option ℕ) → ℕ → ℕ) (s : Code) : PacketCode :=
 (s.1,s.2.2.1,scopeForm s.2.2.2.1 s.2.2.2.2)
theorem finishWith_code (scopeForm : List (Option ℕ) → ℕ → ℕ)
   (h : ∀ {a b : ℕ} (s : Scope a b) (F : Form b),
     scopeForm (scopeCodes s) F.code = (scopeFormula s F).code)
   {n : ℕ} (S : Work n) :
   finishWith scopeForm (ofWork S) = ofPacket S.finish := by
 simp [finishWith,ofWork,ofPacket,Work.finish,h]
theorem finishWith_primrec {scopeForm : List (Option ℕ) → ℕ → ℕ} (h : Primrec₂ scopeForm) :
   Primrec (finishWith scopeForm) := by
 have out : Primrec (fun s : Code => s.1) := Primrec.fst
 have chain : Primrec (fun s : Code => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have scope : Primrec (fun s : Code => s.2.2.2.1) :=
   Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have matrix : Primrec (fun s : Code => s.2.2.2.2) :=
   Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 exact out.pair (chain.pair (h.comp scope matrix))
theorem project_concrete_code (p : ℕ) (hp : 1 < p) {n : ℕ} (P : Packet (n+1))
   {init : PacketCode → Code} {step : Code → List Code} {finish : Code → PacketCode}
   {join : List PacketCode → PacketCode}
   (hi : init (ofPacket P) = ofWork (Work.initial p P))
   (hs : ∀ T : Work n, step (ofWork T) = (T.step p).map ofWork)
   (hf : ∀ T : Work n, T.level=0 → finish (ofWork T) = ofPacket T.finish)
   (hj : ∀ L : List (Packet n), (∀ A ∈ L, QF A.matrix) →
     join (L.map ofPacket) = ofPacket (Packet.join L)) :
   project init step finish join (ofPacket P) =
     ofPacket ((concreteEngine p hp n).project P) :=
 project_code p P Work.finish hi hs hf (fun S _ => S.finish_qf) hj
end LTS.NatFlatAux.RawWorkCode
end
section
namespace LTS.NatFlatAux.RawAllocate
open RadixElim.Flat RadixElim.Flat.PowerRemove Encodable RadixCodeFold
abbrev Payload := List (ℕ × ℕ)
def terms (a : ℕ) : Payload := (decode a : Option Payload).getD []
theorem terms_PR : Primrec terms :=
 (Primrec.option_getD.comp (Primrec.decode (α := Payload)) (Primrec.const []))
def negCode (a : ℕ) : ℕ := encode (-((decode a : Option ℤ).getD 0))
def diffCode (a b : ℕ) : ℕ := encode (terms a ++ (terms b).map (fun u => (negCode u.1,u.2)))
theorem diffCode_code {m : ℕ} (A B : LTerm m) :
   diffCode (lcode A) (lcode B) = lcode (diff A B) := by
 have h (a : ℤ) : negCode (encode a) = encode (-a) := by
   unfold negCode
   rw [Encodable.encodek]
   rfl
 simp [diffCode,terms,lcode,diff,mul,List.map_map,Function.comp_def,h]
theorem diffCode_primrec : Primrec₂ diffCode := by
 have hneg : Primrec negCode := Primrec.encode.comp (RadixRaw.int_neg_primrec.comp
   (Primrec.option_getD.comp (Primrec.decode (α := ℤ)) (Primrec.const 0)))
 have hm : Primrec₂ (fun (_ : ℕ × ℕ) (u : ℕ × ℕ) => (negCode u.1,u.2)) :=
   (((hneg.comp Primrec.fst).pair Primrec.snd).comp Primrec.snd).to₂
 exact (Primrec.encode.comp (Primrec.list_append.comp (terms_PR.comp Primrec.fst)
   (Primrec.list_map (terms_PR.comp Primrec.snd) hm))).to₂
def collectStep (_ : Unit) (w : ℕ × List (List ℕ)) : List ℕ :=
 let a := w.1.unpair
 let b := a.2.unpair
 if a.1=1 ∨ a.1=2 then [diffCode b.1 b.2]
 else if a.1=3 then [b.2]
 else if a.1=5 then w.2.getD a.2 []
 else if a.1=6 ∨ a.1=7 then w.2.getD b.1 [] ++ w.2.getD b.2 []
 else []
def collectCodes (c : ℕ) : List ℕ := value collectStep () c
private theorem collectStep_PR : Primrec₂ collectStep := by
 let E := Unit × (ℕ × List (List ℕ))
 have q : Primrec (fun z : E => z.2.2) := Primrec.snd.comp Primrec.snd
 have a : Primrec (fun z : E => z.2.1.unpair) :=
   Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
 have k : Primrec (fun z : E => z.2.1.unpair.1) := Primrec.fst.comp a
 have s : Primrec (fun z : E => z.2.1.unpair.2) := Primrec.snd.comp a
 have b : Primrec (fun z : E => z.2.1.unpair.2.unpair) := Primrec.unpair.comp s
 have bl : Primrec (fun z : E => z.2.1.unpair.2.unpair.1) := Primrec.fst.comp b
 have br : Primrec (fun z : E => z.2.1.unpair.2.unpair.2) := Primrec.snd.comp b
 have get (g : E → ℕ) (hg : Primrec g) :
     Primrec (fun z : E => z.2.2.getD (g z) []) := (Primrec.list_getD []).comp q hg
 have test (i : ℕ) : PrimrecPred (fun z : E => z.2.1.unpair.1 = i) :=
   Primrec.eq.comp k (Primrec.const i)
 exact (Primrec.ite ((test 1).or (test 2))
   (Primrec.list_cons.comp (diffCode_primrec.comp bl br) (Primrec.const []))
   (Primrec.ite (test 3) (Primrec.list_cons.comp br (Primrec.const []))
   (Primrec.ite (test 5) (get _ s) (Primrec.ite ((test 6).or (test 7))
     (Primrec.list_append.comp (get _ bl) (get _ br)) (Primrec.const []))))).to₂
theorem collectCodes_primrec : Primrec collectCodes :=
 (value_primrec collectStep_PR).comp (Primrec.const ()) Primrec.id
private theorem collectCodes_unary (a : ℕ) :
   collectCodes (Nat.pair 5 a) = collectCodes a := by
 have h := lookup collectStep () ([] : List ℕ) (RadixRaw.payload_lt_tag 5 a (by decide))
 simp only [RadixRaw.tag,List.getD] at h
 conv => lhs; unfold collectCodes value
 simp [collectStep,h,collectCodes]
private theorem collectCodes_binary (tag a b : ℕ) (ht : tag=6 ∨ tag=7) :
   collectCodes (Nat.pair tag (Nat.pair a b)) = collectCodes a ++ collectCodes b := by
 have hpos : 0 < tag := by rcases ht with h | h <;> omega
 have h1 := lookup collectStep () ([] : List ℕ) (RadixRaw.left_lt_bin tag a b hpos)
 have h2 := lookup collectStep () ([] : List ℕ) (RadixRaw.right_lt_bin tag a b hpos)
 simp only [RadixRaw.bin,RadixRaw.tag,List.getD] at h1 h2
 rcases ht with rfl | rfl <;>
   (conv => lhs; unfold collectCodes value) <;>
   simp [collectStep,h1,h2,collectCodes]
theorem collectCodes_code {m : ℕ} (F : Form m) :
   collectCodes F.code = (collect F).map lcode := by
 induction F with
 | eq A B => simp [collectCodes,value,collectStep,Form.code,collect,diffCode_code]
 | lt A B => simp [collectCodes,value,collectStep,Form.code,collect,diffCode_code]
 | dvd d A => simp [collectCodes,value,collectStep,Form.code,collect]
 | falsity => simp [Form.code,collectCodes,value,collectStep,collect]
 | neg F ih => simpa only [Form.code,collectCodes_unary,collect] using ih
 | conj F G ihF ihG =>
   simp only [Form.code,collectCodes_binary 6 _ _ (Or.inl rfl),collect,List.map_append,ihF,ihG]
 | disj F G ihF ihG =>
   simp only [Form.code,collectCodes_binary 7 _ _ (Or.inr rfl),collect,List.map_append,ihF,ihG]
 | some F ih => simp [collectCodes,value,collectStep,Form.code,collect]
def scopeLookup (s : List (Option ℕ)) (i : ℕ) : Option ℕ := s.getD i none
def rawScopeSym (s : List (Option ℕ)) (c : ℕ) : Option ℕ :=
 let p := c.unpair
 if p.1=3 then some c
 else (scopeLookup s p.2).map (Nat.pair p.1)
def rawScopeCell (s : List (Option ℕ)) (u : ℕ × ℕ) : Option (ℕ × ℕ) :=
 (rawScopeSym s u.2).map (fun v => (u.1,v))
def scopeLCode (s : List (Option ℕ)) (c : ℕ) : ℕ :=
 encode ((terms c).filterMap (rawScopeCell s))
def scopeCode {m n : ℕ} (σ : Scope n m) : List (Option ℕ) :=
 List.ofFn fun i => (σ i).map Fin.val
@[simp] theorem scopeLookup_scopeCode {m n : ℕ} (σ : Scope n m) (i : Fin m) :
   scopeLookup (scopeCode σ) i.val = (σ i).map Fin.val := by
 simp [scopeLookup,scopeCode,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt]
theorem rawScopeSym_code {m n : ℕ} (σ : Scope n m) (s : Symbol m) :
   rawScopeSym (scopeCode σ) s.code = (scopeSymbol σ s).map Symbol.code := by
 cases s with
 | one => simp [rawScopeSym,scopeSymbol,Symbol.code]
 | v i => cases h : σ i <;> simp [rawScopeSym,scopeSymbol,Symbol.code,h]
 | powAbs i => cases h : σ i <;> simp [rawScopeSym,scopeSymbol,Symbol.code,h]
theorem scopeLCode_code {m n : ℕ} (σ : Scope n m) (A : LTerm m) :
   scopeLCode (scopeCode σ) (lcode A) = lcode (scopeTerm σ A) := by
 unfold scopeLCode terms lcode
 simp only [Encodable.encodek,Option.getD_some]
 apply congrArg encode
 simp only [List.filterMap_map]
 induction A with
 | nil => rfl
 | cons u A ih =>
   rcases u with ⟨a,s⟩
   cases hs : scopeSymbol σ s <;>
     simp_all [List.filterMap_cons,rawScopeCell,rawScopeSym_code,scopeTerm,Function.comp_def]
theorem rawScopeSym_PR : Primrec₂ rawScopeSym := by
 let E := List (Option ℕ) × ℕ
 have c : Primrec (fun z : E => z.2) := Primrec.snd
 have k : Primrec (fun z : E => z.2.unpair.1) :=
   Primrec.fst.comp (Primrec.unpair.comp c)
 have i : Primrec (fun z : E => z.2.unpair.2) :=
   Primrec.snd.comp (Primrec.unpair.comp c)
 have vv : Primrec (fun z : E => scopeLookup z.1 z.2.unpair.2) :=
   (Primrec.list_getD none).comp Primrec.fst i
 exact (Primrec.ite (Primrec.eq.comp k (Primrec.const 3))
   (Primrec.option_some.comp c)
   (Primrec.option_map vv (Primrec₂.natPair.comp (k.comp Primrec.fst) Primrec.snd).to₂)).to₂
theorem rawScopeCell_PR : Primrec₂ rawScopeCell := by
 let E := List (Option ℕ) × (ℕ × ℕ)
 have h : Primrec (fun z : E => rawScopeSym z.1 z.2.2) :=
   rawScopeSym_PR.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
 exact (Primrec.option_map h
   (((Primrec.fst.comp Primrec.snd).comp (@Primrec.fst E ℕ _ _)).pair Primrec.snd).to₂).to₂
theorem scopeLCode_primrec : Primrec₂ scopeLCode := by
 have h : Primrec₂ (fun (z : List (Option ℕ) × ℕ) (u : ℕ × ℕ) =>
     (rawScopeCell z.1 u).toList) :=
   (Primrec.optionToList.comp (rawScopeCell_PR.comp
     (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
 refine (Primrec.encode.comp (Primrec.list_flatMap
   (terms_PR.comp Primrec.snd) h)).to₂.of_eq ?_
 intro s c
 simp [scopeLCode,List.filterMap_eq_flatMap_toList]
def definitionCodes (s : List (Option ℕ)) (c : ℕ) : List ℕ :=
 (collectCodes c).map (scopeLCode s)
theorem definitionCodes_primrec : Primrec₂ definitionCodes := by
 exact (Primrec.list_map (collectCodes_primrec.comp Primrec.snd)
   (scopeLCode_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
theorem definitionCodes_code {m n : ℕ} (σ : Scope n m) (F : Form m) :
   definitionCodes (scopeCode σ) F.code = (definitions σ F).map lcode := by
 simp only [definitionCodes,collectCodes_code,definitions,List.map_map,Function.comp_def,
   scopeLCode_code]
def scopeFormStep (s : List (Option ℕ)) (w : ℕ × List ℕ) : ℕ :=
 let a := w.1.unpair
 let b := a.2.unpair
 let get (i : ℕ) := w.2.getD i (Nat.pair 4 0)
 if a.1=1 ∨ a.1=2 then Nat.pair a.1 (Nat.pair (scopeLCode s b.1) (scopeLCode s b.2))
 else if a.1=3 then Nat.pair 3 (Nat.pair b.1 (scopeLCode s b.2))
 else if a.1=5 then Nat.pair 5 (get a.2)
 else if a.1=6 ∨ a.1=7 then Nat.pair a.1 (Nat.pair (get b.1) (get b.2))
 else Nat.pair 4 0
def scopeFormCode : List (Option ℕ) → ℕ → ℕ := value scopeFormStep
set_option maxHeartbeats 1000000 in
private theorem scopeFormStep_PR : Primrec₂ scopeFormStep := by
 let E := List (Option ℕ) × (ℕ × List ℕ)
 have q : Primrec (fun z : E => z.2.2) := Primrec.snd.comp Primrec.snd
 have a : Primrec (fun z : E => z.2.1.unpair) :=
   Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
 have k : Primrec (fun z : E => z.2.1.unpair.1) := Primrec.fst.comp a
 have s : Primrec (fun z : E => z.2.1.unpair.2) := Primrec.snd.comp a
 have b : Primrec (fun z : E => z.2.1.unpair.2.unpair) := Primrec.unpair.comp s
 have bl : Primrec (fun z : E => z.2.1.unpair.2.unpair.1) := Primrec.fst.comp b
 have br : Primrec (fun z : E => z.2.1.unpair.2.unpair.2) := Primrec.snd.comp b
 have get (g : E → ℕ) (hg : Primrec g) :
     Primrec (fun z : E => z.2.2.getD (g z) (Nat.pair 4 0)) :=
   (Primrec.list_getD _).comp q hg
 have test (i : ℕ) : PrimrecPred (fun z : E => z.2.1.unpair.1 = i) :=
   Primrec.eq.comp k (Primrec.const i)
 have l := scopeLCode_primrec.comp (@Primrec.fst (List (Option ℕ)) (ℕ × List ℕ) _ _) bl
 have r := scopeLCode_primrec.comp (@Primrec.fst (List (Option ℕ)) (ℕ × List ℕ) _ _) br
 exact (Primrec.ite ((test 1).or (test 2))
   (Primrec₂.natPair.comp k (Primrec₂.natPair.comp l r))
   (Primrec.ite (test 3) (Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp bl r))
   (Primrec.ite (test 5) (Primrec₂.natPair.comp (Primrec.const 5) (get _ s))
   (Primrec.ite ((test 6).or (test 7))
     (Primrec₂.natPair.comp k (Primrec₂.natPair.comp (get _ bl) (get _ br)))
     (Primrec.const _))))).to₂
theorem scopeFormCode_primrec : Primrec₂ scopeFormCode :=
 value_primrec scopeFormStep_PR
private theorem scopeFormCode_unary (s : List (Option ℕ)) (a : ℕ) :
   scopeFormCode s (Nat.pair 5 a) = Nat.pair 5 (scopeFormCode s a) := by
 have h := lookup scopeFormStep s (Nat.pair 4 0) (RadixRaw.payload_lt_tag 5 a (by decide))
 simp only [RadixRaw.tag,List.getD] at h
 conv => lhs; unfold scopeFormCode value
 simp [scopeFormStep,h,scopeFormCode]
private theorem scopeFormCode_binary (s : List (Option ℕ)) (tag a b : ℕ)
   (ht : tag=6 ∨ tag=7) :
   scopeFormCode s (Nat.pair tag (Nat.pair a b)) =
     Nat.pair tag (Nat.pair (scopeFormCode s a) (scopeFormCode s b)) := by
 have hpos : 0 < tag := by rcases ht with h | h <;> omega
 have h1 := lookup scopeFormStep s (Nat.pair 4 0) (RadixRaw.left_lt_bin tag a b hpos)
 have h2 := lookup scopeFormStep s (Nat.pair 4 0) (RadixRaw.right_lt_bin tag a b hpos)
 simp only [RadixRaw.bin,RadixRaw.tag,List.getD] at h1 h2
 rcases ht with rfl | rfl <;>
   (conv => lhs; unfold scopeFormCode value) <;>
   simp [scopeFormStep,h1,h2,scopeFormCode]
theorem scopeFormCode_code {m n : ℕ} (σ : Scope n m) (F : Form m) :
   scopeFormCode (scopeCode σ) F.code = (scopeFormula σ F).code := by
 induction F with
 | eq A B => simp [scopeFormCode,value,scopeFormStep,Form.code,scopeFormula,scopeLCode_code]
 | lt A B => simp [scopeFormCode,value,scopeFormStep,Form.code,scopeFormula,scopeLCode_code]
 | dvd d A => simp [scopeFormCode,value,scopeFormStep,Form.code,scopeFormula,scopeLCode_code]
 | falsity => simp [Form.code,scopeFormCode,value,scopeFormStep,scopeFormula]
 | neg F ih => simp only [Form.code, scopeFormCode_unary,scopeFormula,ih]
 | conj F G ihF ihG =>
   simp only [Form.code,scopeFormCode_binary _ 6 _ _ (Or.inl rfl),scopeFormula,ihF,ihG]
 | disj F G ihF ihG =>
   simp only [Form.code,scopeFormCode_binary _ 7 _ _ (Or.inr rfl),scopeFormula,ihF,ihG]
 | some F ih => simp [scopeFormCode,value,scopeFormStep,Form.code,scopeFormula]
end LTS.NatFlatAux.RawAllocate
end
section
namespace RadixElim.Flat.PowerRemove.RawPower
open PresQE FlatEmit FlatRead
abbrev RT := Linear ℕ
def eqCode (a b : ℕ) : ℕ := Nat.pair 1 (Nat.pair a b)
def vterm (i : ℕ) : RT := [(1,some (Nat.pair 1 i))]
def pterm (c : ℤ) (i : ℕ) : RT := [(c,some (Nat.pair 2 i))]
def cterm (c : ℤ) : RT := [(c,some atomOne)]
def pselected (x : ℕ) (u : Option ℕ) : Bool := decide (u=some (Nat.pair 2 x))
def getMask (b : List Bool) (i : ℕ) : Bool := b.getD i false
def boundLabel (b : List Bool) (u : Option ℕ) : Bool :=
 let c := (u.getD atomOne).unpair
 if c.1=1 ∨ c.1=2 then getMask b c.2 else false
def rstrip (x : ℕ) (A : RT) : RT := A.filter fun s => !pselected x s.2
def rcoeff (x : ℕ) (A : RT) : ℤ := (A.map fun s => if pselected x s.2 then s.1 else 0).sum
def rexternal (b : List Bool) (A : RT) : RT := A.filter fun s => !boundLabel b s.2
def rweight (A : RT) : ℕ := (A.map fun s => s.1.natAbs).sum
def rdiff (A B : RT) : RT := A ++ B.scale (-1)
def rreplace (x : ℕ) (A T : RT) : RT := T.scale (rcoeff x A) ++ rstrip x A
def rreplaceScaled (c : ℤ) (x : ℕ) (A T : RT) : RT := T.scale (rcoeff x A) ++ (rstrip x A).scale c
def rcompare (q : Bool) (A : RT) : ℕ := if q then atomLt (affineCode A) termZero else eqCode (affineCode A) termZero
def rnonstrict (A B : RT) : ℕ := qNeg (atomLt (affineCode B) (affineCode A))
def rany (A : List ℕ) : ℕ := A.foldr qDisj atomFalse
def rall (A : List ℕ) : ℕ := A.foldr qConj (qNeg atomFalse)
def rothers (m x : ℕ) (b : List Bool) : List ℕ :=
 (List.range m).filter fun j => getMask b j && decide (j≠x)
def rmodSmall (p x d k : ℕ) (A : RT) : ℕ :=
 qConj (eqCode (affineCode (vterm x)) (affineCode (cterm k)))
   (atomDvd d (affineCode (rreplace x A (cterm ((p:ℤ)^k)))))
def rmodTail (p x d r : ℕ) (A : RT) : ℕ :=
 qConj (rnonstrict (cterm d) (vterm x))
   (qConj (atomDvd d.factorial (affineCode (rdiff (vterm x) (cterm (d+r:ℕ)))))
     (atomDvd d (affineCode (rreplace x A (cterm ((p:ℤ)^(d+r)))))))
def rmod (p x d : ℕ) (A : RT) : ℕ :=
 rany (((List.range d).map fun j => rmodSmall p x d j A) ++
   ((List.range d.factorial).map fun j => rmodTail p x d j A))
def rfixed (p x k : ℕ) (q : Bool) (A : RT) : ℕ :=
 qConj (eqCode (affineCode (vterm x)) (affineCode (cterm k)))
   (rcompare q (rreplace x A (cterm ((p:ℤ)^k))))
def rplus (p x y k : ℕ) (q : Bool) (A : RT) : ℕ :=
 qConj (eqCode (affineCode (vterm x)) (affineCode (vterm y ++ cterm k)))
   (rcompare q (rreplace x A (pterm ((p:ℤ)^k) y)))
def rminus (p x y k : ℕ) (q : Bool) (A : RT) : ℕ :=
 qConj (eqCode (affineCode (vterm y)) (affineCode (vterm x ++ cterm k)))
   (rcompare q (rreplaceScaled ((p:ℤ)^k) x A (pterm 1 y)))
def rsign (q : Bool) (S : RT) : ℕ := if q then rcompare true S else atomFalse
def rremoteSmall (q : Bool) (x l : ℕ) (a : ℤ) : ℕ :=
 qConj (rnonstrict (vterm l ++ cterm 2) (vterm x)) (rsign q (cterm a))
def rremoteLarge (q : Bool) (x l : ℕ) (S : RT) (C : ℕ) : ℕ :=
 qConj (rnonstrict (vterm x ++ cterm C) (vterm l)) (rsign q S)
def rremote (p : ℕ) (q : Bool) (x l : ℕ) (A S : RT) (C : ℕ) : ℕ :=
 qDisj (rremoteSmall q x l (rcoeff x A))
   (qDisj (rremoteLarge q x l S C)
     (qDisj (rany ((List.range 2).map fun j => rplus p x l j q A))
       (rany ((List.range C).map fun j => rminus p x l j q A))))
def rseparated (x : ℕ) (ys : List ℕ) (K : ℕ) : ℕ :=
 qConj (rnonstrict (cterm K) (vterm x))
   (rall (ys.map fun y => rnonstrict (vterm y ++ cterm K) (vterm x)))
abbrev RContext := List Bool × (ℕ × (ℕ × ℕ))
def rcompareElim (p : ℕ) (q : Bool) (D : RContext) (A : RT) : ℕ :=
 let (b,m,x,l) := D
 if rcoeff x A=0 then rcompare q (rstrip x A) else
   let K := R11LogicComb.gap (rweight (rstrip x A))
   let ys := rothers m x b
   qDisj (rany ((List.range K).map fun k => rfixed p x k q A))
     (qDisj (rany (ys.flatMap fun y => (List.range K).map fun k => rplus p x y k q A))
       (qConj (rseparated x ys K)
         (rremote p q x l A (rexternal b (rstrip x A)) ((rcoeff x A).natAbs+1))))
def rawMaximum (m x : ℕ) (b : List Bool) : ℕ :=
 rall ((rothers m x b).map fun y => rnonstrict (vterm y) (vterm x))
section Exact
variable {m : ℕ}
@[simp] theorem affineCode_codeLin (A : LTerm m) : affineCode (codeLin A) = lcode A := by
 simp [affineCode,codeLin,lcode,List.map_map,Function.comp_def]
@[simp] theorem vterm_code (x : Fin m) : vterm x.val = codeLin (var x) := rfl
theorem cterm_code (a : ℤ) : cterm a = codeLin (cnst (m:=m) a) := rfl
@[simp] theorem pterm_code (a : ℤ) (x : Fin m) : pterm a x.val = codeLin (powTerm a x) := rfl
@[simp] theorem pselected_code (x : Fin m) (s : Symbol m) :
   pselected x.val (some s.code) = isPow x s := by
 cases s <;> simp [pselected,Symbol.code,Nat.pair_eq_pair,isPow,Fin.ext_iff]
theorem boundLabel_code (bv : List Bool) (b : Fin m → Bool)
   (h : ∀ i, getMask bv i.val=b i) (s : Symbol m) :
   boundLabel bv (some s.code) = isBound b s := by
 cases s <;> simp [boundLabel,Symbol.code,isBound,h]
@[simp] theorem rstrip_code (x : Fin m) (A : LTerm m) :
   rstrip x.val (codeLin A) = codeLin (strip x A) := by
 unfold rstrip codeLin strip
 rw [List.filter_map]
 congr 1
 apply List.filter_congr
 rintro ⟨c,s⟩ _
 simp [Function.comp_def]
@[simp] theorem rcoeff_code (x : Fin m) (A : LTerm m) :
   rcoeff x.val (codeLin A) = coeff x A := by
 simp [rcoeff,codeLin,coeff,List.map_map,Function.comp_def]
theorem rexternal_code (bv : List Bool) (b : Fin m → Bool)
   (h : ∀ i, getMask bv i.val=b i) (A : LTerm m) :
   rexternal bv (codeLin A) = codeLin (external b A) := by
 unfold rexternal codeLin external
 rw [List.filter_map]
 congr 1
 apply List.filter_congr
 rintro ⟨c,s⟩ _
 simp [Function.comp_def,boundLabel_code _ _ h]
@[simp] theorem rweight_code (A : LTerm m) : rweight (codeLin A) = weight A := by
 simp [rweight,codeLin,weight,List.map_map,Function.comp_def]
@[simp] theorem rdiff_code (A B : LTerm m) : rdiff (codeLin A) (codeLin B)=codeLin (diff A B) := by
 simp [rdiff,diff]
@[simp] theorem rreplace_code (x : Fin m) (A T : LTerm m) :
   rreplace x.val (codeLin A) (codeLin T)=codeLin (replace x A T) := by simp [rreplace,replace]
@[simp] theorem rreplaceScaled_code (c : ℤ) (x : Fin m) (A T : LTerm m) :
   rreplaceScaled c x.val (codeLin A) (codeLin T)=codeLin (replaceScaled c x A T) := by simp [rreplaceScaled,replaceScaled]
@[simp] theorem rcompare_code (q : Bool) (A : LTerm m) :
   rcompare q (codeLin A)=(compareZero q A).code := by
 cases q <;> simp [rcompare,compareZero,Form.code,atomLt,eqCode,termZero,lcode]
@[simp] theorem rnonstrict_code (A B : LTerm m) :
   rnonstrict (codeLin A) (codeLin B)=(nonstrict A B).code := by
 simp [rnonstrict,nonstrict,Form.code,qNeg,atomLt]
@[simp] theorem affineCode_codeLin_append (A B : LTerm m) :
   affineCode (codeLin A ++ codeLin B)=lcode (A++B) := by
 rw [←codeLin_append,affineCode_codeLin]
@[simp] theorem rnonstrict_code_append (A B C : LTerm m) :
   rnonstrict (codeLin A ++ codeLin B) (codeLin C)=(nonstrict (A++B) C).code := by
 rw [←codeLin_append,rnonstrict_code]
@[simp] theorem rany_code (A : List (Form m)) : rany (A.map Form.code)=(any A).code := by
 induction A with
 | nil => rfl
 | cons f fs ih =>
   change qDisj f.code (rany (fs.map Form.code))=qDisj f.code (any fs).code
   rw [ih]
@[simp] theorem rall_code (A : List (Form m)) : rall (A.map Form.code)=(all A).code := by
 induction A with
 | nil => rfl
 | cons f fs ih =>
   change qConj f.code (rall (fs.map Form.code))=qConj f.code (all fs).code
   rw [ih]
@[simp] theorem ranyMap_code {α : Type} (L : List α) (F : α → Form m) :
   rany (L.map fun j => (F j).code) = (any (L.map F)).code := by
 rw [←rany_code]
 simp [List.map_map,Function.comp_def]
@[simp] theorem rallMap_code {α : Type} (L : List α) (F : α → Form m) :
   rall (L.map fun j => (F j).code) = (all (L.map F)).code := by
 rw [←rall_code]
 simp [List.map_map,Function.comp_def]
@[simp] theorem ranyFlat_code {α β : Type} (L : List α) (K : List β) (F : α → β → Form m) :
   rany (L.flatMap fun j => K.map fun k => (F j k).code) =
     (any (L.flatMap fun j => K.map (F j))).code := by
 rw [←rany_code,List.map_flatMap]
 simp [List.map_map,Function.comp_def]
private theorem map_finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
 apply List.ext_getElem <;> simp
theorem rothers_code (bv : List Bool) (b : Fin m → Bool)
   (h : ∀ i, getMask bv i.val=b i) (x : Fin m) :
   rothers m x.val bv = (others b x).map Fin.val := by
 unfold rothers others
 rw [←map_finRange_val,List.filter_map]
 apply congrArg (fun as : List (Fin m) => as.map Fin.val)
 congr 1
 funext i
 simp [h,Fin.ext_iff]
@[simp] theorem rmodSmall_code (p : ℕ) (x : Fin m) (d k : ℕ) (A : LTerm m) :
   rmodSmall p x.val d k (codeLin A)=(modSmall p x d k A).code := by
 simp [rmodSmall,modSmall,Form.code,eqCode,qConj,atomDvd,cterm_code (m:=m)]
@[simp] theorem rmodTail_code (p : ℕ) (x : Fin m) (d r : ℕ) (A : LTerm m) :
   rmodTail p x.val d r (codeLin A)=(modTail p x d r A).code := by
 simp [rmodTail,modTail,Form.code,atomLt,qConj,qNeg,atomDvd,rnonstrict,nonstrict,cterm_code (m:=m)]
theorem rmod_code (p : ℕ) (x : Fin m) (d : ℕ) (A : LTerm m) :
   rmod p x.val d (codeLin A)=(modElim p x d A).code := by
 unfold rmod modElim
 rw [←rany_code]
 simp [List.map_append,List.map_map,Function.comp_def]
@[simp] theorem rfixed_code (p : ℕ) (x : Fin m) (k : ℕ) (q : Bool) (A : LTerm m) :
   rfixed p x.val k q (codeLin A)=(fixedCompare p x k q A).code := by
 simp [rfixed,fixedCompare,Form.code,eqCode,qConj,cterm_code (m:=m)]
@[simp] theorem rplus_code (p : ℕ) (x y : Fin m) (k : ℕ) (q : Bool) (A : LTerm m) :
   rplus p x.val y.val k q (codeLin A)=(plusCompare p x y k q A).code := by
 simp [rplus,plusCompare,Form.code,eqCode,qConj,cterm_code (m:=m)]
@[simp] theorem rminus_code (p : ℕ) (x y : Fin m) (k : ℕ) (q : Bool) (A : LTerm m) :
   rminus p x.val y.val k q (codeLin A)=(minusCompare p x y k q A).code := by
 simp [rminus,minusCompare,Form.code,eqCode,qConj,cterm_code (m:=m)]
@[simp] theorem rsign_code (q : Bool) (S : LTerm m) :
   rsign q (codeLin S)=(signOnly q S).code := by cases q <;> simp [rsign,signOnly,Form.code,atomFalse]
@[simp] theorem rremoteSmall_code (q : Bool) (x l : Fin m) (a : ℤ) :
   rremoteSmall q x.val l.val a=(remoteSmall q x l a).code := by
 simp [rremoteSmall,remoteSmall,Form.code,qConj,cterm_code (m:=m)]
@[simp] theorem rremoteLarge_code (q : Bool) (x l : Fin m) (S : LTerm m) (C : ℕ) :
   rremoteLarge q x.val l.val (codeLin S) C=(remoteLarge q x l S C).code := by
 simp [rremoteLarge,remoteLarge,Form.code,qConj,cterm_code (m:=m)]
theorem rremote_code (p : ℕ) (q : Bool) (x l : Fin m) (A S : LTerm m) (C : ℕ) :
   rremote p q x.val l.val (codeLin A) (codeLin S) C=(remote p q x l A S C).code := by
 simp only [rremote,rcoeff_code,rremoteSmall_code,rremoteLarge_code,rplus_code,rminus_code,remote,Form.code,qDisj]
 simp
theorem rseparated_code (x : Fin m) (ys : List (Fin m)) (K : ℕ) :
   rseparated x.val (ys.map Fin.val) K=(separated x ys K).code := by
 simp [rseparated,separated,Form.code,qConj,List.map_map,Function.comp_def,cterm_code (m:=m)]
theorem rcompareElim_code (p : ℕ) (q : Bool) (bv : List Bool) (b : Fin m → Bool)
   (h : ∀ i,getMask bv i.val=b i) (x l : Fin m) (A : LTerm m) :
   rcompareElim p q (bv,m,x.val,l.val) (codeLin A)=(compareElim p q b x l A).code := by
 unfold rcompareElim compareElim
 simp only [rcoeff_code]
 split <;> rename_i hA
 · simp
 · simp only [hA,if_false,rstrip_code,rweight_code,rothers_code bv b h,
     rexternal_code bv b h,rremote_code,rseparated_code,chosenGap,shellHeight,Form.code,qDisj,qConj]
   simp [List.flatMap_map,Function.comp_def]
theorem rawMaximum_code (bv : List Bool) (b : Fin m → Bool)
   (h : ∀ i, getMask bv i.val=b i) (x : Fin m) :
   rawMaximum m x.val bv=(maximum b x).code := by
 simp [rawMaximum,maximum,rothers_code bv b h,List.map_map,Function.comp_def]
end Exact
end RadixElim.Flat.PowerRemove.RawPower
namespace RadixElim.Flat.PowerRemove.RawPower
open PresQE FlatEmit FlatRead RadixRaw
private theorem tagPR (t : ℕ) : Primrec (Nat.pair t) :=
 Primrec₂.natPair.comp (Primrec.const t) Primrec.id
private theorem binPR (t : ℕ) : Primrec₂ (fun x y => Nat.pair t (Nat.pair x y)) :=
 (tagPR t).comp₂ Primrec₂.natPair
private theorem codeEqPR : Primrec₂ eqCode := binPR _
private theorem codeLtPR : Primrec₂ atomLt := binPR _
private theorem codeDvdPR : Primrec₂ atomDvd := binPR _
theorem andPR : Primrec₂ qConj := binPR _
theorem orPR : Primrec₂ qDisj := binPR _
theorem notPR : Primrec qNeg := tagPR _
private theorem singleton_pr {α β : Type} [Primcodable α] [Primcodable β]
   {f : α → β} (h : Primrec f) : Primrec (fun a => [f a]) :=
 Primrec.list_cons.comp h (Primrec.const [])
theorem affinePR : Primrec affineCode := by
 have h : Primrec (fun t : ℤ × Option ℕ => (Encodable.encode t.1,t.2.getD atomOne)) :=
   (Primrec.encode.comp Primrec.fst).pair (Primrec.option_getD.comp Primrec.snd (Primrec.const atomOne))
 exact Primrec.encode.comp (Primrec.list_map Primrec.id (h.comp Primrec.snd).to₂)
theorem readLinPR : Primrec readLin := by
 have h : Primrec (fun t : ℕ×ℕ => ((Encodable.decode t.1 : Option ℤ).getD 0,some t.2)) :=
   (Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst) (Primrec.const 0)).pair
     (Primrec.option_some.comp Primrec.snd)
 exact Primrec.list_map (Primrec.option_getD.comp Primrec.decode (Primrec.const [])) (h.comp Primrec.snd).to₂
private theorem vPR : Primrec vterm :=
 singleton_pr ((Primrec.const (1:ℤ)).pair (Primrec.option_some.comp (tagPR 1)))
private theorem cPR : Primrec cterm := singleton_pr (Primrec.id.pair (Primrec.const (some atomOne)))
private theorem pPR : Primrec₂ pterm :=
 (singleton_pr (Primrec.fst.pair (Primrec.option_some.comp ((tagPR 2).comp Primrec.snd)))).to₂
private theorem ipowPR (p : ℕ) : Primrec (fun k : ℕ => (p:ℤ)^k) := by
 have hp : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
 exact (int_ofNat_primrec.comp (hp.comp (Primrec.const p) Primrec.id)).of_eq (by intro k; simp)
private theorem factPR : Primrec Nat.factorial :=
 (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq (by
   intro n
   induction n <;> simp [Nat.factorial_succ, *])
private theorem selectPR : Primrec₂ pselected :=
 (Primrec.eq.comp Primrec.snd (Primrec.option_some.comp ((tagPR 2).comp Primrec.fst))).decide.to₂
private theorem getMaskPR : Primrec₂ getMask := Primrec.list_getD false
private theorem boundLabelPR : Primrec₂ boundLabel := by
 let T := List Bool × Option ℕ
 have h : Primrec (fun q : T => (q.2.getD atomOne).unpair) :=
   Primrec.unpair.comp (Primrec.option_getD.comp Primrec.snd (Primrec.const atomOne))
 have htag : Primrec (fun q : T => (q.2.getD atomOne).unpair.1) := Primrec.fst.comp h
 have hi : Primrec (fun q : T => (q.2.getD atomOne).unpair.2) := Primrec.snd.comp h
 exact (Primrec.ite ((Primrec.eq.comp htag (Primrec.const 1)).or (Primrec.eq.comp htag (Primrec.const 2)))
   (getMaskPR.comp Primrec.fst hi) (Primrec.const false)).to₂
private theorem filterPR {α β : Type} [Primcodable α] [Primcodable β]
   {A : α → List β} {f : α → β → Bool} (hA : Primrec A) (hf : Primrec₂ f) :
   Primrec (fun a => (A a).filter (f a)) := by
 rw [← show (fun a => (A a).filterMap (fun b => if f a b then some b else none)) =
     (fun a => (A a).filter (f a)) from by funext a; rw [←List.filterMap_eq_filter] <;> rfl]
 exact Primrec.listFilterMap hA ((Primrec.ite (Primrec.eq.comp hf (Primrec.const true)) (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂)
private theorem sumI : Primrec (List.sum : List ℤ → ℤ) :=
 Primrec.list_foldr Primrec.id (Primrec.const 0)
   (int_add_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
private theorem sumN : Primrec (List.sum : List ℕ → ℕ) :=
 Primrec.list_foldr Primrec.id (Primrec.const 0)
   (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
private theorem stripPR : Primrec₂ rstrip :=
 (filterPR Primrec.snd (Primrec.not.comp
   (selectPR.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂).to₂
private theorem coeffPR : Primrec₂ rcoeff :=
 (sumI.comp (Primrec.list_map Primrec.snd (Primrec.ite
   (Primrec.eq.comp (selectPR.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
   (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).to₂)).to₂
private theorem extPR : Primrec₂ rexternal :=
 (filterPR Primrec.snd (Primrec.not.comp
   (boundLabelPR.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂).to₂
private theorem weightPR : Primrec rweight :=
 sumN.comp (Primrec.list_map Primrec.id (int_natAbs_primrec.comp (Primrec.fst.comp Primrec.snd)).to₂)
private theorem scalePR : Primrec₂ (fun c (A : RT) => A.scale c) :=
 (Primrec.list_map Primrec.snd ((int_mul_primrec.comp (Primrec.fst.comp Primrec.fst)
   (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂).to₂
theorem diffPR : Primrec₂ rdiff :=
 (Primrec.list_append.comp Primrec.fst (scalePR.comp (Primrec.const (-1)) Primrec.snd)).to₂
private theorem anyPR : Primrec rany :=
 Primrec.list_foldr Primrec.id (Primrec.const atomFalse)
   (orPR.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
private theorem allPR : Primrec rall :=
 Primrec.list_foldr Primrec.id (Primrec.const (qNeg atomFalse))
   (andPR.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
private theorem comparePR : Primrec₂ rcompare :=
 (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
   (codeLtPR.comp (affinePR.comp Primrec.snd) (Primrec.const termZero))
   (codeEqPR.comp (affinePR.comp Primrec.snd) (Primrec.const termZero))).to₂
private theorem lePR : Primrec₂ rnonstrict :=
 (notPR.comp (codeLtPR.comp (affinePR.comp Primrec.snd) (affinePR.comp Primrec.fst))).to₂
private theorem signPR : Primrec₂ rsign :=
 (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (comparePR.comp (Primrec.const true) Primrec.snd) (Primrec.const atomFalse)).to₂
section Lift
variable {α : Type} [Primcodable α]
variable {m x y l k C d : α → ℕ} {q : α → Bool} {A T S : α → RT} {c : α → ℤ}
variable {b : α → List Bool} {ys : α → List ℕ}
private theorem eqVarPR (hx : Primrec x) (hT : Primrec T) :
   Primrec (fun a => eqCode (affineCode (vterm (x a))) (affineCode (T a))) :=
 codeEqPR.comp (affinePR.comp (vPR.comp hx)) (affinePR.comp hT)
private theorem replacePR (hx : Primrec x) (hA : Primrec A) (hT : Primrec T) :
   Primrec (fun a => rreplace (x a) (A a) (T a)) :=
 Primrec.list_append.comp (scalePR.comp (coeffPR.comp hx hA) hT) (stripPR.comp hx hA)
private theorem scaledPR (hc : Primrec c) (hx : Primrec x) (hA : Primrec A) (hT : Primrec T) :
   Primrec (fun a => rreplaceScaled (c a) (x a) (A a) (T a)) :=
 Primrec.list_append.comp (scalePR.comp (coeffPR.comp hx hA) hT) (scalePR.comp hc (stripPR.comp hx hA))
private theorem othersPR (hm : Primrec m) (hx : Primrec x) (hb : Primrec b) :
   Primrec (fun a => rothers (m a) (x a) (b a)) :=
 filterPR (Primrec.list_range.comp hm) ((Primrec.and.comp
   (getMaskPR.comp (hb.comp Primrec.fst) Primrec.snd)
   ((Primrec.eq.comp Primrec.snd (hx.comp Primrec.fst)).not).decide).to₂)
private theorem fixedPR (p : ℕ) (hx : Primrec x) (hk : Primrec k) (hq : Primrec q) (hA : Primrec A) :
   Primrec (fun a => rfixed p (x a) (k a) (q a) (A a)) :=
 andPR.comp (eqVarPR hx (cPR.comp (int_ofNat_primrec.comp hk)))
   (comparePR.comp hq (replacePR hx hA (cPR.comp ((ipowPR p).comp hk))))
private theorem plusPR (p : ℕ) (hx : Primrec x) (hy : Primrec y) (hk : Primrec k)
   (hq : Primrec q) (hA : Primrec A) : Primrec (fun a => rplus p (x a) (y a) (k a) (q a) (A a)) :=
 andPR.comp (eqVarPR hx (Primrec.list_append.comp (vPR.comp hy) (cPR.comp (int_ofNat_primrec.comp hk))))
   (comparePR.comp hq (replacePR hx hA (pPR.comp ((ipowPR p).comp hk) hy)))
private theorem minusPR (p : ℕ) (hx : Primrec x) (hy : Primrec y) (hk : Primrec k)
   (hq : Primrec q) (hA : Primrec A) : Primrec (fun a => rminus p (x a) (y a) (k a) (q a) (A a)) :=
 andPR.comp (eqVarPR hy (Primrec.list_append.comp (vPR.comp hx) (cPR.comp (int_ofNat_primrec.comp hk))))
   (comparePR.comp hq (scaledPR ((ipowPR p).comp hk) hx hA (pPR.comp (Primrec.const 1) hy)))
theorem rmodPR (p : ℕ) (hx : Primrec x) (hd : Primrec d) (hA : Primrec A) :
   Primrec (fun a => rmod p (x a) (d a) (A a)) := by
 have hs : Primrec₂ (fun a k => rmodSmall p (x a) (d a) k (A a)) := by
   have he := hx.comp (Primrec.fst : Primrec (Prod.fst : α×ℕ → α))
   exact (andPR.comp (eqVarPR he (cPR.comp (int_ofNat_primrec.comp Primrec.snd)))
     (codeDvdPR.comp (hd.comp Primrec.fst) (affinePR.comp (replacePR he (hA.comp Primrec.fst)
       (cPR.comp ((ipowPR p).comp Primrec.snd)))))).to₂
 have ht : Primrec₂ (fun a k => rmodTail p (x a) (d a) k (A a)) := by
   have he := hx.comp (Primrec.fst : Primrec (Prod.fst : α×ℕ → α))
   have hdd := hd.comp (Primrec.fst : Primrec (Prod.fst : α×ℕ → α))
   have hsum := Primrec.nat_add.comp hdd (Primrec.snd : Primrec (Prod.snd : α×ℕ → ℕ))
   exact (andPR.comp (lePR.comp (cPR.comp (int_ofNat_primrec.comp hdd)) (vPR.comp he))
     (andPR.comp (codeDvdPR.comp (factPR.comp hdd)
       (affinePR.comp (diffPR.comp (vPR.comp he) (cPR.comp (int_ofNat_primrec.comp hsum)))))
       (codeDvdPR.comp hdd (affinePR.comp (replacePR he (hA.comp Primrec.fst)
         (cPR.comp ((ipowPR p).comp hsum))))))).to₂
 exact anyPR.comp (Primrec.list_append.comp
   (Primrec.list_map (Primrec.list_range.comp hd) hs)
   (Primrec.list_map (Primrec.list_range.comp (factPR.comp hd)) ht))
private theorem remotePR (p : ℕ) (hq : Primrec q) (hx : Primrec x) (hl : Primrec l)
   (hA : Primrec A) (hS : Primrec S) (hC : Primrec C) :
   Primrec (fun a => rremote p (q a) (x a) (l a) (A a) (S a) (C a)) := by
 have hs : Primrec (fun a => rremoteSmall (q a) (x a) (l a) (rcoeff (x a) (A a))) :=
   andPR.comp (lePR.comp (Primrec.list_append.comp (vPR.comp hl) (Primrec.const (cterm 2))) (vPR.comp hx))
     (signPR.comp hq (cPR.comp (coeffPR.comp hx hA)))
 have ht : Primrec (fun a => rremoteLarge (q a) (x a) (l a) (S a) (C a)) :=
   andPR.comp (lePR.comp (Primrec.list_append.comp (vPR.comp hx)
     (cPR.comp (int_ofNat_primrec.comp hC))) (vPR.comp hl)) (signPR.comp hq hS)
 exact orPR.comp hs (orPR.comp ht (orPR.comp
   (anyPR.comp (Primrec.list_map (Primrec.const (List.range 2))
     (plusPR p (hx.comp Primrec.fst) (hl.comp Primrec.fst) Primrec.snd
       (hq.comp Primrec.fst) (hA.comp Primrec.fst)).to₂))
   (anyPR.comp (Primrec.list_map (Primrec.list_range.comp hC)
     (minusPR p (hx.comp Primrec.fst) (hl.comp Primrec.fst) Primrec.snd
       (hq.comp Primrec.fst) (hA.comp Primrec.fst)).to₂))))
private theorem separatePR (hx : Primrec x) (hy : Primrec ys) (hk : Primrec k) :
   Primrec (fun a => rseparated (x a) (ys a) (k a)) := by
 have ck := cPR.comp (int_ofNat_primrec.comp hk)
 exact andPR.comp (lePR.comp ck (vPR.comp hx))
   (allPR.comp (Primrec.list_map hy (lePR.comp
     (Primrec.list_append.comp (vPR.comp Primrec.snd) (ck.comp Primrec.fst))
     ((vPR.comp hx).comp Primrec.fst)).to₂))
set_option maxHeartbeats 1200000 in
theorem rcompareElimPR (p : ℕ) (hq : Primrec q) (hb : Primrec b) (hm : Primrec m) (hx : Primrec x)
   (hl : Primrec l) (hA : Primrec A) :
   Primrec (fun a => rcompareElim p (q a) (b a,m a,x a,l a) (A a)) := by
 have hr := stripPR.comp hx hA
 have hc := coeffPR.comp hx hA
 have hK : Primrec (fun a => R11LogicComb.gap (rweight (rstrip (x a) (A a)))) :=
   Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) (weightPR.comp hr)) (Primrec.const 8)
 have hy := othersPR hm hx hb
 have hf : Primrec (fun a => (List.range (R11LogicComb.gap (rweight (rstrip (x a) (A a))))).map
     (fun k => rfixed p (x a) k (q a) (A a))) :=
   Primrec.list_map (Primrec.list_range.comp hK) (fixedPR p (hx.comp Primrec.fst)
     Primrec.snd (hq.comp Primrec.fst) (hA.comp Primrec.fst)).to₂
 have hclose : Primrec (fun a => (rothers (m a) (x a) (b a)).flatMap fun y =>
     (List.range (R11LogicComb.gap (rweight (rstrip (x a) (A a))))).map
       (fun k => rplus p (x a) y k (q a) (A a))) := by
   let W := α×ℕ
   have hg : Primrec₂ (fun a y =>
     (List.range (R11LogicComb.gap (rweight (rstrip (x a) (A a))))).map
       (fun k => rplus p (x a) y k (q a) (A a))) :=
     (Primrec.list_map ((Primrec.list_range.comp hK).comp (Primrec.fst : Primrec (Prod.fst : W→α)))
       (plusPR p (hx.comp (Primrec.fst.comp Primrec.fst))
         (Primrec.snd.comp (Primrec.fst : Primrec (Prod.fst : W×ℕ→W)))
         Primrec.snd (hq.comp (Primrec.fst.comp Primrec.fst))
         (hA.comp (Primrec.fst.comp Primrec.fst))).to₂).to₂
   exact Primrec.list_flatMap hy hg
 exact Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (comparePR.comp hq hr)
   (orPR.comp (anyPR.comp hf) (orPR.comp (anyPR.comp hclose)
     (andPR.comp (separatePR hx hy hK)
       (remotePR p hq hx hl hA (extPR.comp hb hr) (Primrec.succ.comp (int_natAbs_primrec.comp hc))))))
theorem rawMaximumPR (hm : Primrec m) (hx : Primrec x) (hb : Primrec b) :
   Primrec (fun a => rawMaximum (m a) (x a) (b a)) :=
 allPR.comp (Primrec.list_map (othersPR hm hx hb)
   ((lePR.comp (vPR.comp Primrec.snd) (vPR.comp (hx.comp Primrec.fst))).to₂))
end Lift
end RadixElim.Flat.PowerRemove.RawPower
namespace RadixElim.Flat.PowerRemove.RawPower
open FlatEmit FlatRead RadixCodeFold
open LTS.NatFlatAux
abbrev Token := ℕ × (ℕ × ℕ)
abbrev Post := List Token
private def op (t : ℕ) : Token := (t,0,0)
private def falsePost : Post := [op 4]
def post {m : ℕ} : Form m → Post
 | .eq A B => [(1,lcode A,lcode B)]
 | .lt A B => [(2,lcode A,lcode B)]
 | .dvd d A => [(3,d,lcode A)]
 | .falsity => falsePost
 | .neg F => post F ++ [op 5]
 | .conj F G => post F ++ post G ++ [op 6]
 | .disj F G => post F ++ post G ++ [op 7]
 | .some _ => falsePost
def scanNode (_ : Unit) (z : ℕ × List Post) : Post :=
 let (tag,u) := z.1.unpair
 let (a,b) := u.unpair
 let get := fun i => z.2.getD i falsePost
 if tag = 1 then [(1,a,b)]
 else if tag = 2 then [(2,a,b)]
 else if tag = 3 then [(3,a,b)]
 else if tag = 5 then get u ++ [op 5]
 else if tag = 6 then get a ++ get b ++ [op 6]
 else if tag = 7 then get a ++ get b ++ [op 7]
 else falsePost
def scan (c : ℕ) : Post := value scanNode () c
theorem scan_code {m : ℕ} (F : Form m) : scan F.code=post F := by
 induction F with
 | eq A B => simp [scan,value,scanNode,post,Form.code]
 | lt A B => simp [scan,value,scanNode,post,Form.code]
 | dvd d A => simp [scan,value,scanNode,post,Form.code]
 | falsity => simp [scan,value,scanNode,post,Form.code]
 | neg F ih =>
   have hv := RadixCodeFold.lookup scanNode () falsePost (i:=F.code) (n:=Nat.pair 5 F.code) (RadixRaw.payload_lt_tag 5 F.code (by decide))
   have hh := hv.trans ih
   simp only [List.getD_eq_getElem?_getD] at hh
   simp [scan,value,scanNode,post,Form.code,hh]
 | conj F G ihF ihG =>
   have hf := RadixCodeFold.lookup scanNode () falsePost (i:=F.code) (n:=Nat.pair 6 (Nat.pair F.code G.code)) (RadixRaw.left_lt_bin 6 F.code G.code (by decide))
   have hg := RadixCodeFold.lookup scanNode () falsePost (i:=G.code) (n:=Nat.pair 6 (Nat.pair F.code G.code)) (RadixRaw.right_lt_bin 6 F.code G.code (by decide))
   have hF := hf.trans ihF
   have hG := hg.trans ihG
   simp only [List.getD_eq_getElem?_getD] at hF hG
   simp [scan,value,scanNode,post,Form.code,hF,hG]
 | disj F G ihF ihG =>
   have hf := RadixCodeFold.lookup scanNode () falsePost (i:=F.code) (n:=Nat.pair 7 (Nat.pair F.code G.code)) (RadixRaw.left_lt_bin 7 F.code G.code (by decide))
   have hg := RadixCodeFold.lookup scanNode () falsePost (i:=G.code) (n:=Nat.pair 7 (Nat.pair F.code G.code)) (RadixRaw.right_lt_bin 7 F.code G.code (by decide))
   have hF := hf.trans ihF
   have hG := hg.trans ihG
   simp only [List.getD_eq_getElem?_getD] at hF hG
   simp [scan,value,scanNode,post,Form.code,hF,hG]
 | some F _ => simp [scan,value,scanNode,post,Form.code]
private theorem scanNodePR : Primrec₂ scanNode := by
 let E := Unit × (ℕ × List Post)
 have hu : Primrec (fun e : E => e.2.1.unpair.2) := Primrec.snd.comp <|
   Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
 have ht : Primrec (fun e : E => e.2.1.unpair.1) := Primrec.fst.comp <|
   Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
 have ha : Primrec (fun e : E => e.2.1.unpair.2.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp hu)
 have hb : Primrec (fun e : E => e.2.1.unpair.2.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp hu)
 have get {i : E→ℕ} (h : Primrec i) := (Primrec.list_getD falsePost).comp (Primrec.snd.comp Primrec.snd) h
 have atom (t : ℕ) : Primrec (fun e : E => [(t,e.2.1.unpair.2.unpair.1,e.2.1.unpair.2.unpair.2)]) :=
   Primrec.list_cons.comp ((Primrec.const t).pair (ha.pair hb)) (Primrec.const [])
 have test (t : ℕ) := Primrec.eq.comp ht (Primrec.const t)
 exact (Primrec.ite (test 1) (atom 1) (Primrec.ite (test 2) (atom 2)
   (Primrec.ite (test 3) (atom 3)
   (Primrec.ite (test 5) (Primrec.list_concat.comp (get hu) (Primrec.const (op 5)))
   (Primrec.ite (test 6) (Primrec.list_concat.comp (Primrec.list_append.comp (get ha) (get hb)) (Primrec.const (op 6)))
   (Primrec.ite (test 7) (Primrec.list_concat.comp (Primrec.list_append.comp (get ha) (get hb)) (Primrec.const (op 7)))
   (Primrec.const falsePost))))))).to₂
theorem scan_primrec : Primrec scan := (value_primrec scanNodePR).comp (Primrec.const ()) Primrec.id
abbrev WCtx := List Bool × (ℕ × ℕ)
abbrev WState := ℕ × List ℕ
def runStep (p : ℕ) (C : WCtx) (s : WState) (t : Token) : WState :=
 let (tag,a,b) := t
 let D : RContext := (C.1,C.2.1,C.2.2,s.1)
 let get := fun i => s.2.getD i atomFalse
 if tag=1 then (s.1+1,rcompareElim p false D (rdiff (readLin a) (readLin b))::s.2)
 else if tag=2 then (s.1+1,rcompareElim p true D (rdiff (readLin a) (readLin b))::s.2)
 else if tag=3 then (s.1+1,(if a=0 then rcompareElim p false D (readLin b) else rmod p C.2.2 a (readLin b))::s.2)
 else if tag=5 then (s.1,qNeg (get 0)::s.2.tail)
 else if tag=6 then (s.1,qConj (get 1) (get 0)::s.2.tail.tail)
 else if tag=7 then (s.1,qDisj (get 1) (get 0)::s.2.tail.tail)
 else (s.1,atomFalse::s.2)
def rawRewrite (p total x start : ℕ) (mask : List Bool) (c : ℕ) : ℕ :=
 ((scan c).foldl (runStep p (mask,total,x)) (start,[])).2.getD 0 atomFalse
private theorem codeLin_rename {n m : ℕ} (A : LTerm n) (f : Fin n→Fin m)
   (hf : ∀ i, (f i).val=i.val) : codeLin (renameTerm f A)=codeLin A := by
 have h (s : Symbol n) : (renameSym f s).code=s.code := by
   cases s <;> simp [renameSym,Symbol.code,hf]
 simp [codeLin,renameTerm,List.map_map,Function.comp_def,h]
set_option maxHeartbeats 1800000 in
theorem run_tag {n m : ℕ} (p : ℕ) (F : Form n) (hF : QF F)
   (f : Fin n→Fin m) (hf : ∀ i,(f i).val=i.val)
   (g : Fin (collect F).length→Fin m) (start : ℕ) (hg : ∀ j,(g j).val=start+j.val)
   (x : Fin m) (bv : List Bool) (b : Fin m→Bool) (hb : ∀ i,getMask bv i.val=b i)
   (S : List ℕ) : (post F).foldl (runStep p (bv,m,x.val)) (start,S) =
     (start+(collect F).length,((tag F f g).rewrite p b x).code::S) := by
 induction F generalizing start S with
 | eq A B =>
   let j : Fin (collect (Form.eq A B)).length := ⟨0,by simp [collect]⟩
   have ht : (g j).val=start := by simpa [j] using hg j
   have ha : rdiff (readLin (lcode A)) (readLin (lcode B)) = codeLin (renameTerm f (diff A B)) := by
     simp [readLin_lcode,rdiff_code,codeLin_rename _ f hf]
   have hc := rcompareElim_code p false bv b hb x (g j) (renameTerm f (diff A B))
   rw [ht,codeLin_rename _ f hf] at hc
   simpa [post,runStep,collect,tag,Logged.rewrite,rdiff_code,j] using
     congrArg (fun c => (start+1,c::S)) hc
 | lt A B =>
   let j : Fin (collect (Form.lt A B)).length := ⟨0,by simp [collect]⟩
   have ht : (g j).val=start := by simpa [j] using hg j
   have ha : rdiff (readLin (lcode A)) (readLin (lcode B)) = codeLin (renameTerm f (diff A B)) := by
     simp [readLin_lcode,rdiff_code,codeLin_rename _ f hf]
   have hc := rcompareElim_code p true bv b hb x (g j) (renameTerm f (diff A B))
   rw [ht,codeLin_rename _ f hf] at hc
   simpa [post,runStep,collect,tag,Logged.rewrite,rdiff_code,j] using
     congrArg (fun c => (start+1,c::S)) hc
 | dvd d A =>
   let j : Fin (collect (Form.dvd d A)).length := ⟨0,by simp [collect]⟩
   have ht : (g j).val=start := by simpa [j] using hg j
   have ha : readLin (lcode A)=codeLin (renameTerm f A) := by simp [readLin_lcode,codeLin_rename _ f hf]
   by_cases hd : d=0
   · have hc := rcompareElim_code p false bv b hb x (g j) (renameTerm f A)
     rw [ht,codeLin_rename _ f hf] at hc
     simpa [post,runStep,collect,tag,Logged.rewrite,j,hd] using
       congrArg (fun c => (start+1,c::S)) hc
   · have hc := rmod_code p x d (renameTerm f A)
     rw [codeLin_rename _ f hf] at hc
     simpa [post,runStep,collect,tag,Logged.rewrite,j,hd] using
       congrArg (fun c => (start+1,c::S)) hc
 | falsity => simp [post,falsePost,op,runStep,collect,tag,Logged.rewrite,Form.code,atomFalse]
 | neg F ih =>
   simp only [post,List.foldl_append,ih hF f hf g start hg S]
   simp [runStep,op,collect,tag,Logged.rewrite,Form.code,qNeg]
 | conj F G ihF ihG =>
   let gL := g ∘ idxL (collect F) (collect G)
   let gR := g ∘ idxR (collect F) (collect G)
   have hL (j) : (gL j).val=start+j.val := hg (idxL (collect F) (collect G) j)
   have hR (j) : (gR j).val=(start+(collect F).length)+j.val := by
     change (g (idxR (collect F) (collect G) j)).val = _
     simpa only [idxR,Nat.add_assoc] using hg (idxR (collect F) (collect G) j)
   rw [post,List.foldl_append,List.foldl_append,ihF hF.1 f hf gL start hL S,
     ihG hF.2 f hf gR (start+(collect F).length) hR _]
   simp [runStep,op,collect,tag,Logged.rewrite,Form.code,qConj,gL,gR,Nat.add_assoc]
 | disj F G ihF ihG =>
   let gL := g ∘ idxL (collect F) (collect G)
   let gR := g ∘ idxR (collect F) (collect G)
   have hL (j) : (gL j).val=start+j.val := hg (idxL (collect F) (collect G) j)
   have hR (j) : (gR j).val=(start+(collect F).length)+j.val := by
     change (g (idxR (collect F) (collect G) j)).val = _
     simpa only [idxR,Nat.add_assoc] using hg (idxR (collect F) (collect G) j)
   rw [post,List.foldl_append,List.foldl_append,ihF hF.1 f hf gL start hL S,
     ihG hF.2 f hf gR (start+(collect F).length) hR _]
   simp [runStep,op,collect,tag,Logged.rewrite,Form.code,qDisj,gL,gR,Nat.add_assoc]
 | some F _ => exact False.elim hF
theorem oldMask_widened {n m : ℕ} (σ : Scope n m) (F : Form m)
   (i : Fin (m+(collect F).length)) :
   getMask (List.ofFn (mask σ)) i.val = widenedMask σ F i := by
 refine Fin.addCases ?_ ?_ i
 · intro j
   simp [getMask,List.getD_eq_getElem?_getD,List.getElem?_ofFn,widenedMask,j.isLt]
 · intro j
   have h : ¬m+j.val<m := by omega
   simp [getMask,List.getD_eq_getElem?_getD,List.getElem?_ofFn,widenedMask,h]
theorem rawRewrite_code {n m : ℕ} (p : ℕ) (σ : Scope n m) (F : Form m) (hF : QF F)
   (x : Fin (m+(collect F).length)) :
   rawRewrite p (m+(collect F).length) x.val m (List.ofFn (mask σ)) F.code =
     ((allocated F).rewrite p (widenedMask σ F) x).code := by
 unfold rawRewrite
 rw [scan_code,run_tag p F hF (Fin.castAdd _) (fun _=>rfl) (Fin.natAdd m) m (fun _=>rfl)
   x _ (widenedMask σ F) (oldMask_widened σ F) []]
 simp [allocated]
private abbrev Exec := WCtx × (WState × Token)
set_option maxHeartbeats 1400000 in
private theorem runStepPR (p : ℕ) : Primrec (fun z : Exec => runStep p z.1 z.2.1 z.2.2) := by
 have C : Primrec (Prod.fst : Exec → WCtx) := Primrec.fst
 have U : Primrec (fun z : Exec => z.2.1) := Primrec.fst.comp Primrec.snd
 have T : Primrec (fun z : Exec => z.2.2) := Primrec.snd.comp Primrec.snd
 have hb : Primrec (fun z : Exec => z.1.1) := Primrec.fst.comp C
 have hm : Primrec (fun z : Exec => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp C)
 have hx : Primrec (fun z : Exec => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp C)
 have hl : Primrec (fun z : Exec => z.2.1.1) := Primrec.fst.comp U
 have hS : Primrec (fun z : Exec => z.2.1.2) := Primrec.snd.comp U
 have ht : Primrec (fun z : Exec => z.2.2.1) := Primrec.fst.comp T
 have ha : Primrec (fun z : Exec => z.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp T)
 have hd : Primrec (fun z : Exec => z.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp T)
 have hA := readLinPR.comp ha
 have hB := readLinPR.comp hd
 have sum := diffPR.comp hA hB
 have branch (q : Bool) := rcompareElimPR p (Primrec.const q) hb hm hx hl sum
 have dvd := Primrec.ite (Primrec.eq.comp ha (Primrec.const 0))
   (rcompareElimPR p (Primrec.const false) hb hm hx hl hB) (rmodPR p hx ha hB)
 have qPush {f : Exec → ℕ} (hf : Primrec f) :=
   (Primrec.succ.comp hl).pair (Primrec.list_cons.comp hf hS)
 have get (k : ℕ) := (Primrec.list_getD atomFalse).comp hS (Primrec.const k)
 have qTail := Primrec.list_tail.comp hS
 have test (k : ℕ) := Primrec.eq.comp ht (Primrec.const k)
 exact Primrec.ite (test 1) (qPush (branch false))
   (Primrec.ite (test 2) (qPush (branch true))
   (Primrec.ite (test 3) (qPush dvd)
   (Primrec.ite (test 5) (hl.pair (Primrec.list_cons.comp (notPR.comp (get 0)) qTail))
   (Primrec.ite (test 6) (hl.pair (Primrec.list_cons.comp (andPR.comp (get 1) (get 0)) (Primrec.list_tail.comp qTail)))
   (Primrec.ite (test 7) (hl.pair (Primrec.list_cons.comp (orPR.comp (get 1) (get 0)) (Primrec.list_tail.comp qTail)))
     (hl.pair (Primrec.list_cons.comp (Primrec.const atomFalse) hS)))))))
set_option maxHeartbeats 1000000 in
theorem rawRewrite_primrec {α : Type} [Primcodable α] (p : ℕ)
   {total x start c : α → ℕ} {b : α → List Bool}
   (hm : Primrec total) (hx : Primrec x) (hl : Primrec start) (hb : Primrec b) (hc : Primrec c) :
   Primrec (fun a => rawRewrite p (total a) (x a) (start a) (b a) (c a)) := by
 have hs : Primrec₂ (fun a (z : WState × Token) => runStep p (b a,total a,x a) z.1 z.2) :=
   ((runStepPR p).comp (((hb.pair (hm.pair hx)).comp Primrec.fst).pair Primrec.snd)).to₂
 have hr := Primrec.list_foldl (scan_primrec.comp hc) (hl.pair (Primrec.const [])) hs
 exact (Primrec.list_getD atomFalse).comp (Primrec.snd.comp hr) (Primrec.const 0)
end RadixElim.Flat.PowerRemove.RawPower
end
section
namespace R11LogicComb.RawGuards
open Encodable RadixElim.Flat LTS.NatFlatAux RadixElim.Flat.PowerRemove
open FlatEmit
abbrev TermCells := List (ℕ × ℕ)
def termCode (z : ℤ) (s : ℕ) : ℕ := encode ([(encode z,s)] : TermCells)
def coeffNeg (c : ℕ) : ℕ := encode (-((decode c : Option ℤ).getD 0))
def termNeg (a : ℕ) : ℕ :=
 encode (((decode a : Option TermCells).getD []).map (fun (c,s) => (coeffNeg c,s)))
@[simp] theorem termNeg_lcode (a : LTerm m) : termNeg (lcode a) = lcode (mul (-1) a) := by
 unfold termNeg lcode mul
 simp only [Encodable.encodek,Option.getD_some,List.map_map]
 apply congrArg encode
 apply List.map_congr_left
 intro t ht
 rcases t with ⟨c,s⟩
 simp only [Function.comp_apply,coeffNeg,Encodable.encodek,Option.getD_some,neg_one_mul]
def rawEq (a b : ℕ) : ℕ := Nat.pair 1 (Nat.pair a b)
def rawPosLog (p a j : ℕ) : ℕ :=
 qConj (qNeg (atomLt a (termCode 1 (Nat.pair 2 j))))
   (atomLt a (termCode p (Nat.pair 2 j)))
def rawLogGraph (p a j : ℕ) : ℕ :=
 qDisj (qConj (rawEq a termZero) (rawEq (termCode 1 (Nat.pair 1 j)) termZero))
   (qDisj (rawPosLog p a j) (rawPosLog p (termNeg a) j))
@[simp] theorem rawPosLog_code (p : ℕ) (A : LTerm m) (j : Fin m) :
   rawPosLog p (lcode A) j.val = (posLog p A j).code := by
 simp [rawPosLog,qConj,qNeg,atomLt,termCode,posLog,nonstrict,Form.code,
   powTerm,lcode,Symbol.code]
theorem rawLogGraph_code (p : ℕ) (A : LTerm m) (j : Fin m) :
   rawLogGraph p (lcode A) j.val = (logGraph p A j).code := by
 unfold rawLogGraph
 rw [termNeg_lcode]
 simp [logGraph,Form.code,qDisj,qConj,rawEq,termCode,termZero,
   var,lcode,Symbol.code,← rawPosLog_code]
private theorem stable_lcode {n m : ℕ} (A : LTerm n) (f : Fin n → Fin m)
   (hf : ∀ i,(f i).val=i.val) : lcode (renameTerm f A) = lcode A := by
 have hs (t : Symbol n) : (renameSym f t).code=t.code := by
   cases t <;> simp [renameSym,Symbol.code,hf]
 simp [lcode,renameTerm,List.map_map,Function.comp_def,hs]
private theorem rename_logGraph {n m : ℕ} (f : Fin n → Fin m) (p : ℕ)
   (A : LTerm n) (j : Fin n) :
   rename (logGraph p A j) f = logGraph p (renameTerm f A) (f j) := by
 simp [logGraph,posLog,nonstrict,rename,renameTerm,powTerm,var,renameSym,mul,
   List.map_map,Function.comp_def]
private theorem emit_guard_code (p : ℕ) (A : LTerm n) (D : Chain (n+1) m) :
   (rename (emitLog p A) D.base).code = rawLogGraph p (lcode A) n := by
 rw [emitLog,rename_logGraph,← rawLogGraph_code]
 rw [stable_lcode _ _ D.base_val]
 have hc : lcode (renameTerm Fin.castSucc A) = lcode A :=
   stable_lcode A Fin.castSucc (fun _ => rfl)
 rw [hc,D.base_val]
 rfl
private theorem node (k : ℕ) : Primrec (Nat.pair k) :=
 Primrec₂.natPair.comp (Primrec.const k) Primrec.id
private theorem bin (k : ℕ) : Primrec₂ (fun a b => Nat.pair k (Nat.pair a b)) :=
 (node k).comp₂ Primrec₂.natPair
def guardStep (p : ℕ) (u : ℕ × (ℕ × ℕ)) : ℕ × ℕ :=
 (u.2.1-1,qConj (rawLogGraph p u.1 (u.2.1-1)) u.2.2)
def guardFold (p i : ℕ) (L : List ℕ) : ℕ × ℕ :=
 L.foldr (fun a b => guardStep p (a,b)) (i,qNeg atomFalse)
def rawGuards (p n : ℕ) (L : List ℕ) : ℕ :=
 (guardFold p (n+L.length) L).2
private theorem guardFold_fst (p i : ℕ) (L : List ℕ) :
   (guardFold p i L).1=i-L.length := by
 induction L with
 | nil => simp [guardFold]
 | cons a L ih =>
   change (guardFold p i L).1 - 1 = i - (L.length+1)
   rw [ih,Nat.sub_sub]
@[simp] theorem rawGuards_nil (p n : ℕ) : rawGuards p n [] = qNeg atomFalse := rfl
@[simp] theorem rawGuards_cons (p n a : ℕ) (L : List ℕ) :
   rawGuards p n (a::L) = qConj (rawLogGraph p a n) (rawGuards p (n+1) L) := by
 have h : n+(a::L).length=n+1+L.length := by simp; omega
 unfold rawGuards
 rw [h]
 change (guardStep p (a,guardFold p (n+1+L.length) L)).2 = _
 simp [guardStep,guardFold_fst]
def codeChain : {n m : ℕ} → Chain n m → List ℕ
 | _,_,.nil => []
 | _,_,.cons A D => lcode A :: codeChain D
theorem rawGuards_code (p : ℕ) (D : Chain n m) :
   rawGuards p n (codeChain D) = (D.guards (@emitLog p)).code := by
 induction D with
 | nil => rfl
 | cons A D ih => simp [codeChain,Chain.guards,Form.code,emit_guard_code,ih,qConj]
private theorem termCode_pr : Primrec₂ termCode :=
 (Primrec.encode.comp (Primrec.list_cons.comp
   ((Primrec.encode.comp Primrec.fst).pair Primrec.snd) (Primrec.const []))).to₂
private theorem coeffNeg_pr : Primrec coeffNeg :=
 Primrec.encode.comp (RadixRaw.int_neg_primrec.comp
   (Primrec.option_getD.comp (Primrec.decode (α:=ℤ)) (Primrec.const 0)))
private theorem termNeg_pr : Primrec termNeg := by
 have h : Primrec (fun z : ℕ × ℕ => (coeffNeg z.1,z.2)) :=
   (coeffNeg_pr.comp Primrec.fst).pair Primrec.snd
 exact Primrec.encode.comp (Primrec.list_map
   (Primrec.option_getD.comp (Primrec.decode (α:=TermCells)) (Primrec.const []))
   (h.comp Primrec.snd).to₂)
private theorem rawPosLog_pr (p : ℕ) : Primrec₂ (rawPosLog p) := by
 have i : Primrec (fun u : ℕ × ℕ => Nat.pair 2 u.2) :=
   (node 2).comp Primrec.snd
 have pow (c : ℤ) : Primrec (fun u : ℕ × ℕ => termCode c (Nat.pair 2 u.2)) :=
   termCode_pr.comp (Primrec.const c) i
 exact ((bin 6).comp ((node 5).comp ((bin 2).comp Primrec.fst (pow 1)))
   ((bin 2).comp Primrec.fst (pow p))).to₂
theorem rawLogGraph_pr (p : ℕ) : Primrec₂ (rawLogGraph p) := by
 have v : Primrec (fun u : ℕ × ℕ => termCode 1 (Nat.pair 1 u.2)) :=
   termCode_pr.comp (Primrec.const 1) ((node 1).comp Primrec.snd)
 have vh : Primrec (fun u : ℕ × ℕ =>
     qConj (rawEq u.1 termZero) (rawEq (termCode 1 (Nat.pair 1 u.2)) termZero)) :=
   (bin 6).comp ((bin 1).comp Primrec.fst (Primrec.const termZero))
     ((bin 1).comp v (Primrec.const termZero))
 have pg : Primrec (fun u : ℕ × ℕ => rawPosLog p u.1 u.2) := rawPosLog_pr p
 have ng : Primrec (fun u : ℕ × ℕ => rawPosLog p (termNeg u.1) u.2) :=
   (rawPosLog_pr p).comp (termNeg_pr.comp Primrec.fst) Primrec.snd
 exact ((bin 7).comp vh ((bin 7).comp pg ng)).to₂
private theorem guardStep_pr (p : ℕ) : Primrec (guardStep p) := by
 let U := ℕ × (ℕ × ℕ)
 have i : Primrec (fun u : U => u.2.1-1) :=
   Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
 exact i.pair ((bin 6).comp ((rawLogGraph_pr p).comp Primrec.fst i)
   (Primrec.snd.comp Primrec.snd))
private theorem guardFold_pr (p : ℕ) : Primrec₂ (guardFold p) := by
 have h : Primrec₂ (fun (_ : ℕ × List ℕ) (u : ℕ × (ℕ × ℕ)) => guardStep p u) :=
   ((guardStep_pr p).comp Primrec.snd).to₂
 exact (Primrec.list_foldr Primrec.snd (Primrec.fst.pair (Primrec.const (qNeg atomFalse))) h).to₂
theorem rawGuards_pr (p : ℕ) : Primrec₂ (rawGuards p) :=
 (Primrec.snd.comp ((guardFold_pr p).comp
   (Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)) Primrec.snd)).to₂
end R11LogicComb.RawGuards
end
section
namespace LTS.NatFlatAux.RawWorkCode
open RadixElim.Flat RadixElim.Flat.PowerRemove
def localOps (p : ℕ) : Ops where
 defsC := RawAllocate.definitionCodes
 maxC := RawPower.rawMaximum
 rewriteC := RawPower.rawRewrite p
theorem localOps_correct (p : ℕ) : (localOps p).Correct p where
 defs_eq σ F _ := RawAllocate.definitionCodes_code σ F
 max_eq σ F x _ _ :=
   RawPower.rawMaximum_code _ _ (RawPower.oldMask_widened σ F) x
 rewrite_eq σ F x hF _ := RawPower.rawRewrite_code p σ F hF x
theorem localOps_effective (p : ℕ) : (localOps p).Effective where
 defs_pr := RawAllocate.definitionCodes_primrec
 max_pr := RawPower.rawMaximumPR Primrec.fst
   (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
 rewrite_pr := RawPower.rawRewrite_primrec p Primrec.fst
   (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
   (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
   (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
private theorem guards_chain_same {n m : ℕ} (D : Chain n m) :
   R11LogicComb.RawGuards.codeChain D = chainCodes D := by
 induction D <;> simp [R11LogicComb.RawGuards.codeChain,chainCodes, *]
def rawInit (p n : ℕ) : PacketCode → Code :=
 initWith (R11LogicComb.RawGuards.rawGuards p) n
theorem rawInit_code (p n : ℕ) (P : Packet (n+1)) (h : QF P.matrix) :
   rawInit p n (ofPacket P) = ofWork (Work.initial p P) := by
 apply initWith_code p n _ _ P h
 intro a b D
 rw [←guards_chain_same]
 exact R11LogicComb.RawGuards.rawGuards_code p D
theorem rawInit_primrec (p : ℕ) : Primrec₂ (rawInit p) :=
 initWith_primrec (R11LogicComb.RawGuards.rawGuards_pr p)
def rawStep (p : ℕ) : Code → List Code := stepWith (localOps p)
theorem rawStep_code (p : ℕ) {n : ℕ} (S : Work n) :
   rawStep p (ofWork S) = (S.step p).map ofWork :=
 stepWith_code p (localOps_correct p) S
theorem rawStep_primrec (p : ℕ) : Primrec (rawStep p) :=
 stepWith_primrec (localOps_effective p)
def rawFinish : Code → PacketCode := finishWith RawAllocate.scopeFormCode
theorem rawFinish_code {n : ℕ} (S : Work n) :
   rawFinish (ofWork S) = ofPacket S.finish :=
 finishWith_code _ (fun σ F => RawAllocate.scopeFormCode_code σ F) S
theorem rawFinish_primrec : Primrec rawFinish :=
 finishWith_primrec RawAllocate.scopeFormCode_primrec
def rawBlock (p n : ℕ) (join : List PacketCode → PacketCode) : PacketCode → PacketCode :=
 project (rawInit p n) (rawStep p) rawFinish join
theorem rawBlock_code (p : ℕ) (hp : 1<p) {n : ℕ} (P : Packet (n+1)) (hq : QF P.matrix)
   (join : List PacketCode → PacketCode)
   (hjoin : ∀ L : List (Packet n), (∀ A ∈ L, QF A.matrix) →
     join (L.map ofPacket) = ofPacket (Packet.join L)) :
   rawBlock p n join (ofPacket P) = ofPacket ((concreteEngine p hp n).project P) :=
 project_concrete_code p hp P (rawInit_code p n P hq) (rawStep_code p)
   (fun S _ => rawFinish_code S) hjoin
theorem rawBlock_pair_primrec (p : ℕ)
   {join : ℕ → List PacketCode → PacketCode} (hjoin : Primrec₂ join) :
   Primrec₂ (fun n c => rawBlock p n (join n) c) := by
 have r : Primrec (fun z : ℕ × PacketCode => results (rawStep p) (rawInit p z.1 z.2)) :=
   (results_primrec (rawStep_primrec p)).comp (rawInit_primrec p)
 have out : Primrec (fun z : ℕ × PacketCode =>
     (results (rawStep p) (rawInit p z.1 z.2)).map rawFinish) :=
   Primrec.list_map r (rawFinish_primrec.comp Primrec.snd).to₂
 exact (hjoin.comp Primrec.fst out).to₂
end LTS.NatFlatAux.RawWorkCode
end
section
namespace LTS.NatFlatAux.RawPacketMerge
open RadixElim.Flat RadixElim.Flat.PowerRemove RawAllocate RawWorkCode Encodable
def shifted (cut d i : ℕ) : ℕ := if i < cut then i else i+d
def shiftScope (cut d m : ℕ) : List (Option ℕ) :=
 (List.range m).map fun i => some (shifted cut d i)
theorem shiftScope_PR : Primrec (fun z : ℕ × (ℕ × ℕ) => shiftScope z.1 z.2.1 z.2.2) := by
 let E := ℕ × (ℕ × ℕ)
 let V := E × ℕ
 have i : Primrec (fun z : V => z.2) := Primrec.snd
 have c : Primrec (fun z : V => z.1.1) := Primrec.fst.comp Primrec.fst
 have d : Primrec (fun z : V => z.1.2.1) :=
   Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
 have a : Primrec (fun z : V => some (shifted z.1.1 z.1.2.1 z.2)) :=
   Primrec.option_some.comp (Primrec.ite (Primrec.nat_lt.comp i c) i (Primrec.nat_add.comp i d))
 exact Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)) a.to₂
theorem lookup_shiftScope (cut d m i : ℕ) (h : i < m) :
   scopeLookup (shiftScope cut d m) i = some (shifted cut d i) := by
 simp [scopeLookup,shiftScope,List.getD_eq_getElem?_getD,List.getElem?_range,h]
theorem rawScopeSym_match {a b : ℕ} (f : Fin a → Fin b) (s : List (Option ℕ))
   (h : ∀ i : Fin a, scopeLookup s i.val = some (f i).val) (u : Symbol a) :
   rawScopeSym s u.code = some (renameSym f u).code := by
 cases u <;> simp [rawScopeSym,Symbol.code,renameSym,h]
theorem scopeLCode_match {a b : ℕ} (f : Fin a → Fin b) (s : List (Option ℕ))
   (h : ∀ i : Fin a, scopeLookup s i.val = some (f i).val) (A : LTerm a) :
   scopeLCode s (lcode A) = lcode (renameTerm f A) := by
 unfold scopeLCode terms lcode renameTerm
 simp only [Encodable.encodek,Option.getD_some]
 apply congrArg encode
 simp only [List.filterMap_map,List.map_map]
 induction A with
 | nil => rfl
 | cons u A ih =>
   rcases u with ⟨c,i⟩
   simp [rawScopeCell,Function.comp_def] at ih
   simp [rawScopeCell,rawScopeSym_match f s h i,ih,Function.comp_def]
theorem scopeFormula_some {a b : ℕ} (f : Fin a → Fin b) (F : Form a) (hq : QF F) :
   scopeFormula (fun i => some (f i)) F = rename F f := by
 have ht : ∀ A : LTerm a, scopeTerm (fun i => some (f i)) A = renameTerm f A := by
   intro A
   have h (t : Symbol a) : scopeSymbol (fun i => some (f i)) t = some (renameSym f t) := by
     cases t <;> rfl
   simp [scopeTerm,renameTerm,h,List.filterMap_eq_map']
 induction F with
 | eq A B => simp [scopeFormula,rename,ht]
 | lt A B => simp [scopeFormula,rename,ht]
 | dvd d A => simp [scopeFormula,rename,ht]
 | falsity => rfl
 | neg A ih =>
   simp only [scopeFormula,rename]
   congr 1
   apply ih <;> assumption
 | conj A B ihA ihB =>
   simp only [scopeFormula,rename]
   congr 1
   · have hh := hq.1
     apply ihA <;> assumption
   · have hh := hq.2
     apply ihB <;> assumption
 | disj A B ihA ihB =>
   simp only [scopeFormula,rename]
   congr 1
   · have hh := hq.1
     apply ihA <;> assumption
   · have hh := hq.2
     apply ihB <;> assumption
 | some _ _ => exact False.elim hq
theorem scopeCode_some {a b : ℕ} (f : Fin a → Fin b) (cut d : ℕ)
   (h : ∀ i : Fin a, (f i).val = shifted cut d i.val) :
   scopeCode (fun i => some (f i)) = shiftScope cut d a := by
 apply List.ext_getElem
 · simp [scopeCode,shiftScope]
 · intro i hi hi'
   have hi0 : i<a := by simpa [scopeCode] using hi
   simpa [scopeCode,shiftScope] using congrArg some (h ⟨i,hi0⟩)
theorem scopeFormCode_match {a b : ℕ} (f : Fin a → Fin b) (cut d : ℕ)
   (h : ∀ i : Fin a, (f i).val = shifted cut d i.val) (F : Form a) (hq : QF F) :
   scopeFormCode (shiftScope cut d a) F.code = (rename F f).code := by
 rw [← scopeCode_some f cut d h,scopeFormCode_code,scopeFormula_some f F hq]
theorem scopeFormula_identity {a b : ℕ} (f : Fin a → Fin b)
   (h : ∀ i : Fin a, (f i).val = i.val) (F : Form a) (hq : QF F) :
   (rename F f).code = F.code := by
 induction F with
 | eq A B => simp [rename,Form.code,lcode_stable _ _ h]
 | lt A B => simp [rename,Form.code,lcode_stable _ _ h]
 | dvd d A => simp [rename,Form.code,lcode_stable _ _ h]
 | falsity => rfl
 | neg A ih =>
   have he : (rename A f).code = A.code := by apply ih <;> assumption
   simp [rename,Form.code,he]
 | conj A B ihA ihB =>
   have hA := hq.1
   have hB := hq.2
   have eA : (rename A f).code = A.code := by apply ihA <;> assumption
   have eB : (rename B f).code = B.code := by apply ihB <;> assumption
   simp [rename,Form.code,eA,eB]
 | disj A B ihA ihB =>
   have hA := hq.1
   have hB := hq.2
   have eA : (rename A f).code = A.code := by apply ihA <;> assumption
   have eB : (rename B f).code = B.code := by apply ihB <;> assumption
   simp [rename,Form.code,eA,eB]
 | some _ _ => exact False.elim hq
theorem weakenCodes {cut d a m k : ℕ} (D : Chain a m) (f : Fin a → Fin k)
   (hcut : cut ≤ a) (hk : k=a+d)
   (hf : ∀ i : Fin a, (f i).val = shifted cut d i.val) :
   (D.weaken f).1 = m+d ∧
     (∀ i : Fin m, ((D.weaken f).2.2 i).val = shifted cut d i.val) ∧
     chainCodes (D.weaken f).2.1 =
       (chainCodes D).map (scopeLCode (shiftScope cut d m)) := by
 induction D generalizing k with
 | nil => exact ⟨hk,hf,rfl⟩
 | @cons a m A D ih =>
   have hl : ∀ i : Fin (a+1), (liftName f i).val = shifted cut d i.val := by
     intro i
     refine Fin.lastCases ?_ (fun j => ?_) i
     · simp [liftName,shifted,show ¬ a < cut by omega,hk]
     · simpa [liftName] using hf j
   have ha : a ≤ m := by
     have h := (D.base (Fin.last a)).isLt
     rw [D.base_val] at h
     change a < m at h
     omega
   have hA : scopeLCode (shiftScope cut d m) (lcode A) = lcode (renameTerm f A) :=
     scopeLCode_match f _ (fun i => (lookup_shiftScope _ _ _ _ (by omega)).trans (congrArg some (hf i)).symm) A
   have h := ih (liftName f) (by omega) (by omega) hl
   rcases e : D.weaken (liftName f) with ⟨u,E,g⟩
   simp only [e] at h
   simp only [Chain.weaken,e,chainCodes,List.map_cons]
   exact ⟨h.1,h.2.1,congrArg₂ List.cons hA.symm h.2.2⟩
def merge (tag n : ℕ) (P Q : PacketCode) : PacketCode :=
 let d := P.1-n
 let s := shiftScope n d Q.1
 (Q.1+d,P.2.1 ++ Q.2.1.map (scopeLCode s),
   Nat.pair tag (Nat.pair P.2.2 (scopeFormCode s Q.2.2)))
theorem merge_code {n : ℕ} (P Q : Packet n) (hP : QF P.matrix) (hQ : QF Q.matrix)
   (tag : ℕ) (c : {k : ℕ} → Form k → Form k → Form k)
   (hc : ∀ (k : ℕ) (A B : Form k), (c A B).code = Nat.pair tag (Nat.pair A.code B.code)) :
   merge tag n (ofPacket P) (ofPacket Q) = ofPacket (Packet.merge c P Q) := by
 let d := P.size-n
 let f := P.chain.base
 have hf : ∀ i : Fin n, (f i).val = shifted n d i.val := by
   intro i
   simp [f,P.chain.base_val,shifted,i.isLt]
 have hn : n ≤ P.size := by
   by_cases h : n=0
   · simp [h]
   · let i : Fin n := ⟨n-1,by omega⟩
     have hlt := (P.chain.base i).isLt
     rw [P.chain.base_val] at hlt
     change n-1 < P.size at hlt
     omega
 have he : P.size=n+d := by dsimp [d]; omega
 obtain ⟨h1,h2,h3⟩ := weakenCodes Q.chain f (by omega) he hf
 simp only [merge,ofPacket,Packet.merge,hc,chainCodes_append]
 change (Q.size+d,chainCodes P.chain ++ _,
   Nat.pair tag (Nat.pair P.matrix.code _)) = _
 rw [← h1, h3, scopeFormCode_match _ n d h2 Q.matrix hQ,
   scopeFormula_identity (Q.chain.weaken f).2.1.base
     (Q.chain.weaken f).2.1.base_val P.matrix hP]
set_option maxHeartbeats 1600000 in
theorem merge_PR (tag : ℕ) :
   Primrec (fun z : ℕ × (PacketCode × PacketCode) => merge tag z.1 z.2.1 z.2.2) := by
 let V := ℕ × (PacketCode × PacketCode)
 have pn : Primrec (fun z : V => z.1) := Primrec.fst
 have p : Primrec (fun z : V => z.2.1) := Primrec.fst.comp Primrec.snd
 have q : Primrec (fun z : V => z.2.2) := Primrec.snd.comp Primrec.snd
 have d : Primrec (fun z : V => z.2.1.1-z.1) :=
   Primrec.nat_sub.comp (Primrec.fst.comp p) pn
 have s : Primrec (fun z : V => shiftScope z.1 (z.2.1.1-z.1) z.2.2.1) :=
   shiftScope_PR.comp (pn.pair (d.pair (Primrec.fst.comp q)))
 have h1 := Primrec.nat_add.comp (Primrec.fst.comp q) d
 have lm : Primrec (fun z : V => z.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp q)
 have rm := Primrec.list_map lm
   (scopeLCode_primrec.comp (s.comp Primrec.fst) Primrec.snd).to₂
 have h2 := Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp p)) rm
 have h3 := Primrec₂.natPair.comp (Primrec.const tag)
   (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.snd.comp p))
     (scopeFormCode_primrec.comp s (Primrec.snd.comp (Primrec.snd.comp q))))
 exact h1.pair (h2.pair h3)
theorem chain_arity {a b : ℕ} (c : Chain a b) :
   a + (chainCodes c).length = b := by
 induction c with
 | nil => simp [chainCodes]
 | cons A D ih => simp [chainCodes] at *; omega
def mergeAuto (tag : ℕ) (P Q : PacketCode) : PacketCode :=
 merge tag (P.1-P.2.1.length) P Q
theorem mergeAuto_code {n : ℕ} (P Q : Packet n) (hP : QF P.matrix) (hQ : QF Q.matrix)
   (tag : ℕ) (c : {k : ℕ} → Form k → Form k → Form k)
   (hc : ∀ (k : ℕ) (A B : Form k), (c A B).code = Nat.pair tag (Nat.pair A.code B.code)) :
   mergeAuto tag (ofPacket P) (ofPacket Q) = ofPacket (Packet.merge c P Q) := by
 have h : (ofPacket P).1-(ofPacket P).2.1.length = n := by
   have hc := chain_arity P.chain
   change P.size-(chainCodes P.chain).length = n
   omega
 rw [mergeAuto,h]
 exact merge_code P Q hP hQ tag c hc
theorem mergeAuto_PR (tag : ℕ) : Primrec₂ (mergeAuto tag) := by
 let V := PacketCode × PacketCode
 have h : Primrec (fun z : V => z.1.1-z.1.2.1.length) :=
   Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
     (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
 exact ((merge_PR tag).comp (h.pair Primrec.id)).to₂
def rawJoin (n : ℕ) (ps : List PacketCode) : PacketCode :=
 ps.foldr (merge 7 n) (n,[],Nat.pair 4 0)
set_option maxHeartbeats 1000000 in
theorem rawJoin_PR : Primrec₂ rawJoin := by
 let E := ℕ × List PacketCode
 have hm : Primrec₂ (fun (z : E) (ab : PacketCode × PacketCode) =>
     merge 7 z.1 ab.1 ab.2) :=
   ((merge_PR 7).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
 have hz : Primrec (fun z : E => (z.1, ([] : List ℕ), Nat.pair 4 0)) :=
   Primrec.fst.pair (Primrec.const _)
 exact (Primrec.list_foldr Primrec.snd hz hm).to₂
theorem rawJoin_code {n : ℕ} (L : List (Packet n)) (hq : ∀ P ∈ L, QF P.matrix) :
   rawJoin n (L.map ofPacket) = ofPacket (Packet.join L) := by
 induction L with
 | nil => rfl
 | cons P L ih =>
   have hP := hq P (by simp)
   have hs : ∀ A ∈ L, QF A.matrix := fun A h => hq A (by simp [h])
   change merge 7 n (ofPacket P) (rawJoin n (L.map ofPacket)) =
     ofPacket (Packet.merge (@Form.disj) P (Packet.join L))
   rw [ih hs]
   exact merge_code P _ hP (Packet.join_qf L hs) 7 (@Form.disj) (by intros; rfl)
end LTS.NatFlatAux.RawPacketMerge
end
section
namespace LTS.NatFlatRaw
open RadixElim.Flat
abbrev RawTerm := List (ℤ × Option (Bool × ℕ))
def encodeSymbol {m : ℕ} : Symbol m → Option (Bool × ℕ)
 | .one => none
 | .v i => some (false,i.val)
 | .powAbs i => some (true,i.val)
def encodeTerm {m : ℕ} (t : LTerm m) : RawTerm :=
 t.map fun (c,s) => (c,encodeSymbol s)
def read (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0
def evalSymbol (p : ℕ) (v : List ℕ) (s : Option (Bool × ℕ)) : ℤ :=
 s.casesOn 1 (fun u => Int.ofNat (bif u.1 then p ^ read v u.2 else read v u.2))
def evalTerm (p : ℕ) (v : List ℕ) (t : RawTerm) : ℤ :=
 t.foldl (fun total (c,s) => total + c * evalSymbol p v s) 0
private theorem fold_add_eq_sum (p : ℕ) (v : List ℕ) (t : RawTerm) (z : ℤ) :
   t.foldl (fun a (c,s) => a+c*evalSymbol p v s) z =
     z + (t.map fun (c,s) => c*evalSymbol p v s).sum := by
 induction t generalizing z with
 | nil => simp
 | cons x t h =>
   rcases x with ⟨c,s⟩
   simp [h, Int.add_assoc]
theorem evalSymbol_correct {m : ℕ} (p : ℕ) (v : Fin m → ℕ) (s : Symbol m) :
   evalSymbol p (List.ofFn v) (encodeSymbol s) = nval p v s := by
 cases s <;> simp [evalSymbol,read,encodeSymbol,nval,List.getElem?_ofFn,Nat.cast_pow]
theorem evalTerm_correct {m : ℕ} (p : ℕ) (v : Fin m → ℕ) (t : LTerm m) :
   evalTerm p (List.ofFn v) (encodeTerm t) = neval p v t := by
 simp [evalTerm, fold_add_eq_sum, encodeTerm, neval, List.map_map, Function.comp_def,
   evalSymbol_correct]
theorem read_pr : Primrec₂ read :=
 (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
   (Primrec.const 0)).to₂
private theorem pow_pr : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
 Primrec₂.unpaired'.1 Nat.Primrec.pow
private theorem symbol_pr (p : ℕ) :
   Primrec (fun z : List ℕ × Option (Bool × ℕ) => evalSymbol p z.1 z.2) := by
 let S := (List ℕ × Option (Bool × ℕ)) × (Bool × ℕ)
 have hr : Primrec (fun z : S => read z.1.1 z.2.2) :=
   read_pr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
 have hp : Primrec (fun z : S => p ^ read z.1.1 z.2.2) := pow_pr.comp (Primrec.const p) hr
 have hargs : Primrec (fun z : S => bif z.2.1 then p ^ read z.1.1 z.2.2 else read z.1.1 z.2.2) :=
   Primrec.cond (Primrec.fst.comp Primrec.snd) hp hr
 have hs : Primrec₂ (fun (z : List ℕ × Option (Bool × ℕ)) (u : Bool × ℕ) =>
     Int.ofNat (bif u.1 then p ^ read z.1 u.2 else read z.1 u.2)) :=
   Primrec₂.mk (f := fun (z : List ℕ × Option (Bool × ℕ)) (u : Bool × ℕ) => Int.ofNat
     (bif u.1 then p ^ read z.1 u.2 else read z.1 u.2))
     (RadixRaw.int_ofNat_primrec.comp hargs)
 exact Primrec.option_casesOn Primrec.snd (Primrec.const 1) hs
theorem evalTerm_pr (p : ℕ) :
   Primrec (fun z : List ℕ × RawTerm => evalTerm p z.1 z.2) := by
 let S := (List ℕ × RawTerm) × (ℤ × (ℤ × Option (Bool × ℕ)))
 have hE : Primrec (fun z : S => evalSymbol p z.1.1 z.2.2.2) :=
   (symbol_pr p).comp ((Primrec.fst.comp Primrec.fst).pair
     (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
 have hM : Primrec (fun z : S => z.2.2.1 * evalSymbol p z.1.1 z.2.2.2) :=
   RadixRaw.int_mul_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hE
 have hS : Primrec₂ (fun (z : List ℕ × RawTerm) (rt : ℤ × (ℤ × Option (Bool × ℕ))) =>
   rt.1 + rt.2.1 * evalSymbol p z.1 rt.2.2) :=
   Primrec₂.mk (f := fun (z : List ℕ × RawTerm) (rt : ℤ × (ℤ × Option (Bool × ℕ))) => rt.1 + rt.2.1 * evalSymbol p z.1 rt.2.2)
     (RadixRaw.int_add_primrec.comp (Primrec.fst.comp Primrec.snd) hM)
 exact Primrec.list_foldl Primrec.snd (Primrec.const 0) hS
theorem evalLog_pr (p : ℕ) (hlog : Primrec (Nat.log p)) :
   Primrec (fun z : RawTerm × List ℕ => Nat.log p (evalTerm p z.2 z.1).natAbs) :=
 hlog.comp <| RadixRaw.int_natAbs_primrec.comp <|
   (evalTerm_pr p).comp (Primrec.snd.pair Primrec.fst)
theorem natDvd_pr : PrimrecRel (fun (d : ℕ) (z : ℤ) => (d:ℤ) ∣ z) := by
 apply PrimrecRel.of_eq (r := fun (d : ℕ) (z : ℤ) => z.natAbs % d = 0)
 · exact Primrec.eq.comp
     (Primrec.nat_mod.comp (RadixRaw.int_natAbs_primrec.comp Primrec.snd) Primrec.fst)
     (Primrec.const 0)
 · intro a b
   rw [Int.ofNat_dvd_left,Nat.dvd_iff_mod_eq_zero]
theorem intLt_pr : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
 let R (x y : ℤ) := (RadixRaw.components x).1 + (RadixRaw.components y).2 <
   (RadixRaw.components y).1 + (RadixRaw.components x).2
 apply PrimrecRel.of_eq (r := R)
 · have hp : Primrec (fun x : ℤ => (RadixRaw.components x).1) :=
     Primrec.fst.comp RadixRaw.components_primrec
   have hq : Primrec (fun x : ℤ => (RadixRaw.components x).2) :=
     Primrec.snd.comp RadixRaw.components_primrec
   exact Primrec.nat_lt.comp
     (Primrec.nat_add.comp (hp.comp Primrec.fst) (hq.comp Primrec.snd))
     (Primrec.nat_add.comp (hp.comp Primrec.snd) (hq.comp Primrec.fst))
 · intro x y
   have hx := RadixRaw.components_eq x
   have hy := RadixRaw.components_eq y
   dsimp only [R]
   omega
abbrev AtomArgs := List ℕ × (ℕ × (ℕ × (RawTerm × RawTerm)))
def atomEval (p : ℕ) (z : AtomArgs) : Bool :=
 let a := evalTerm p z.1 z.2.2.2.1
 let b := evalTerm p z.1 z.2.2.2.2
 if z.2.1 = 0 then decide (a=b)
 else if z.2.1 = 1 then decide (a<b)
 else decide ((z.2.2.1:ℤ) ∣ a)
set_option maxHeartbeats 1500000 in
theorem atomEval_pr (p : ℕ) : Primrec (atomEval p) := by
 have ha : Primrec (fun z : AtomArgs => evalTerm p z.1 z.2.2.2.1) :=
   (evalTerm_pr p).comp (Primrec.fst.pair
     (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
 have hb : Primrec (fun z : AtomArgs => evalTerm p z.1 z.2.2.2.2) :=
   (evalTerm_pr p).comp (Primrec.fst.pair
     (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
 have hd : Primrec (fun z : AtomArgs => z.2.2.1) :=
   Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have hk : Primrec (fun z : AtomArgs => z.2.1) := Primrec.fst.comp Primrec.snd
 exact Primrec.ite (Primrec.eq.comp hk (Primrec.const 0))
   (Primrec.eq.comp ha hb).decide
   (Primrec.ite (Primrec.eq.comp hk (Primrec.const 1))
     (intLt_pr.comp ha hb).decide (natDvd_pr.comp hd ha).decide)
end LTS.NatFlatRaw
end
section
namespace R11LogicComb.CodedTerminal
open RadixElim.Flat LTS.NatFlatRaw LTS.NatFlatAux RadixCodeFold Encodable
def symbolDecode (c : ℕ) : Option (Bool × ℕ) :=
 let q := c.unpair
 if q.1=1 then some (false,q.2)
 else if q.1=2 then some (true,q.2) else none
@[simp] theorem symbolDecode_code (s : Symbol m) :
   symbolDecode s.code = encodeSymbol s := by
 cases s <;> simp [symbolDecode,Symbol.code,encodeSymbol]
abbrev LPayload := List (ℕ × ℕ)
def termDecode (c : ℕ) : RawTerm :=
 ((decode c : Option LPayload).getD []).map fun (a,i) =>
   (((decode a : Option ℤ).getD 0), symbolDecode i)
@[simp] theorem termDecode_code (t : LTerm m) :
   termDecode (lcode t) = encodeTerm t := by
 unfold termDecode lcode encodeTerm
 rw [Encodable.encodek,Option.getD_some,List.map_map]
 apply List.map_congr_left
 intro u hu
 rcases u with ⟨a,i⟩
 simp only [Function.comp_apply,Encodable.encodek,Option.getD_some,symbolDecode_code]
theorem symbolDecode_pr : Primrec symbolDecode := by
 have k : Primrec (fun c : ℕ => c.unpair.1) := Primrec.fst.comp Primrec.unpair
 have i : Primrec (fun c : ℕ => c.unpair.2) := Primrec.snd.comp Primrec.unpair
 exact Primrec.ite (Primrec.eq.comp k (Primrec.const 1))
   (Primrec.option_some.comp ((Primrec.const false).pair i))
   (Primrec.ite (Primrec.eq.comp k (Primrec.const 2))
     (Primrec.option_some.comp ((Primrec.const true).pair i)) (Primrec.const none))
theorem termDecode_pr : Primrec termDecode := by
 let U := ℕ × (ℕ × ℕ)
 have h : Primrec (fun u : U =>
     (((decode u.2.1 : Option ℤ).getD 0), symbolDecode u.2.2)) :=
   (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.snd))
     (Primrec.const 0)).pair (symbolDecode_pr.comp (Primrec.snd.comp Primrec.snd))
 exact Primrec.list_map
   (Primrec.option_getD.comp (Primrec.decode (α:=LPayload)) (Primrec.const [])) h.to₂
def rawStep (p : ℕ) (v : List ℕ) (w : ℕ × List Bool) : Bool :=
 let a := w.1.unpair
 let b := a.2.unpair
 let get (i : ℕ) := w.2.getD i false
 if a.1=1 then atomEval p (v,0,0,termDecode b.1,termDecode b.2)
 else if a.1=2 then atomEval p (v,1,0,termDecode b.1,termDecode b.2)
 else if a.1=3 then atomEval p (v,2,b.1,termDecode b.2,[])
 else if a.1=5 then !(get a.2)
 else if a.1=6 then get b.1 && get b.2
 else if a.1=7 then get b.1 || get b.2
 else false
def evalRaw (p : ℕ) : List ℕ → ℕ → Bool := value (rawStep p)
set_option maxHeartbeats 1000000 in
theorem rawStep_pr (p : ℕ) : Primrec₂ (rawStep p) := by
 let E := List ℕ × (ℕ × List Bool)
 have v : Primrec (fun z : E => z.1) := Primrec.fst
 have q : Primrec (fun z : E => z.2.2) := Primrec.snd.comp Primrec.snd
 have a : Primrec (fun z : E => z.2.1.unpair) :=
   Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)
 have k : Primrec (fun z : E => z.2.1.unpair.1) := Primrec.fst.comp a
 have s : Primrec (fun z : E => z.2.1.unpair.2) := Primrec.snd.comp a
 have b : Primrec (fun z : E => z.2.1.unpair.2.unpair) := Primrec.unpair.comp s
 have bl : Primrec (fun z : E => z.2.1.unpair.2.unpair.1) := Primrec.fst.comp b
 have br : Primrec (fun z : E => z.2.1.unpair.2.unpair.2) := Primrec.snd.comp b
 have cg (f : E→ℕ) (hf : Primrec f) :
     Primrec (fun z : E => z.2.2.getD (f z) false) := (Primrec.list_getD false).comp q hf
 have test (i : ℕ) : PrimrecPred (fun z : E => z.2.1.unpair.1 = i) :=
   Primrec.eq.comp k (Primrec.const i)
 have f (tag : ℕ) : Primrec (fun z : E =>
     atomEval p (z.1,tag,0,termDecode z.2.1.unpair.2.unpair.1,
       termDecode z.2.1.unpair.2.unpair.2)) :=
   (atomEval_pr p).comp (v.pair ((Primrec.const tag).pair
     ((Primrec.const 0).pair ((termDecode_pr.comp bl).pair (termDecode_pr.comp br)))))
 have fd : Primrec (fun z : E =>
     atomEval p (z.1,2,z.2.1.unpair.2.unpair.1,termDecode z.2.1.unpair.2.unpair.2,[])) :=
   (atomEval_pr p).comp (v.pair ((Primrec.const 2).pair
     (bl.pair ((termDecode_pr.comp br).pair (Primrec.const [])))))
 exact (Primrec.ite (test 1) (f 0)
   (Primrec.ite (test 2) (f 1)
   (Primrec.ite (test 3) fd
   (Primrec.ite (test 5) (Primrec.not.comp (cg _ s))
   (Primrec.ite (test 6) (Primrec.and.comp (cg _ bl) (cg _ br))
   (Primrec.ite (test 7) (Primrec.or.comp (cg _ bl) (cg _ br))
     (Primrec.const false))))))).to₂
theorem evalRaw_pr (p : ℕ) : Primrec₂ (evalRaw p) :=
 value_primrec (rawStep_pr p)
private theorem evalRaw_neg (p : ℕ) (v : List ℕ) (c : ℕ) :
   evalRaw p v (Nat.pair 5 c) = !(evalRaw p v c) := by
 have h := lookup (rawStep p) v false (i:=c) (n:=Nat.pair 5 c)
   (RadixRaw.payload_lt_tag 5 c (by decide))
 simp only [List.getD] at h
 conv => lhs; unfold evalRaw value
 simp [rawStep,List.getD,h,evalRaw]
private theorem evalRaw_and (p : ℕ) (v : List ℕ) (c d : ℕ) :
   evalRaw p v (Nat.pair 6 (Nat.pair c d)) = (evalRaw p v c && evalRaw p v d) := by
 have hc := lookup (rawStep p) v false (i:=c) (n:=Nat.pair 6 (Nat.pair c d))
   (RadixRaw.left_lt_bin 6 c d (by decide))
 have hd := lookup (rawStep p) v false (i:=d) (n:=Nat.pair 6 (Nat.pair c d))
   (RadixRaw.right_lt_bin 6 c d (by decide))
 simp only [List.getD] at hc hd
 conv => lhs; unfold evalRaw value
 simp [rawStep,List.getD,hc,hd,evalRaw]
private theorem evalRaw_or (p : ℕ) (v : List ℕ) (c d : ℕ) :
   evalRaw p v (Nat.pair 7 (Nat.pair c d)) = (evalRaw p v c || evalRaw p v d) := by
 have hc := lookup (rawStep p) v false (i:=c) (n:=Nat.pair 7 (Nat.pair c d))
   (RadixRaw.left_lt_bin 7 c d (by decide))
 have hd := lookup (rawStep p) v false (i:=d) (n:=Nat.pair 7 (Nat.pair c d))
   (RadixRaw.right_lt_bin 7 c d (by decide))
 simp only [List.getD] at hc hd
 conv => lhs; unfold evalRaw value
 simp [rawStep,List.getD,hc,hd,evalRaw]
theorem evalRaw_correct (p : ℕ) (v : Fin m → ℕ) (F : Form m) (hq : QF F) :
   evalRaw p (List.ofFn v) F.code = true ↔ F.natRealize p v := by
 induction F with
 | eq A B => simp [evalRaw,value,rawStep,Form.code,atomEval,evalTerm_correct,Form.natRealize]
 | lt A B => simp [evalRaw,value,rawStep,Form.code,atomEval,evalTerm_correct,Form.natRealize]
 | dvd d A => simp [evalRaw,value,rawStep,Form.code,atomEval,evalTerm_correct,Form.natRealize]
 | falsity => simp [evalRaw,value,rawStep,Form.code,Form.natRealize]
 | neg F ih =>
   simp only [Form.code,evalRaw_neg,Bool.not_eq_true',Form.natRealize]
   simpa using not_congr (ih v hq)
 | conj F G hf hg =>
   simp only [Form.code,evalRaw_and,Bool.and_eq_true,Form.natRealize]
   exact and_congr (hf v hq.1) (hg v hq.2)
 | disj F G hf hg =>
   simp only [Form.code,evalRaw_or,Bool.or_eq_true,Form.natRealize]
   exact or_congr (hf v hq.1) (hg v hq.2)
 | some F ih => exact False.elim hq
end R11LogicComb.CodedTerminal
end
section
namespace LTS.UniqueAux
theorem nat_pow_pr : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
 Primrec₂.unpaired'.1 Nat.Primrec.pow
theorem log_search_eq (p n : ℕ) (hp : 1 < p) :
   n.findGreatest (fun k => p^k ≤ n) = Nat.log p n := by
 by_cases hn : n = 0
 · subst n
   simp
 · apply le_antisymm
   · apply Nat.le_log_of_pow_le hp
     exact Nat.findGreatest_spec (P := fun k => p ^ k ≤ n)
       (Nat.zero_le n) (by simpa only [Nat.pow_zero] using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))
   · exact Nat.le_findGreatest (Nat.log_le_self p n) (Nat.pow_log_le_self p hn)
theorem nat_log_pr (p : ℕ) (hp : 1 < p) : Primrec (Nat.log p) := by
 apply Primrec.of_eq (Primrec.nat_findGreatest Primrec.id
   (p := fun a k => p ^ k ≤ a) (Primrec.nat_le.comp
     (nat_pow_pr.comp (Primrec.const p) Primrec.snd) Primrec.fst))
 exact fun n => log_search_eq p n hp
end LTS.UniqueAux
end
section
namespace R11LogicComb.CodedTerminal
open RadixElim.Flat LTS.NatFlatRaw LTS.NatFlatAux
def chainCode : {m n : ℕ} → Chain m n → List ℕ
 | _,_,.nil => []
 | _,_,.cons a d => lcode a :: chainCode d
def codeLogVal (p : ℕ) (u : List ℕ × ℕ) : ℕ :=
 Nat.log p (evalTerm p u.1 (termDecode u.2)).natAbs
def logStep (p : ℕ) (u : List ℕ × ℕ) : List ℕ :=
 u.1 ++ [codeLogVal p u]
def runChainCode (p : ℕ) (e : List ℕ) (d : List ℕ) : List ℕ :=
 d.foldl (fun x k => logStep p (x,k)) e
private theorem ofFn_snoc {n : ℕ} (v : Fin n → ℕ) (w : ℕ) :
   List.ofFn (Fin.snoc v w) = List.ofFn v ++ [w] := by
 rw [List.ofFn_succ_last]
 simp
theorem runChainCode_correct (p : ℕ) (D : Chain m n) (v : Fin m → ℕ) :
   runChainCode p (List.ofFn v) (chainCode D) = List.ofFn (D.run p v) := by
 induction D with
 | nil => rfl
 | cons A D ih =>
   rw [chainCode,runChainCode,List.foldl_cons,Chain.run]
   change runChainCode p (logStep p (List.ofFn v,lcode A)) (chainCode D) = _
   rw [logStep,codeLogVal,termDecode_code,evalTerm_correct,← ofFn_snoc]
   exact ih _
private theorem logInput_pr :
   Primrec (fun u : List ℕ × ℕ => (termDecode u.2,u.1)) :=
 (termDecode_pr.comp Primrec.snd).pair Primrec.fst
private theorem logAppend_pr :
   Primrec (fun u : List ℕ × ℕ => u.1 ++ [u.2]) :=
 Primrec.list_append.comp Primrec.fst
   (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ)))
set_option maxHeartbeats 1000000 in
theorem codeLogVal_pr (p : ℕ) (hp : 1 < p) : Primrec (codeLogVal p) := by
 let f : RawTerm × List ℕ → ℕ := fun u => Nat.log p (evalTerm p u.2 u.1).natAbs
 let g : List ℕ × ℕ → RawTerm × List ℕ := fun u => (termDecode u.2,u.1)
 have hf : Primrec f := evalLog_pr p (LTS.UniqueAux.nat_log_pr p hp)
 have hg : Primrec g := logInput_pr
 have hc : Primrec (f ∘ g) := Primrec.comp (f:=f) (g:=g) hf hg
 exact Primrec.of_eq hc (fun _ => rfl)
theorem logStep_pr (p : ℕ) (hp : 1 < p) : Primrec (logStep p) := by
 unfold logStep
 exact logAppend_pr.comp (Primrec.fst.pair (codeLogVal_pr p hp))
set_option maxHeartbeats 1200000 in
theorem runChainCode_pr (p : ℕ) (hp : 1 < p) : Primrec₂ (runChainCode p) := by
 have hs : Primrec₂
     (fun (_ : List ℕ × List ℕ) (u : List ℕ × ℕ) => logStep p u) :=
   Primrec₂.mk (f := fun (_ : List ℕ × List ℕ) (u : List ℕ × ℕ) => logStep p u)
     ((logStep_pr p hp).comp
       (Primrec.snd : Primrec (fun z : (List ℕ × List ℕ) × (List ℕ × ℕ) => z.2)))
 exact (Primrec.list_foldl Primrec.snd Primrec.fst hs).to₂
abbrev PacketCode := List ℕ × ℕ
def packetCode (P : Packet n) : PacketCode := (chainCode P.chain,P.matrix.code)
def finish (p : ℕ) (e : List ℕ) (c : PacketCode) : Bool :=
 evalRaw p (runChainCode p e c.1) c.2
def finishClosed (p : ℕ) (c : PacketCode) : Bool := finish p [] c
theorem finish_pr (p : ℕ) (hp : 1 < p) : Primrec₂ (finish p) := by
 let U := List ℕ × PacketCode
 have hs : Primrec
     (fun u : U => runChainCode p u.1 u.2.1) :=
   (runChainCode_pr p hp).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
 exact ((evalRaw_pr p).comp hs (Primrec.snd.comp Primrec.snd)).to₂
theorem finishClosed_pr (p : ℕ) (hp : 1 < p) : Primrec (finishClosed p) :=
 (finish_pr p hp).comp (Primrec.const []) Primrec.id
theorem finish_correct (p : ℕ) (P : Packet n) (hq : QF P.matrix) (v : Fin n → ℕ) :
   finish p (List.ofFn v) (packetCode P) = true ↔ P.holds p v := by
 unfold finish packetCode Packet.holds
 rw [runChainCode_correct]
 exact evalRaw_correct p _ _ hq
theorem finishClosed_correct (p : ℕ) (P : Packet 0) (hq : QF P.matrix) :
   finishClosed p (packetCode P) = true ↔ P.holds p Fin.elim0 := by
 exact finish_correct p P hq Fin.elim0
end R11LogicComb.CodedTerminal
end
section
namespace R11LogicComb
open LTS.NatFlatAux RadixElim.Flat
theorem terminal_chain_wire (D : Chain n m) :
   CodedTerminal.chainCode D = RawWorkCode.chainCodes D := by
 induction D with
 | nil => rfl
 | cons A D ih => simp only [CodedTerminal.chainCode,RawWorkCode.chainCodes,ih]
def evalPacket (p : ℕ) (c : RawWorkCode.PacketCode) : Bool :=
 CodedTerminal.finishClosed p c.2
theorem evalPacket_pr (p : ℕ) (hp : 1 < p) : Primrec (evalPacket p) :=
 (CodedTerminal.finishClosed_pr p hp).comp Primrec.snd
theorem evalPacket_correct (p : ℕ) (P : Packet 0) (hq : QF P.matrix) :
   evalPacket p (RawWorkCode.ofPacket P) = true ↔ P.holds p Fin.elim0 := by
 simp only [evalPacket,RawWorkCode.ofPacket,← terminal_chain_wire]
 exact CodedTerminal.finishClosed_correct p P hq
theorem evalPacket_agrees (p : ℕ) (P : Packet 0) (hq : QF P.matrix) :
   evalPacket p (RawWorkCode.ofPacket P) = evalQF p P.matrix (P.chain.run p Fin.elim0) :=
 Bool.eq_iff_iff.mpr ((evalPacket_correct p P hq).trans (evalQF_sound p _ _ hq).symm)
end R11LogicComb
end
section
namespace LTS.NatFlatAux
open OMA.S_mo_106551
open RadixElim.Flat
def evalOriginal (p : ℕ) (hp : p.Prime) (F : Formula 0) : Bool :=
 evalConcrete p hp.one_lt (compileNatural p F)
theorem evalOriginal_sound (p : ℕ) (hp : p.Prime) (F : Formula 0) :
   evalOriginal p hp F = true ↔ F.realize p Fin.elim0 :=
 (evalConcrete_sound p hp.one_lt _).trans (compileNatural_correct p hp F)
theorem registered_main_of_code_agreement
   (f : ℕ → ℕ → Bool)
   (hf : ∀ p : ℕ, p.Prime → Computable (f p))
   (hc : ∀ (p : ℕ) (hp : p.Prime) (F : Formula 0), f p F.code = evalOriginal p hp F) :
   ∀ p : ℕ, p.Prime → ∃ d : ℕ → Bool, Computable d ∧
     ∀ F : Formula 0, d F.code = true ↔ F.realize p Fin.elim0 := by
 intro p hp
 refine ⟨f p, hf p hp, ?_⟩
 intro F
 rw [hc p hp F, evalOriginal_sound p hp F]
end LTS.NatFlatAux
end
section
namespace LTS.NatFlatAux.ConcreteWire
open RadixElim.Flat OMA.S_mo_106551
open RawNormalize RawWorkCode RawPacketMerge
def rawPure (n c : ℕ) : PacketCode := (n,[],c)
def rawNeg (P : PacketCode) : PacketCode :=
 (P.1,P.2.1,Nat.pair 5 P.2.2)
theorem rawPure_pr : Primrec₂ rawPure := by
 change Primrec (fun z : ℕ × ℕ => rawPure z.1 z.2)
 exact Primrec.fst.pair ((Primrec.const []).pair Primrec.snd)
theorem rawNeg_pr : Primrec rawNeg := by
 exact Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
   (Primrec₂.natPair.comp (Primrec.const 5) (Primrec.snd.comp Primrec.snd)))
def rawBinder (p n : ℕ) : PacketCode → PacketCode := rawBlock p n (rawJoin n)
theorem rawBinder_pr (p : ℕ) : Primrec₂ (rawBinder p) :=
 rawBlock_pair_primrec p rawJoin_PR
def codeOps (p : ℕ) : Ops PacketCode where
 pure := rawPure
 neg := rawNeg
 conjunction := mergeAuto 6
 disjunction := mergeAuto 7
 binder := rawBinder p
theorem codeOps_pr (p : ℕ) : OpsPR (codeOps p) where
 pure := rawPure_pr
 neg := rawNeg_pr
 conjunction := mergeAuto_PR 6
 disjunction := mergeAuto_PR 7
 binder := rawBinder_pr p
def typedProject (p : ℕ) (hp : 1 < p) {n : ℕ} (P : Packet (n+1)) : Packet n :=
 (concreteEngine p hp n).project P
theorem codeOps_correct (p : ℕ) (hp : 1 < p) :
   Compatible (codeOps p) (@ofPacket) (@typedProject p hp) where
 pure F := rfl
 neg P := rfl
 conjunction P Q hP hQ := mergeAuto_code P Q hP hQ 6 (@Form.conj) (by intros; rfl)
 disjunction P Q hP hQ := mergeAuto_code P Q hP hQ 7 (@Form.disj) (by intros; rfl)
 binder P hP := rawBlock_code p hp P hP _ (fun L hL => rawJoin_code L hL)
theorem typedProject_qf (p : ℕ) (hp : 1 < p) {n : ℕ} (P : Packet (n+1)) :
   QF (typedProject p hp P).matrix :=
 (concreteEngine p hp n).project_qf P
def rawFlatEval (p : ℕ) : ℕ → Bool := R11LogicComb.evalPacket p ∘ normCode (codeOps p) 0
theorem rawFlatEval_pr (p : ℕ) (hp : 1 < p) : Primrec (rawFlatEval p) :=
 (R11LogicComb.evalPacket_pr p hp).comp
   ((normCode_primrec (codeOps_pr p)).comp (Primrec.const 0) Primrec.id)
theorem rawFlatEval_correct (p : ℕ) (hp : 1 < p) (F : Form 0) :
   rawFlatEval p F.code = evalConcrete p hp F := by
 let X := normalize (@typedProject p hp) F
 have h := normCode_correct (codeOps_correct p hp) (fun P _ => typedProject_qf p hp P) F
 have hq : QF X.matrix := normalize_qf (@typedProject p hp) (fun P _ => typedProject_qf p hp P) F
 change R11LogicComb.evalPacket p (normCode (codeOps p) 0 F.code) =
   evalQF p X.matrix (X.chain.run p Fin.elim0)
 rw [h]
 exact R11LogicComb.evalPacket_agrees p X hq
set_option maxHeartbeats 1300000 in
theorem exact_original_with_lower (lower : ℕ → ℕ → ℕ)
   (hPR : ∀ p : ℕ, p.Prime → Primrec (lower p))
   (hcorrect : ∀ (p : ℕ) (F : Formula 0), lower p F.code = (compileNatural p F).code) :
   ∀ p : ℕ, p.Prime → ∃ d : ℕ → Bool, Computable d ∧
     ∀ F : Formula 0, d F.code = true ↔ F.realize p Fin.elim0 := by
 apply registered_main_of_code_agreement (fun p => rawFlatEval p ∘ lower p)
 · intro p hp
   have h₁ : Primrec (rawFlatEval p) := rawFlatEval_pr p hp.one_lt
   have h₂ : Primrec (lower p) := hPR p hp
   exact (Primrec.comp (f := rawFlatEval p) (g := lower p) h₁ h₂).to_comp
 · intro p hp F
   show rawFlatEval p (lower p F.code) = evalOriginal p hp F
   calc
     _ = rawFlatEval p (compileNatural p F).code := congrArg (rawFlatEval p) (hcorrect p F)
     _ = _ := rawFlatEval_correct p hp.one_lt (compileNatural p F)
end LTS.NatFlatAux.ConcreteWire
end
section
namespace RadixRaw.FlatCode
open RadixElim RadixCodeFold Encodable
abbrev Lin := List (ℕ×ℕ)
abbrev GTable := Rows (List ℕ)
def nv (i : ℕ) := Nat.pair 1 i
def np (i : ℕ) := Nat.pair 2 i
def nc : ℕ := Nat.pair 3 0
def lc (r : ℕ) := encode ([(r,nc)] : Lin)
def lv (i : ℕ) := encode ([(2,nv i)] : Lin)
def lp (i : ℕ) := encode ([(2,np i)] : Lin)
def lm (r i : ℕ) := encode ([(r,nv i)] : Lin)
def ls (i j : ℕ) := encode ([(2,nv i),(2,nv j)] : Lin)
def un (k v : ℕ) := Nat.pair k v
def bin (k a b : ℕ) := Nat.pair k (Nat.pair a b)
def FalseC : ℕ := Nat.pair 4 0
def eqC := bin 1
def ltC := bin 2
def dvdC := bin 3
def notC := un 5
def andC := bin 6
def orC := bin 7
def exC := un 8
theorem un_PR : Primrec₂ un := Primrec₂.natPair
theorem tag_PR (k : ℕ) : Primrec (un k) :=
 un_PR.comp (Primrec.const k) Primrec.id
theorem bin_PR (k : ℕ) : Primrec₂ (bin k) :=
 (tag_PR k).comp₂ Primrec₂.natPair
private theorem singleton_PR {f : α→(ℕ×ℕ)} [Primcodable α] (h : Primrec f) :
   Primrec (fun a => encode ([f a] : Lin)) :=
 Primrec.encode.comp (Primrec.list_cons.comp h (Primrec.const []))
theorem lc_PR : Primrec lc := singleton_PR (Primrec.id.pair (Primrec.const nc))
theorem lv_PR : Primrec lv := singleton_PR ((Primrec.const 2).pair (tag_PR 1))
theorem lp_PR : Primrec lp := singleton_PR ((Primrec.const 2).pair (tag_PR 2))
theorem lm_PR : Primrec₂ lm :=
 (singleton_PR (Primrec.fst.pair ((tag_PR 1).comp Primrec.snd))).to₂
theorem ls_PR : Primrec₂ ls := by
 change Primrec (fun q : ℕ×ℕ => ls q.1 q.2)
 exact Primrec.encode.comp (Primrec.list_cons.comp
   ((Primrec.const 2).pair ((tag_PR 1).comp Primrec.fst))
   (Primrec.list_cons.comp ((Primrec.const 2).pair ((tag_PR 1).comp Primrec.snd)) (Primrec.const [])))
@[simp] theorem flat_var_code (i : Fin m) : Flat.lcode (Flat.var i) = lv i.val := rfl
@[simp] theorem flat_scaled_code (c : ℤ) (i : Fin m) :
   Flat.lcode (Flat.scaled c i) = lm (encode c) i.val := rfl
@[simp] theorem flat_cnst_code (c : ℤ) :
   Flat.lcode (Flat.cnst (m:=m) c) = lc (encode c) := rfl
@[simp] theorem flat_absPow_code (i : Fin m) : Flat.lcode (Flat.absPow i) = lp i.val := rfl
@[simp] theorem flat_var_add_code (i j : Fin m) :
   Flat.lcode (Flat.var i++Flat.var j) = ls i.val j.val := rfl
def getGraph (T : GTable) (c d r : ℕ) : ℕ :=
 ((T.getD c []).getD d []).getD r 0
theorem getGraph_PR :
   Primrec (fun q : GTable×ℕ×ℕ×ℕ => getGraph q.1 q.2.1 q.2.2.1 q.2.2.2) := by
 exact (Primrec.list_getD 0).comp
   ((Primrec.list_getD ([] : List ℕ)).comp
     ((Primrec.list_getD ([] : List (List ℕ))).comp Primrec.fst (Primrec.fst.comp Primrec.snd))
     (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
   (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
def nonnegativeC (d : ℕ) := notC (ltC (lv d) (lc 0))
private theorem nonnegativeC_PR : Primrec nonnegativeC :=
 (tag_PR 5).comp ((bin_PR 2).comp lv_PR (Primrec.const (lc 0)))
def gstep (k d r c : ℕ) (T : GTable) : ℕ :=
 let q := Nat.unpair c
 let b := Nat.unpair q.2
 let e := Nat.unpair b.2
 let G := fun i j z => getGraph T i j z
 if q.1=1 then eqC (lv r) (lc q.2)
 else if q.1=2 then eqC (lv r) (if q.2<k then lv q.2 else lc 0)
 else if q.1=3 then exC (exC (andC (G b.1 (d+2) d)
   (andC (G b.2 (d+2) (d+1)) (eqC (lv r) (ls d (d+1))))))
 else if q.1=4 then exC (andC (G b.2 (d+1) d) (eqC (lv r) (lm b.1 d)))
 else if q.1=5 then exC (andC (G q.2 (d+1) d)
   (orC (andC (nonnegativeC d) (eqC (lv r) (lp d)))
     (andC (ltC (lv d) (lc 0)) (eqC (lv r) (lc 2)))))
 else if q.1=6 then exC (andC (G b.1 (d+1) d)
   (orC (andC (nonnegativeC d) (G e.1 (d+1) r))
     (andC (ltC (lv d) (lc 0)) (G e.2 (d+1) r))))
 else FalseC
theorem gstep_PR :
   Primrec (fun z : ℕ×ℕ×ℕ×ℕ×GTable => gstep z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
 let X := ℕ×ℕ×ℕ×ℕ×GTable
 have k : Primrec (fun z : X => z.1) := Primrec.fst
 have d : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have r : Primrec (fun z : X => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have c : Primrec (fun z : X => z.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have T : Primrec (fun z : X => z.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
 have q := Primrec.unpair.comp c
 have t := Primrec.fst.comp q
 have u := Primrec.snd.comp q
 have b := Primrec.unpair.comp u
 have b₁ := Primrec.fst.comp b
 have b₂ := Primrec.snd.comp b
 have e := Primrec.unpair.comp b₂
 have e₁ := Primrec.fst.comp e
 have e₂ := Primrec.snd.comp e
 have d₁ := Primrec.succ.comp d
 have d₂ := Primrec.succ.comp d₁
 have litR := lv_PR.comp r
 have A := bin_PR 6
 have O := bin_PR 7
 have E := bin_PR 1
 have L := bin_PR 2
 have S := tag_PR 8
 have zero : Primrec (fun _ : X => lc 0) := Primrec.const _
 have nonneg := nonnegativeC_PR.comp d
 have neg := L.comp (lv_PR.comp d) zero
 have get {i j z : X→ℕ} (hi : Primrec i) (hj : Primrec j) (hz : Primrec z) :
     Primrec (fun a => getGraph a.2.2.2.2 (i a) (j a) (z a)) :=
   getGraph_PR.comp (T.pair (hi.pair (hj.pair hz)))
 have tagQ (i : ℕ) : PrimrecPred (fun a : X => (Nat.unpair a.2.2.2.1).1=i) :=
   Primrec.eq.comp t (Primrec.const i)
 exact Primrec.ite (tagQ 1) (E.comp litR (lc_PR.comp u)) <|
   Primrec.ite (tagQ 2) (E.comp litR (Primrec.ite (Primrec.nat_lt.comp u k) (lv_PR.comp u) zero)) <|
   Primrec.ite (tagQ 3) (S.comp (S.comp (A.comp (get b₁ d₂ d)
     (A.comp (get b₂ d₂ d₁) (E.comp litR (ls_PR.comp d d₁)))))) <|
   Primrec.ite (tagQ 4) (S.comp (A.comp (get b₂ d₁ d) (E.comp litR (lm_PR.comp b₁ d)))) <|
   Primrec.ite (tagQ 5) (S.comp (A.comp (get u d₁ d)
     (O.comp (A.comp nonneg (E.comp litR (lp_PR.comp d)))
       (A.comp neg (E.comp litR (Primrec.const (lc 2))))))) <|
   Primrec.ite (tagQ 6) (S.comp (A.comp (get b₁ d₁ d)
     (O.comp (A.comp nonneg (get e₁ d₁ r)) (A.comp neg (get e₂ d₁ r))))) (Primrec.const FalseC)
def graphRow (a : ℕ×ℕ) (w : ℕ×ℕ×GTable) : List ℕ :=
 (List.range (a.2+1)).map (fun r => gstep a.1 w.1 r w.2.1 w.2.2)
theorem graphRow_PR : Primrec₂ graphRow := by
 let X := ((ℕ×ℕ)×(ℕ×ℕ×GTable))×ℕ
 have fixed : Primrec (fun z : X => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
 have args : Primrec (fun z : X => z.1.2) := Primrec.snd.comp Primrec.fst
 have phase : Primrec (fun z : X => gstep z.1.1.1 z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2) :=
   gstep_PR.comp (fixed.pair ((Primrec.fst.comp args).pair (Primrec.snd.pair (Primrec.snd.comp args))))
 have bound : Primrec (fun z : (ℕ×ℕ)×(ℕ×ℕ×GTable) => z.1.2+1) :=
   Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
 exact (Primrec.list_map (Primrec.list_range.comp bound) phase.to₂).to₂
def graphIn (k B d r c : ℕ) : ℕ :=
 (boundedValue graphRow (k,B) B [] d c).getD r 0
def graphCode (k d r c : ℕ) : ℕ :=
 graphIn k (d+2*c) d r c
set_option maxHeartbeats 3000000 in
theorem graphCode_PR : Primrec (fun z : ℕ×ℕ×ℕ×ℕ => graphCode z.1 z.2.1 z.2.2.1 z.2.2.2) := by
 let X := ℕ×ℕ×ℕ×ℕ
 have k : Primrec (fun z : X => z.1) := Primrec.fst
 have d : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have r : Primrec (fun z : X => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have c : Primrec (fun z : X => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 have B := Primrec.nat_add.comp d (Primrec.nat_double.comp c)
 have args := ((k.pair B).pair B).pair (d.pair c)
 have tab := (boundedValue_primrec graphRow_PR []).comp args
 exact (Primrec.list_getD 0).comp tab r
theorem graphIn_eq {k B d r c : ℕ} (hd : d≤B) (hr : r≤B) :
   graphIn k B d r c = gstep k d r c (table (rowStep graphRow) ((k,B),B) c) := by
 rw [graphIn,boundedValue_eq hd]
 unfold graphRow
 rw [List.getD_eq_getElem _ _ (by simp; omega)]
 simp
theorem child_eq {k B d r c i : ℕ} (hi : i<c) :
   getGraph (table (rowStep graphRow) ((k,B),B) c) i d r = graphIn k B d r i := by
 simp only [getGraph,graphIn,boundedLookup graphRow (k,B) B [] hi]
end RadixRaw.FlatCode
end
section
namespace RadixRaw.FlatCode
open RadixElim RadixCodeFold Encodable OMA.S_mo_106551
def SourceSlots (k : ℕ) (σ : ℕ→Option (Fin d)) : Prop :=
 ∀ i, (σ i).map Fin.val = if i < k then some i else none
theorem weak_slots {σ : ℕ→Option (Fin d)} (hσ : SourceSlots k σ) :
   SourceSlots k (Flat.weak σ) := by
 intro i
 have H := hσ i
 cases hs : σ i <;> simpa [Flat.weak,hs] using H
theorem lookup_slots (m : ℕ) : SourceSlots m (Flat.lookup m) := by
 intro i
 unfold Flat.lookup
 split <;> rfl
private theorem frame_child {k B c d : ℕ} (t : ITerm) (σ : ℕ→Option (Fin d)) (i : Fin d)
   (hi : t.code<c)
   (ih : graphIn k B d i.val t.code = (Flat.graph t σ i).code) :
   getGraph (table (rowStep graphRow) ((k,B),B) c) t.code d i.val = (Flat.graph t σ i).code :=
 child_eq hi |>.trans ih
private theorem child_un (n x : ℕ) (hn : 0<n) : x < Nat.pair n x := right_lt_pair_of_pos _ _ hn
private theorem child_l (n x y : ℕ) (hn : 0<n) : x < Nat.pair n (Nat.pair x y) :=
 (Nat.left_le_pair _ _).trans_lt (child_un _ _ hn)
private theorem child_r (n x y : ℕ) (hn : 0<n) : y < Nat.pair n (Nat.pair x y) :=
 (Nat.right_le_pair _ _).trans_lt (child_un _ _ hn)
theorem graphIn_correct (t : ITerm) {k B d : ℕ} (σ : ℕ→Option (Fin d)) (hσ : SourceSlots k σ)
   (r : Fin d) (hB : d+2*t.code≤B) :
   graphIn k B d r.val t.code = (Flat.graph t σ r).code := by
 have hd : d ≤ B := by omega
 have hr : r.val ≤ B := r.isLt.le.trans hd
 induction t generalizing d with
 | literal c =>
   rw [graphIn_eq hd hr]
   simp [gstep,RadixCompiler.Term.code,Flat.graph,Flat.Form.code,eqC,bin]
 | var i =>
   rw [graphIn_eq hd hr]
   have hh := hσ i
   by_cases hi : i < k
   · have ht : (σ i).map Fin.val=some i := by simpa [hi] using hh
     cases hs : σ i with
     | none => simp [hs] at ht
     | some j =>
       have hj : j.val=i := by simpa [hs] using ht
       simp [gstep,RadixCompiler.Term.code,Flat.graph,Flat.Form.code,eqC,bin,hs,hi,hj]
   · have ht : (σ i).map Fin.val=none := by simpa [hi] using hh
     cases hs : σ i with
     | none => simp [gstep,RadixCompiler.Term.code,Flat.graph,Flat.Form.code,eqC,bin,hs,hi] <;> rfl
     | some j => simp [hs] at ht
 | add a b iha ihb =>
   let c := (RadixCompiler.Term.add a b).code
   have ha : a.code<c := child_l 3 a.code b.code (by decide)
   have hb : b.code<c := child_r 3 a.code b.code (by decide)
   have hBd : d+2*c≤B := hB
   let ss := Flat.weak (Flat.weak σ)
   have hs : SourceSlots k ss := weak_slots (weak_slots hσ)
   have A := frame_child a ss (Fin.last d).castSucc ha
     (iha ss hs (Fin.last d).castSucc (by omega) (by omega) (by omega))
   have D := frame_child b ss (Fin.last (d+1)) hb
     (ihb ss hs (Fin.last (d+1)) (by omega) (by omega) (by omega))
   rw [graphIn_eq hd hr]
   simp only [gstep,RadixCompiler.Term.code,Nat.unpair_pair,
     show ¬(3:ℕ)=1 by decide,show ¬(3:ℕ)=2 by decide,if_false,if_true]
   change exC (exC (andC (getGraph (table (rowStep graphRow) ((k,B),B) c) a.code (d+2) d)
     (andC (getGraph (table (rowStep graphRow) ((k,B),B) c) b.code (d+2) (d+1))
       (eqC (lv r.val) (ls d (d+1)))))) = _
   simp only [Fin.val_last,Fin.val_castSucc,Nat.add_assoc] at A D
   rw [A,D]
   simp [Flat.graph,Flat.Form.code,exC,andC,eqC,bin,un,ss]
 | scale q a ih =>
   let c := (RadixCompiler.Term.scale q a).code
   have ha : a.code<c := child_r 4 (encode q) a.code (by decide)
   have hBd : d+2*c≤B := hB
   have A := frame_child a (Flat.weak σ) (Fin.last d) ha
     (ih (Flat.weak σ) (weak_slots hσ) (Fin.last d) (by omega) (by omega) (by omega))
   rw [graphIn_eq hd hr]
   simp only [gstep,RadixCompiler.Term.code,Nat.unpair_pair,
     show ¬(4:ℕ)=1 by decide,show ¬(4:ℕ)=2 by decide,show ¬(4:ℕ)=3 by decide,if_false,if_true]
   change exC (andC (getGraph (table (rowStep graphRow) ((k,B),B) c) a.code (d+1) d)
     (eqC (lv r.val) (lm (encode q) d))) = _
   simp only [Fin.val_last,Fin.val_castSucc] at A
   rw [A]
   simp [Flat.graph,Flat.Form.code,exC,andC,eqC,bin,un]
 | power a ih =>
   let c := (RadixCompiler.Term.power a).code
   have ha : a.code<c := child_un 5 a.code (by decide)
   have hBd : d+2*c≤B := hB
   have A := frame_child a (Flat.weak σ) (Fin.last d) ha
     (ih (Flat.weak σ) (weak_slots hσ) (Fin.last d) (by omega) (by omega) (by omega))
   rw [graphIn_eq hd hr]
   simp only [gstep,RadixCompiler.Term.code,Nat.unpair_pair,
     show ¬(5:ℕ)=1 by decide,show ¬(5:ℕ)=2 by decide,show ¬(5:ℕ)=3 by decide,
     show ¬(5:ℕ)=4 by decide,if_false,if_true]
   change exC (andC (getGraph (table (rowStep graphRow) ((k,B),B) c) a.code (d+1) d)
     (orC (andC (nonnegativeC d) (eqC (lv r.val) (lp d)))
       (andC (ltC (lv d) (lc 0)) (eqC (lv r.val) (lc 2))))) = _
   simp only [Fin.val_last,Fin.val_castSucc] at A
   rw [A]
   simp [Flat.graph,Flat.Form.code,Flat.nonnegative,nonnegativeC,exC,andC,eqC,ltC,notC,orC,bin,un] <;> constructor <;> rfl
 | ifNonnegative a b e iha ihb ihe =>
   let c := (RadixCompiler.Term.ifNonnegative a b e).code
   have ha : a.code<c := child_l 6 a.code (Nat.pair b.code e.code) (by decide)
   have hd' : Nat.pair b.code e.code < c := child_r 6 _ _ (by decide)
   have hb : b.code<c := (Nat.left_le_pair _ _).trans_lt hd'
   have he : e.code<c := (Nat.right_le_pair _ _).trans_lt hd'
   have hBd : d+2*c≤B := hB
   have A := frame_child a (Flat.weak σ) (Fin.last d) ha
     (iha (Flat.weak σ) (weak_slots hσ) (Fin.last d) (by omega) (by omega) (by omega))
   have B' := frame_child b (Flat.weak σ) r.castSucc hb
     (ihb (Flat.weak σ) (weak_slots hσ) r.castSucc (by omega) (by omega) (by omega))
   have E := frame_child e (Flat.weak σ) r.castSucc he
     (ihe (Flat.weak σ) (weak_slots hσ) r.castSucc (by omega) (by omega) (by omega))
   rw [graphIn_eq hd hr]
   simp only [gstep,RadixCompiler.Term.code,Nat.unpair_pair,
     show ¬(6:ℕ)=1 by decide,show ¬(6:ℕ)=2 by decide,show ¬(6:ℕ)=3 by decide,
     show ¬(6:ℕ)=4 by decide,show ¬(6:ℕ)=5 by decide,if_false,if_true]
   change exC (andC (getGraph (table (rowStep graphRow) ((k,B),B) c) a.code (d+1) d)
     (orC (andC (nonnegativeC d) (getGraph (table (rowStep graphRow) ((k,B),B) c) b.code (d+1) r.val))
       (andC (ltC (lv d) (lc 0)) (getGraph (table (rowStep graphRow) ((k,B),B) c) e.code (d+1) r.val)))) = _
   simp only [Fin.val_last,Fin.val_castSucc] at A B' E
   rw [A,B',E]
   simp [Flat.graph,Flat.Form.code,Flat.nonnegative,nonnegativeC,exC,andC,eqC,ltC,notC,orC,bin,un] <;> rfl
theorem graphCode_correct (t : ITerm) (σ : ℕ→Option (Fin d)) (hσ : SourceSlots k σ)
   (i : Fin d) : graphCode k d i.val t.code = (Flat.graph t σ i).code :=
 graphIn_correct t σ hσ i le_rfl
end RadixRaw.FlatCode
end
section
namespace RadixRaw.FlatCode
open RadixElim RadixCodeFold OMA.S_mo_106551
def relPairC (m t a b : ℕ) : ℕ :=
 exC (exC (andC (graphCode m (m+2) m a)
   (andC (graphCode m (m+2) (m+1) b) (bin t (lv m) (lv (m+1))))))
def relDvdC (m d a : ℕ) : ℕ :=
 exC (andC (graphCode m (m+1) m a) (dvdC d (lv m)))
def testStep (m : ℕ) (q : ℕ×List ℕ) : ℕ :=
 let (k,a) := Nat.unpair q.1
 let b := Nat.unpair a
 if k=2 then relPairC m 1 b.1 b.2
 else if k=3 then relPairC m 2 b.1 b.2
 else if k=4 then relDvdC m b.1 b.2
 else if k=5 then andC (q.2.getD b.1 0) (q.2.getD b.2 0)
 else if k=6 then orC (q.2.getD b.1 0) (q.2.getD b.2 0)
 else FalseC
def testCode : ℕ→ℕ→ℕ := value testStep
set_option maxHeartbeats 3000000 in
theorem relPairC_PR :
   Primrec (fun z : ℕ×ℕ×ℕ×ℕ => relPairC z.1 z.2.1 z.2.2.1 z.2.2.2) := by
 let X := ℕ×ℕ×ℕ×ℕ
 have m : Primrec (fun z : X => z.1) := Primrec.fst
 have t : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have a : Primrec (fun z : X => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have b : Primrec (fun z : X => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 have m₁ := Primrec.succ.comp m
 have m₂ := Primrec.succ.comp m₁
 have ga := graphCode_PR.comp (m.pair (m₂.pair (m.pair a)))
 have gb := graphCode_PR.comp (m.pair (m₂.pair (m₁.pair b)))
 have other := Primrec₂.natPair.comp t (Primrec₂.natPair.comp (lv_PR.comp m) (lv_PR.comp m₁))
 exact (tag_PR 8).comp ((tag_PR 8).comp ((bin_PR 6).comp ga ((bin_PR 6).comp gb other)))
set_option maxHeartbeats 3000000 in
theorem relDvdC_PR :
   Primrec (fun z : ℕ×ℕ×ℕ => relDvdC z.1 z.2.1 z.2.2) := by
 let X := ℕ×ℕ×ℕ
 have m : Primrec (fun z : X => z.1) := Primrec.fst
 have d : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have a : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
 have G := graphCode_PR.comp (m.pair ((Primrec.succ.comp m).pair (m.pair a)))
 exact (tag_PR 8).comp ((bin_PR 6).comp G ((bin_PR 3).comp d (lv_PR.comp m)))
set_option maxHeartbeats 3000000 in
theorem testCode_PR : Primrec₂ testCode := by
 let X := ℕ×ℕ×List ℕ
 have m : Primrec (fun z : X => z.1) := Primrec.fst
 have c : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have T : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
 have q := Primrec.unpair.comp c
 have t := Primrec.fst.comp q
 have u := Primrec.snd.comp q
 have b := Primrec.unpair.comp u
 have x := Primrec.fst.comp b
 have y := Primrec.snd.comp b
 have g₁ := (Primrec.list_getD 0).comp T x
 have g₂ := (Primrec.list_getD 0).comp T y
 have test (i : ℕ) : PrimrecPred (fun z : X => (Nat.unpair z.2.1).1=i) :=
   Primrec.eq.comp t (Primrec.const i)
 have step : Primrec₂ testStep :=
   (Primrec.ite (test 2) (relPairC_PR.comp (m.pair ((Primrec.const 1).pair (x.pair y))))
     (Primrec.ite (test 3) (relPairC_PR.comp (m.pair ((Primrec.const 2).pair (x.pair y))))
     (Primrec.ite (test 4) (relDvdC_PR.comp (m.pair (x.pair y)))
     (Primrec.ite (test 5) ((bin_PR 6).comp g₁ g₂)
     (Primrec.ite (test 6) ((bin_PR 7).comp g₁ g₂) (Primrec.const FalseC)))))).to₂
 exact value_primrec step
private theorem same_pair (m : ℕ) (a b : ITerm) :
   (relPairC m 1 a.code b.code = (Flat.test (.eq a b) (Flat.lookup m)).code) ∧
   (relPairC m 2 a.code b.code = (Flat.test (.lt a b) (Flat.lookup m)).code) := by
 let s := Flat.weak (Flat.weak (Flat.lookup m))
 have hs : SourceSlots m s := weak_slots (weak_slots (lookup_slots m))
 have ha := graphCode_correct a s hs (Fin.last m).castSucc
 have hb := graphCode_correct b s hs (Fin.last (m+1))
 unfold relPairC
 simp only [Fin.val_castSucc,Fin.val_last] at ha hb
 rw [ha,hb]
 exact ⟨rfl,rfl⟩
private theorem same_dvd (m d : ℕ) (a : ITerm) :
   relDvdC m d a.code = (Flat.test (.dvd d a) (Flat.lookup m)).code := by
 have ha := graphCode_correct a (Flat.weak (Flat.lookup m)) (weak_slots (lookup_slots m)) (Fin.last m)
 unfold relDvdC
 simp only [Fin.val_last] at ha
 rw [ha] <;> rfl
private theorem children (t a b : ℕ) (ht : 0<t) :
   a < Nat.pair t (Nat.pair a b) ∧ b < Nat.pair t (Nat.pair a b) :=
 ⟨(Nat.left_le_pair _ _).trans_lt (right_lt_pair_of_pos t _ ht),
   (Nat.right_le_pair _ _).trans_lt (right_lt_pair_of_pos t _ ht)⟩
theorem testCode_correct (m : ℕ) (A : ITest) :
   testCode m A.code = (Flat.test A (Flat.lookup m)).code := by
 induction A with
 | never => simp [testCode,value,testStep,RadixCompiler.Test.code,Flat.test,Flat.Form.code,FalseC]
 | eq a b => simpa [testCode,value,testStep,RadixCompiler.Test.code] using (same_pair m a b).1
 | lt a b => simpa [testCode,value,testStep,RadixCompiler.Test.code] using (same_pair m a b).2
 | dvd d a => simpa [testCode,value,testStep,RadixCompiler.Test.code] using same_dvd m d a
 | and A B ia ib =>
   let c := (RadixCompiler.Test.and A B).code
   have hs : testCode m c =
       andC ((table testStep m c).getD A.code 0) ((table testStep m c).getD B.code 0) := by
     simp [testCode,value,testStep,RadixCompiler.Test.code,c]
   have hc : A.code<c ∧ B.code<c := children 5 A.code B.code (by decide)
   change testCode m c = _
   rw [hs,lookup testStep m 0 hc.1,lookup testStep m 0 hc.2]
   change andC (testCode m A.code) (testCode m B.code) = _
   rw [ia,ib] <;> rfl
 | or A B ia ib =>
   let c := (RadixCompiler.Test.or A B).code
   have hs : testCode m c =
       orC ((table testStep m c).getD A.code 0) ((table testStep m c).getD B.code 0) := by
     simp [testCode,value,testStep,RadixCompiler.Test.code,c]
   have hc : A.code<c ∧ B.code<c := children 6 A.code B.code (by decide)
   change testCode m c = _
   rw [hs,lookup testStep m 0 hc.1,lookup testStep m 0 hc.2]
   change orC (testCode m A.code) (testCode m B.code) = _
   rw [ia,ib] <;> rfl
def fstep (_ : ℕ) (w : ℕ×ℕ×Rows ℕ) : ℕ :=
 let m := w.1
 let (t,a) := Nat.unpair w.2.1
 let b := Nat.unpair a
 let get := fun c n => (w.2.2.getD c []).getD n 0
 if t=1 then testCode m a
 else if t=2 then notC (get a m)
 else if t=3 then andC (get b.1 m) (get b.2 m)
 else if t=4 then orC (get b.1 m) (get b.2 m)
 else if t=5 then exC (get a (m+1))
 else FalseC
theorem fstep_PR : Primrec₂ fstep := by
 let X := ℕ×ℕ×Rows ℕ
 have m : Primrec (fun z : X => z.1) := Primrec.fst
 have c : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have tab : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
 have q := Primrec.unpair.comp c
 have t := Primrec.fst.comp q
 have a := Primrec.snd.comp q
 have b := Primrec.unpair.comp a
 have get {i n : X→ℕ} (hi : Primrec i) (hn : Primrec n) :
     Primrec (fun z : X => (z.2.2.getD (i z) []).getD (n z) 0) :=
   (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp tab hi) hn
 have test (i : ℕ) : PrimrecPred (fun z : X => (Nat.unpair z.2.1).1=i) :=
   Primrec.eq.comp t (Primrec.const i)
 have H : Primrec (fstep 0) :=
   Primrec.ite (test 1) (testCode_PR.comp m a) <|
   Primrec.ite (test 2) ((tag_PR 5).comp (get a m)) <|
   Primrec.ite (test 3) ((bin_PR 6).comp (get (Primrec.fst.comp b) m) (get (Primrec.snd.comp b) m)) <|
   Primrec.ite (test 4) ((bin_PR 7).comp (get (Primrec.fst.comp b) m) (get (Primrec.snd.comp b) m)) <|
   Primrec.ite (test 5) ((tag_PR 8).comp (get a (Primrec.succ.comp m))) (Primrec.const FalseC)
 exact (H.comp Primrec.snd).to₂
def flattenCode (m c : ℕ) : ℕ :=
 boundedValue fstep 0 (m+c) 0 m c
theorem flattenCode_PR : Primrec₂ flattenCode :=
 ((boundedValue_primrec fstep_PR 0).comp
   (((Primrec.const (0:ℕ)).pair Primrec.nat_add).pair Primrec.id)).to₂
theorem flattenCode_correct (F : IntFormula m) :
   flattenCode m F.code = (Flat.flatten F).code := by
 suffices H : ∀ B, m+F.code≤B → boundedValue fstep 0 B 0 m F.code = (Flat.flatten F).code from H _ le_rfl
 induction F with
 | atom A =>
   intro B h
   rw [boundedValue_eq (by omega)]
   simp [fstep,IntFormula.code,Flat.flatten,testCode_correct]
 | neg F ih =>
   intro B h
   let c := (IntFormula.neg F).code
   have hc : F.code<c := right_lt_pair_of_pos 2 _ (by decide)
   have h' : _+c≤B := h
   rw [boundedValue_eq (by omega)]
   simp only [fstep,IntFormula.code,Nat.unpair_pair,show ¬(2:ℕ)=1 by decide,if_false, if_true]
   change notC (((table (rowStep fstep) (0,B) c).getD F.code []).getD _ 0) = _
   rw [boundedLookup fstep 0 B 0 hc,ih B (by omega)]
   simp [Flat.flatten,Flat.Form.code,notC,un]
 | conj F G ihF ihG =>
   intro B h
   let c := (IntFormula.conj F G).code
   have hc : F.code<c ∧ G.code<c := children 3 F.code G.code (by decide)
   have h' : _+c≤B := h
   rw [boundedValue_eq (by omega)]
   simp only [fstep,IntFormula.code,Nat.unpair_pair,show ¬(3:ℕ)=1 by decide,show ¬(3:ℕ)=2 by decide,if_false, if_true]
   change andC (((table (rowStep fstep) (0,B) c).getD F.code []).getD _ 0)
     (((table (rowStep fstep) (0,B) c).getD G.code []).getD _ 0) = _
   rw [boundedLookup fstep 0 B 0 hc.1,boundedLookup fstep 0 B 0 hc.2,ihF B (by omega),ihG B (by omega)]
   simp [Flat.flatten,Flat.Form.code,andC,bin]
 | disj F G ihF ihG =>
   intro B h
   let c := (IntFormula.disj F G).code
   have hc : F.code<c ∧ G.code<c := children 4 F.code G.code (by decide)
   have h' : _+c≤B := h
   rw [boundedValue_eq (by omega)]
   simp only [fstep,IntFormula.code,Nat.unpair_pair,show ¬(4:ℕ)=1 by decide,show ¬(4:ℕ)=2 by decide,
     show ¬(4:ℕ)=3 by decide,if_false,if_true]
   change orC (((table (rowStep fstep) (0,B) c).getD F.code []).getD _ 0)
     (((table (rowStep fstep) (0,B) c).getD G.code []).getD _ 0) = _
   rw [boundedLookup fstep 0 B 0 hc.1,boundedLookup fstep 0 B 0 hc.2,ihF B (by omega),ihG B (by omega)]
   simp [Flat.flatten,Flat.Form.code,orC,bin]
 | some F ih =>
   intro B h
   let c := (IntFormula.some F).code
   have hc : F.code<c := right_lt_pair_of_pos 5 _ (by decide)
   have h' : _+c≤B := h
   rw [boundedValue_eq (by omega)]
   simp only [fstep,IntFormula.code,Nat.unpair_pair,show ¬(5:ℕ)=1 by decide,show ¬(5:ℕ)=2 by decide,
     show ¬(5:ℕ)=3 by decide,show ¬(5:ℕ)=4 by decide,if_false,if_true]
   change exC (((table (rowStep fstep) (0,B) c).getD F.code []).getD _ 0) = _
   rw [boundedLookup fstep 0 B 0 hc,ih B (by omega)]
   simp [Flat.flatten,Flat.Form.code,exC,un]
end RadixRaw.FlatCode
end
section
namespace RadixRaw.FlatCode
open RadixElim RadixCodeFold Encodable OMA.S_mo_106551
set_option maxHeartbeats 700000 in
def flip (c : ℕ) : ℕ := if c%2=1 then c+1 else c-1
set_option maxHeartbeats 700000 in
theorem flip_PR : Primrec flip :=
 Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
   (Primrec.succ.comp Primrec.id) (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
set_option maxHeartbeats 700000 in
@[simp] theorem flip_code (a : ℤ) : flip (encode a) = encode (-a) := by
 cases a with
 | ofNat n =>
   by_cases hn : n=0
   · subst n; rfl
   · have hn' : -(Int.ofNat n) = Int.negSucc (n-1) := by
       change -((n:ℕ):ℤ) = Int.negSucc (n-1)
       omega
     rw [hn']
     change flip (2*n) = 2*(n-1)+1
     unfold flip
     split <;> omega
 | negSucc n =>
   change flip (2*n+1) = 2*(n+1)
   unfold flip
   split <;> omega
set_option maxHeartbeats 700000 in
theorem pow2_PR : Primrec (fun i : ℕ => 2^i) :=
 (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.id
set_option maxHeartbeats 700000 in
theorem bit_PR : Primrec₂ Nat.testBit := by
 have H : Primrec₂ (fun s i : ℕ => decide ((s/2^i)%2=1)) :=
   ((Primrec.eq.comp (Primrec.nat_mod.comp
     (Primrec.nat_div.comp Primrec.fst (pow2_PR.comp Primrec.snd)) (Primrec.const 2))
     (Primrec.const 1)).decide).to₂
 exact H.of_eq (fun s i => (Nat.testBit_eq_decide_div_mod_eq (x:=s) (i:=i)).symm)
set_option maxHeartbeats 700000 in
def signLeaf (s : ℕ) (c : ℕ×ℕ) : ℕ×ℕ :=
 let a := Nat.unpair c.2
 (if a.1=1 ∧ s.testBit a.2=false then flip c.1 else c.1,c.2)
set_option maxHeartbeats 700000 in
theorem signLeaf_PR : Primrec₂ signLeaf := by
 let X := ℕ×ℕ×ℕ
 have s : Primrec (fun z : X => z.1) := Primrec.fst
 have c : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have x : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
 have a := Primrec.unpair.comp x
 have cv := Primrec.eq.comp (Primrec.fst.comp a) (Primrec.const (1:ℕ))
 have sg := Primrec.eq.comp (bit_PR.comp s (Primrec.snd.comp a)) (Primrec.const false)
 exact ((Primrec.ite (cv.and sg) (flip_PR.comp c) c).pair x).to₂
set_option maxHeartbeats 700000 in
def signLin (s l : ℕ) : ℕ :=
 encode (((decode (α:=Lin) l).getD []).map (signLeaf s))
set_option maxHeartbeats 700000 in
theorem signLin_PR : Primrec₂ signLin :=
 (Primrec.encode.comp (Primrec.list_map
   (Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const []))
   ((signLeaf_PR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂))).to₂
set_option maxHeartbeats 700000 in
def Fits (s : ℕ) (σ : Fin m→Bool) : Prop :=
 s < 2^m ∧ ∀ i, s.testBit i.val = σ i
set_option maxHeartbeats 700000 in
theorem Fits.last_false {σ : Fin m→Bool} {s : ℕ} (h : Fits s σ) :
   Fits s (Fin.snoc σ false) := by
 constructor
 · rw [pow_succ]
   have hs := h.1
   have hpos := Nat.two_pow_pos m
   omega
 · intro i
   refine Fin.lastCases ?_ (fun j => ?_) i
   · simp [Nat.testBit_lt_two_pow h.1]
   · simpa using h.2 j
set_option maxHeartbeats 700000 in
theorem Fits.last_true {σ : Fin m→Bool} {s : ℕ} (h : Fits s σ) :
   Fits (s+2^m) (Fin.snoc σ true) := by
 constructor
 · rw [pow_succ]
   have hs := h.1
   omega
 · intro i
   refine Fin.lastCases ?_ (fun j => ?_) i
   · rw [Fin.val_last,Fin.snoc_last,add_comm]
     simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h.1]
   · rw [Fin.val_castSucc,Fin.snoc_castSucc,add_comm]
     rw [Nat.testBit_two_pow_add_gt j.isLt]
     exact h.2 j
set_option maxHeartbeats 700000 in
theorem signLin_correct (A : Flat.LTerm m) (σ : Fin m→Bool) {s : ℕ} (h : Fits s σ) :
   signLin s (Flat.lcode A) = Flat.lcode (Flat.assignSigns σ A) := by
 simp only [signLin,Flat.lcode,encodek,Option.getD_some,Flat.assignSigns,List.map_map]
 congr 1
 apply List.map_congr_left
 rintro ⟨c,a⟩ _
 cases a with
 | v i =>
   cases hi : σ i <;> simp [signLeaf,Flat.Symbol.code,h.2 i,hi]
 | powAbs i => simp [signLeaf,Flat.Symbol.code]
 | one => simp [signLeaf,Flat.Symbol.code]
set_option maxHeartbeats 700000 in
def nstep (m s c : ℕ) (T : GTable) : ℕ :=
 let (t,a) := Nat.unpair c
 let u := Nat.unpair a
 let G := fun c n s => getGraph T c n s
 if t=1 then eqC (signLin s u.1) (signLin s u.2)
 else if t=2 then ltC (signLin s u.1) (signLin s u.2)
 else if t=3 then dvdC u.1 (signLin s u.2)
 else if t=5 then notC (G a m s)
 else if t=6 then andC (G u.1 m s) (G u.2 m s)
 else if t=7 then orC (G u.1 m s) (G u.2 m s)
 else if t=8 then orC (exC (G a (m+1) (s+2^m))) (exC (G a (m+1) s))
 else FalseC
set_option maxHeartbeats 3000000 in
theorem nstep_PR :
   Primrec (fun z : ℕ×ℕ×ℕ×GTable => nstep z.1 z.2.1 z.2.2.1 z.2.2.2) := by
 let X := ℕ×ℕ×ℕ×GTable
 have m : Primrec (fun z : X => z.1) := Primrec.fst
 have s : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have c : Primrec (fun z : X => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
 have T : Primrec (fun z : X => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
 have q := Primrec.unpair.comp c
 have t := Primrec.fst.comp q
 have a := Primrec.snd.comp q
 have u := Primrec.unpair.comp a
 have u₁ := Primrec.fst.comp u
 have u₂ := Primrec.snd.comp u
 have m₁ := Primrec.succ.comp m
 have S := Primrec.nat_add.comp s (pow2_PR.comp m)
 have l := signLin_PR.comp s u₁
 have r := signLin_PR.comp s u₂
 have get {i j z : X→ℕ} (hi : Primrec i) (hj : Primrec j) (hz : Primrec z) :
     Primrec (fun a : X => getGraph a.2.2.2 (i a) (j a) (z a)) :=
   getGraph_PR.comp (T.pair (hi.pair (hj.pair hz)))
 have tagQ (i : ℕ) : PrimrecPred (fun a : X => (Nat.unpair a.2.2.1).1=i) :=
   Primrec.eq.comp t (Primrec.const i)
 exact Primrec.ite (tagQ 1) ((bin_PR 1).comp l r) <|
   Primrec.ite (tagQ 2) ((bin_PR 2).comp l r) <|
   Primrec.ite (tagQ 3) ((bin_PR 3).comp u₁ r) <|
   Primrec.ite (tagQ 5) ((tag_PR 5).comp (get a m s)) <|
   Primrec.ite (tagQ 6) ((bin_PR 6).comp (get u₁ m s) (get u₂ m s)) <|
   Primrec.ite (tagQ 7) ((bin_PR 7).comp (get u₁ m s) (get u₂ m s)) <|
   Primrec.ite (tagQ 8) ((bin_PR 7).comp ((tag_PR 8).comp (get a m₁ S))
     ((tag_PR 8).comp (get a m₁ s))) (Primrec.const FalseC)
set_option maxHeartbeats 700000 in
def naturalRow (B : ℕ) (w : ℕ×ℕ×GTable) : List ℕ :=
 (List.range (2^B)).map (fun s => nstep w.1 s w.2.1 w.2.2)
set_option maxHeartbeats 700000 in
theorem naturalRow_PR : Primrec₂ naturalRow := by
 let X := (ℕ×(ℕ×ℕ×GTable))×ℕ
 have args : Primrec (fun z : X => z.1.2) := Primrec.snd.comp Primrec.fst
 have phase : Primrec (fun z : X => nstep z.1.2.1 z.2 z.1.2.2.1 z.1.2.2.2) :=
   nstep_PR.comp ((Primrec.fst.comp args).pair (Primrec.snd.pair (Primrec.snd.comp args)))
 have b : Primrec (fun z : ℕ×(ℕ×ℕ×GTable) => 2^z.1) := pow2_PR.comp Primrec.fst
 exact (Primrec.list_map (Primrec.list_range.comp b) phase.to₂).to₂
set_option maxHeartbeats 700000 in
def natIn (B m s c : ℕ) : ℕ :=
 (boundedValue naturalRow B B [] m c).getD s 0
set_option maxHeartbeats 700000 in
def naturalizeCode (m s c : ℕ) : ℕ :=
 natIn (m+c) m s c
set_option maxHeartbeats 700000 in
theorem naturalizeCode_PR : Primrec (fun z : ℕ×ℕ×ℕ => naturalizeCode z.1 z.2.1 z.2.2) := by
 let X := ℕ×ℕ×ℕ
 have m : Primrec (fun z : X => z.1) := Primrec.fst
 have s : Primrec (fun z : X => z.2.1) := Primrec.fst.comp Primrec.snd
 have c : Primrec (fun z : X => z.2.2) := Primrec.snd.comp Primrec.snd
 have B := Primrec.nat_add.comp m c
 have args := (B.pair B).pair (m.pair c)
 have rows := (boundedValue_primrec naturalRow_PR []).comp args
 exact (Primrec.list_getD 0).comp rows s
set_option maxHeartbeats 700000 in
theorem natIn_eq {B m s c : ℕ} (hm : m≤B) (hs : s<2^B) :
   natIn B m s c = nstep m s c (table (rowStep naturalRow) (B,B) c) := by
 rw [natIn,boundedValue_eq hm]
 unfold naturalRow
 rw [List.getD_eq_getElem _ _ (by simpa using hs)]
 simp
set_option maxHeartbeats 700000 in
private theorem next_eq {B m s c i : ℕ} (h : i<c) :
   getGraph (table (rowStep naturalRow) (B,B) c) i m s = natIn B m s i := by
 simp only [getGraph,natIn,boundedLookup naturalRow B B [] h]
set_option maxHeartbeats 700000 in
private theorem child_nat (tag a b : ℕ) (hk : 0<tag) :
   a < Nat.pair tag (Nat.pair a b) ∧ b < Nat.pair tag (Nat.pair a b) :=
 ⟨(Nat.left_le_pair _ _).trans_lt (right_lt_pair_of_pos tag _ hk),
   (Nat.right_le_pair _ _).trans_lt (right_lt_pair_of_pos tag _ hk)⟩
set_option maxHeartbeats 700000 in
theorem natIn_correct (F : Flat.Form m) (σ : Fin m→Bool) {B s : ℕ}
   (hs : Fits s σ) (hB : m+F.code≤B) :
   natIn B m s F.code = (Flat.naturalize F σ).code := by
 have hm : m≤B := by omega
 have hb : s<2^B := hs.1.trans_le (Nat.pow_le_pow_right (by decide) hm)
 induction F generalizing s with
 | eq A Q =>
   rw [natIn_eq hm hb]
   simp [nstep,Flat.Form.code,Flat.naturalize,eqC,bin,signLin_correct _ σ hs]
 | lt A Q =>
   rw [natIn_eq hm hb]
   simp [nstep,Flat.Form.code,Flat.naturalize,ltC,bin,signLin_correct _ σ hs]
 | dvd d A =>
   rw [natIn_eq hm hb]
   simp [nstep,Flat.Form.code,Flat.naturalize,dvdC,bin,signLin_correct _ σ hs]
 | falsity => rw [natIn_eq hm hb]; simp [nstep,Flat.Form.code,Flat.naturalize,FalseC]
 | neg F ih =>
   let c := (Flat.Form.neg F).code
   have hf : F.code<c := right_lt_pair_of_pos 5 _ (by decide)
   have hz : _+c≤B := hB
   rw [natIn_eq hm hb]
   simp only [nstep,Flat.Form.code,Nat.unpair_pair,show ¬(5:ℕ)=1 by decide,show ¬(5:ℕ)=2 by decide,
     show ¬(5:ℕ)=3 by decide,if_false,if_true]
   change notC (getGraph (table (rowStep naturalRow) (B,B) c) F.code _ s) = _
   rw [next_eq hf,ih σ hs (by omega) (by omega) (by assumption)]
   simp [Flat.naturalize,Flat.Form.code,notC,un]
 | conj F G ihF ihG =>
   let c := (Flat.Form.conj F G).code
   have hf : F.code<c ∧ G.code<c := child_nat 6 F.code G.code (by decide)
   have hz : _+c≤B := hB
   rw [natIn_eq hm hb]
   simp only [nstep,Flat.Form.code,Nat.unpair_pair,show ¬(6:ℕ)=1 by decide,show ¬(6:ℕ)=2 by decide,
     show ¬(6:ℕ)=3 by decide,show ¬(6:ℕ)=5 by decide,if_false,if_true]
   change andC (getGraph (table (rowStep naturalRow) (B,B) c) F.code _ s)
     (getGraph (table (rowStep naturalRow) (B,B) c) G.code _ s) = _
   rw [next_eq hf.1,next_eq hf.2,ihF σ hs (by omega) (by omega) (by assumption),
     ihG σ hs (by omega) (by omega) (by assumption)]
   simp [Flat.naturalize,Flat.Form.code,andC,bin]
 | disj F G ihF ihG =>
   let c := (Flat.Form.disj F G).code
   have hf : F.code<c ∧ G.code<c := child_nat 7 F.code G.code (by decide)
   have hz : _+c≤B := hB
   rw [natIn_eq hm hb]
   simp only [nstep,Flat.Form.code,Nat.unpair_pair,show ¬(7:ℕ)=1 by decide,show ¬(7:ℕ)=2 by decide,
     show ¬(7:ℕ)=3 by decide,show ¬(7:ℕ)=5 by decide,show ¬(7:ℕ)=6 by decide,if_false,if_true]
   change orC (getGraph (table (rowStep naturalRow) (B,B) c) F.code _ s)
     (getGraph (table (rowStep naturalRow) (B,B) c) G.code _ s) = _
   rw [next_eq hf.1,next_eq hf.2,ihF σ hs (by omega) (by omega) (by assumption),
     ihG σ hs (by omega) (by omega) (by assumption)]
   simp [Flat.naturalize,Flat.Form.code,orC,bin]
 | @some m F ih =>
   let c := (Flat.Form.some F).code
   have hf : F.code<c := right_lt_pair_of_pos 8 _ (by decide)
   have hz : _+c≤B := hB
   have hp := Fits.last_true hs
   have hn := Fits.last_false hs
   rw [natIn_eq hm hb]
   simp only [nstep,Flat.Form.code,Nat.unpair_pair,show ¬(8:ℕ)=1 by decide,show ¬(8:ℕ)=2 by decide,
     show ¬(8:ℕ)=3 by decide,show ¬(8:ℕ)=5 by decide,show ¬(8:ℕ)=6 by decide,
     show ¬(8:ℕ)=7 by decide,if_false,if_true]
   change orC (exC (getGraph (table (rowStep naturalRow) (B,B) c) F.code (m+1) (s+2^m)))
     (exC (getGraph (table (rowStep naturalRow) (B,B) c) F.code (m+1) s)) = _
   rw [next_eq hf,next_eq hf,
     ih _ hp (by omega) (by omega) (hp.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
     ih _ hn (by omega) (by omega) (hn.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
   simp [Flat.naturalize,Flat.Form.code,orC,exC,bin,un]
set_option maxHeartbeats 700000 in
theorem naturalizeCode_correct (F : Flat.Form m) (σ : Fin m→Bool) {s : ℕ} (hs : Fits s σ) :
   naturalizeCode m s F.code = (Flat.naturalize F σ).code :=
 natIn_correct F σ hs le_rfl
set_option maxHeartbeats 700000 in
def integerToNatural (c : ℕ) : ℕ :=
 naturalizeCode 0 0 (flattenCode 0 c)
set_option maxHeartbeats 700000 in
theorem integerToNatural_PR : Primrec integerToNatural := by
 have flat : Primrec (fun c : ℕ => flattenCode 0 c) :=
   flattenCode_PR.comp (Primrec.const (0:ℕ)) Primrec.id
 have args := (Primrec.const (0:ℕ)).pair ((Primrec.const (0:ℕ)).pair flat)
 have pr := naturalizeCode_PR.comp args
 exact pr.of_eq (fun _ => rfl)
set_option maxHeartbeats 700000 in
theorem integerToNatural_correct (F : IntFormula 0) :
   integerToNatural F.code = (Flat.naturalize (Flat.flatten F) Fin.elim0).code := by
 rw [integerToNatural,flattenCode_correct]
 exact naturalizeCode_correct _ Fin.elim0 ⟨by decide,fun i => i.elim0⟩
end RadixRaw.FlatCode
end
section
end
section
namespace LTS.NatFlatAux.ConcreteWire
open RadixElim.Flat OMA.S_mo_106551
def lowerNative (p c : ℕ) : ℕ := RadixRaw.FlatCode.integerToNatural (RadixRaw.compileExact p c)
theorem lowerNative_pr (p : ℕ) (hp : p.Prime) : Primrec (lowerNative p) :=
 RadixRaw.FlatCode.integerToNatural_PR.comp (RadixRaw.compileExact_primrec p hp)
theorem lowerNative_correct (p : ℕ) (F : Formula 0) :
   lowerNative p F.code = (compileNatural p F).code := by
 rw [lowerNative, RadixRaw.compileExact_correct p F, RadixRaw.FlatCode.integerToNatural_correct] <;> rfl
theorem solved_exact_root :
   ∀ p : ℕ, p.Prime → ∃ d : ℕ → Bool, Computable d ∧
     ∀ F : Formula 0, d F.code = true ↔ F.realize p Fin.elim0 :=
 exact_original_with_lower lowerNative lowerNative_pr lowerNative_correct
end LTS.NatFlatAux.ConcreteWire
end
theorem OMA.solution : type_of% @OMA.S_mo_106551.main :=
 LTS.NatFlatAux.ConcreteWire.solved_exact_root
