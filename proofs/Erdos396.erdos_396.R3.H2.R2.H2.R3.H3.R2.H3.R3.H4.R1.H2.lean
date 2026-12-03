import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1

-- Credit: @Aranduil
open Finset
namespace Erdos396Cofactor

/-- Positive base-p positions carrying when the two copies of x and an incoming bit c are added. -/
def carries (p x c : ℕ) : Finset ℕ :=
  (Icc 1 (Nat.log p (2*x+c))).filter (fun j => p^j ≤ 2*(x%p^j)+c)

theorem mem_carries {p x c j : ℕ} (hp : 1<p) :
    j∈carries p x c ↔ 0<j ∧ p^j≤2*(x%p^j)+c := by
  constructor
  · intro mem
    obtain ⟨hl,carry⟩ := Finset.mem_filter.mp mem
    exact ⟨(Finset.mem_Icc.mp hl).1,carry⟩
  · rintro ⟨hj,carry⟩
    have le : p^j≤2*x+c := by have := Nat.mod_le x (p^j); omega
    have pp : 0<p^j := pow_pos (by omega) _
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,(Nat.le_log_iff_pow_le hp (by omega)).mpr le⟩,carry⟩

private lemma scaled_mod {A D u i : ℕ} (da : 0<D) (ia : i<A) :
    (A*u+i)%(A*D)=A*(u%D)+i := by
  have split := Nat.mod_add_div u D
  have eq : A*u+i=(A*(u%D)+i)+(A*D)*(u/D) := by
    calc A*u+i = A*(u%D+D*(u/D))+i := by rw [split]
         _ = _ := by ring
  have less : A*(u%D)+i<A*D := by
    calc A*(u%D)+i < A*(u%D)+A := Nat.add_lt_add_left ia _
         _ = A*((u%D)+1) := by ring
         _ ≤ A*D := Nat.mul_le_mul_left _ (Nat.mod_lt u da)
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt less]

private lemma scaled_test {A D r i : ℕ} (pos : 0<A) :
    A*D≤2*(A*r+i) ↔ D≤2*r+(2*i)/A := by
  rw [show 2*(A*r+i)=2*i+(2*r)*A by ring,Nat.mul_comm A D,← Nat.le_div_iff_mul_le pos,
    Nat.add_mul_div_right _ _ pos,Nat.add_comm ((2*i)/A)]

/-- Peel a full prime power from n-i. Only the units place can carry in the initial block;
all later positions are exactly the carries of the cofactor with the indicated incoming bit. -/
theorem peel {p e u i : ℕ} (hp : 1<p) (ep : 0<e) (ip : i<p) :
    carries p (p^e*u+i) 0 =
      (if p≤2*i then {1} else ∅) ∪ (carries p u (2*i/p^e)).image (fun j => e+j) := by
  classical
  have pp : 0<p := by omega
  have pa : p≤p^e := by simpa using Nat.pow_le_pow_right pp (show 1≤e by omega)
  ext j
  by_cases je : j≤e
  · have no : j∉(carries p u (2*i/p^e)).image (fun d => e+d) := by
      intro hj
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp hj
      have := (mem_carries hp).mp hd
      omega
    simp only [Finset.mem_union,or_iff_left no,mem_carries hp,Nat.add_zero]
    by_cases jp : 0<j
    · have lo : p≤p^j := by simpa using Nat.pow_le_pow_right pp (show 1≤j by omega)
      have div : p^j ∣ p^e*u := dvd_mul_of_dvd_left (pow_dvd_pow p je) u
      have rem : (p^e*u+i)%p^j=i := by
        have h := (Nat.modEq_zero_iff_dvd.mpr div).add_right i
        simpa only [Nat.ModEq,Nat.zero_add,Nat.mod_eq_of_lt (by omega : i<p^j)] using h
      rw [rem]
      by_cases j1 : j=1
      · subst j
        simp only [pow_one]
        split_ifs <;> simp_all
      · have two : p^2≤p^j := Nat.pow_le_pow_right pp (by omega)
        have huge : 2*i<p^j := by nlinarith only [two,Nat.mul_le_mul_left p (show 2≤p by omega),ip]
        split_ifs <;> simp_all
    · have z : j=0 := by omega
      subst j
      split_ifs <;> simp
  · let d := j-e
    have dj : j=e+d := by dsimp [d]; omega
    have dp : 0<d := by dsimp [d]; omega
    have one : j≠1 := by omega
    have initial : j∉(if p≤2*i then ({1}:Finset ℕ) else ∅) := by split_ifs <;> simp [one]
    have image_mem : j∈(carries p u (2*i/p^e)).image (fun f => e+f) ↔ d∈carries p u (2*i/p^e) := by
      constructor
      · intro hv
        obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hv
        have vd : v=d := by omega
        exact vd ▸ hv
      · intro hd
        exact Finset.mem_image.mpr ⟨d,hd,dj.symm⟩
    simp only [Finset.mem_union,or_iff_right initial,image_mem,mem_carries hp]
    rw [dj,pow_add,scaled_mod (pow_pos pp d) (lt_of_lt_of_le ip pa),Nat.add_zero,
      scaled_test (pow_pos pp e)]
    omega

end Erdos396Cofactor


namespace Erdos396Cofactor
open Finset

/-- Count the low contribution and the full set of later cofactor carries. -/
theorem peel_card {p e u i : ℕ} (hp : 1<p) (ep : 0<e) (ip : i<p) :
    (carries p (p^e*u+i) 0).card =
      (if p≤2*i then 1 else 0)+(carries p u (2*i/p^e)).card := by
  classical
  rw [peel hp ep ip]
  have dis : Disjoint (if p≤2*i then ({1}:Finset ℕ) else ∅)
      ((carries p u (2*i/p^e)).image (fun j => e+j)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzi
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hzi
    have := ((mem_carries hp).mp hj).1
    split_ifs at hz <;> simp_all
    omega
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (fun x y h => Nat.add_left_cancel h)]
  split_ifs <;> simp

/-- If no carry can come from the offset i, the cofactor must be at least p^e/2
for the original block to supply e carries. This bounds the entire prime power. -/
theorem necessary {p e u i : ℕ} (hp : 1<p) (ep : 0<e) (up : 0<u) (low : 2*i<p)
    (many : e≤(carries p (p^e*u+i) 0).card) : p^e≤2*u ∧ p^(2*e)≤2*(p^e*u) := by
  have pp : 0<p := by omega
  have pa : p≤p^e := by simpa using Nat.pow_le_pow_right pp (show 1≤e by omega)
  rw [peel_card hp ep (by omega),if_neg (by omega),zero_add,Nat.div_eq_of_lt (by omega)] at many
  have top := Finset.card_le_card (Finset.filter_subset (fun j => p^j≤2*(u%p^j)+0) (Icc 1 (Nat.log p (2*u+0))))
  change (carries p u 0).card≤_ at top
  simp only [Nat.card_Icc,Nat.add_zero,add_tsub_cancel_right] at top
  have ecap : e≤Nat.log p (2*u) := by omega
  have power := Nat.pow_le_of_le_log (by omega : 2*u≠0) ecap
  refine ⟨power,?_⟩
  calc p^(2*e) = p^e*p^e := by rw [two_mul,pow_add]
       _ ≤ p^e*(2*u) := Nat.mul_le_mul_left _ power
       _ = _ := by ring

/-- On an odd base the smallest positive cofactor that can supply e carries is
(p^e+1)/2. At this boundary all of the first e base-p positions carry. -/
theorem sharp {p e : ℕ} (hp : 1<p) (odd : Odd p) :
    let u := (p^e+1)/2
    ∀ j ∈ Icc 1 e,j∈carries p u 0 := by
  intro u j hj
  obtain ⟨jp,je⟩ := Finset.mem_Icc.mp hj
  have gt : 1<p^j := one_lt_pow₀ hp (by omega)
  have div : p^j ∣ p^e := pow_dvd_pow p je
  have ou := odd.pow (n:=e)
  have eq : 2*u=p^e+1 := by obtain ⟨z,zp⟩ := ou; dsimp [u]; omega
  have h := (Nat.modEq_zero_iff_dvd.mpr div).add_right 1
  have k : 2*u≡1 [MOD p^j] := by simpa only [eq,Nat.zero_add] using h
  have rem : (2*(u%(p^j)))%(p^j)=1 := by
    have c := ((Nat.mod_modEq u (p^j)).mul_left 2).trans k
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt gt] using c
  apply (mem_carries hp).mpr
  refine ⟨jp,?_⟩
  by_contra! h
  simp only [Nat.add_zero] at h
  rw [Nat.mod_eq_of_lt h] at rem
  omega

end Erdos396Cofactor


namespace Erdos396Cofactor
open Finset

/-- All cofactors with p^e < 2u < p^e+p supply e carries in an odd base.
The interval has (p-1)/2 consecutive integers and starts at the sharp lower bound. -/
theorem first_block {p e u : ℕ} (hp : 1<p) (odd : Odd p) (lower : p^e<2*u) (upper : 2*u<p^e+p) :
    Icc 1 e ⊆ carries p u 0 := by
  let z := 2*u-p^e
  have eq : 2*u=p^e+z := by dsimp [z]; omega
  have small : z<p := by omega
  have oz : Odd z := by
    obtain ⟨b,hb⟩ := odd.pow (n:=e)
    refine ⟨u-(b+1),?_⟩
    omega
  intro j hj
  obtain ⟨jp,je⟩ := Finset.mem_Icc.mp hj
  have bound : p≤p^j := by simpa using Nat.pow_le_pow_right (show 0<p by omega) jp
  have div : p^j ∣ p^e := pow_dvd_pow p je
  have zz : 2*u ≡ z [MOD p^j] := by
    rw [eq]
    simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr div).add_right z
  have r := ((Nat.mod_modEq u (p^j)).mul_left 2).trans zz
  change (2*(u%p^j))%p^j=z%p^j at r
  rw [Nat.mod_eq_of_lt (by omega : z<p^j)] at r
  refine (mem_carries hp).mpr ⟨jp,?_⟩
  by_contra! no
  simp only [Nat.add_zero] at no
  rw [Nat.mod_eq_of_lt no] at r
  obtain ⟨v,hv⟩ := oz
  omega

/-- No-carry offsets include the whole first admissible cofactor interval. -/
theorem first_block_enough {p e u i : ℕ} (hp : 1<p) (odd : Odd p)
    (ep : 0<e) (low : 2*i<p) (lower : p^e<2*u) (upper : 2*u<p^e+p) :
    e≤(carries p (p^e*u+i) 0).card := by
  have pa : p≤p^e := by simpa using Nat.pow_le_pow_right (show 0<p by omega) ep
  rw [peel_card hp ep (by omega),if_neg (by omega),zero_add,Nat.div_eq_of_lt (by omega)]
  simpa only [Nat.card_Icc,add_tsub_cancel_right] using Finset.card_le_card (first_block hp odd lower upper)

end Erdos396Cofactor


namespace Erdos396Cofactor
open Finset

/-- Exact reduction to the cofactor. For a low offset, all cofactors at or below half the
prime power are excluded. The next complete interval needs no further carry test. -/
theorem criterion {p e u i : ℕ} (hp : 1<p) (odd : Odd p) (ep : 0<e) (up : 0<u) (ip : i<p) :
    e≤(carries p (p^e*u+i) 0).card ↔
      (2*i<p → p^e<2*u) ∧
      (p≤2*i ∨ p^e+p≤2*u →
        e≤(if p≤2*i then 1 else 0)+(carries p u (2*i/p^e)).card) := by
  constructor
  · intro enough
    constructor
    · intro low
      have bound := (necessary hp ep up low enough).1
      obtain ⟨v,hv⟩ := odd.pow (n:=e)
      omega
    · intro _
      rwa [← peel_card hp ep ip]
  · rintro ⟨necessary,remaining⟩
    by_cases h : p≤2*i ∨ p^e+p≤2*u
    · rw [peel_card hp ep ip]
      exact remaining h
    · push Not at h
      exact first_block_enough hp odd ep h.1 (necessary h.1) h.2

end Erdos396Cofactor

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1.H2 := by
  intro p e u i hp odd ep up ip
  simpa only [Erdos396Cofactor.carries,Nat.add_zero] using Erdos396Cofactor.criterion hp odd ep up ip
