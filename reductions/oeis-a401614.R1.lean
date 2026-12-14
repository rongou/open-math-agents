import OMAStatements.S_oeis_a401614
import Mathlib

/-!
# Removing an endpoint from a self-consistent skyline

Deleting an endpoint of height one, then lowering its neighbor by one,
produces a visible graph missing the incidences of a star. Deleting an
endpoint of larger height produces unit deficits along a single exterior
visibility envelope. These two configurations have different repair budgets.

A directed-edge count using strict height records yields the unconditional
bound four times the length minus twelve times its square root minus sixteen
on the total height. It bounds the range needed by both repair problems.
The total height of every fixed skyline is even.

Source: Dmytro Inosov, OEIS A401614, https://oeis.org/A401614.
The statement credits Sudharsan Rajendiran.
-/
-- Credit: @masmt555


namespace Skyline401614
open OMA.S_oeis_a401614 Classical

theorem sees_symm {n} {h : Fin n → ℕ} {i j} (H : Sees h i j) : Sees h j i := by
  refine ⟨H.1.symm, fun k hk => ?_⟩
  have b := H.2 k hk.symm
  rw [abs_sub_comm (j:ℤ) i, abs_sub_comm (j:ℤ) k, abs_sub_comm (k:ℤ) i] at b
  linarith

theorem sees_low_between {n} {h : Fin n → ℕ} {i j} (ij : i < j)
    (hk : ∀ k, i < k → k < j → h k ≤ h i ∧ h k ≤ h j) : Sees h i j := by
  refine ⟨ne_of_lt ij, fun k hk' => ?_⟩
  have hijk : i < k ∧ k < j := by rcases hk' with a|a; exact a; omega
  have v := hk k hijk.1 hijk.2
  have hi : (i:ℤ) < k := by exact_mod_cast hijk.1
  have hj : (k:ℤ) < j := by exact_mod_cast hijk.2
  rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
  have a := mul_le_mul_of_nonneg_right (show (h k:ℤ) ≤ h i by exact_mod_cast v.1)
    (show (0:ℤ) ≤ j-k by omega)
  have b := mul_le_mul_of_nonneg_right (show (h k:ℤ) ≤ h j by exact_mod_cast v.2)
    (show (0:ℤ) ≤ k-i by omega)
  linarith

theorem sees_castSucc_iff {n} (s : Fin (n+1) → ℕ) (i j : Fin n) :
    Sees (fun k => s k.castSucc) i j ↔ Sees s i.castSucc j.castSucc := by
  constructor
  · rintro ⟨ne,H⟩
    refine ⟨fun e => ne (Fin.castSucc_injective _ e),fun k hk => ?_⟩
    have kn : k.val < n := by
      change i.val < k.val ∧ k.val < j.val ∨ j.val < k.val ∧ k.val < i.val at hk
      omega
    let k' : Fin n := ⟨k.val,kn⟩
    exact H k' hk
  · rintro ⟨ne,H⟩
    exact ⟨fun e => ne (congrArg Fin.castSucc e), fun k hk => H k.castSucc hk⟩

theorem visibility_count {n} (h : Fin n → ℕ) (i : Fin n) :
    Nat.card {j // Sees h i j} = (Finset.univ.filter (fun j => Sees h i j)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_sum {α : Type*} [Fintype α] (p : α → Prop) :
    (Finset.univ.filter p).card = ∑ i, (if p i then 1 else 0) := by
  classical
  simp

theorem deletion_degree {n} (s : Fin (n+1) → ℕ) (hs : Valid s) (i : Fin n) :
    Nat.card {j // Sees (fun k : Fin n => s k.castSucc) i j} +
        (if Sees s i.castSucc (Fin.last n) then 1 else 0) = s i.castSucc := by
  classical
  rw [←hs,visibility_count,visibility_count,card_sum,card_sum,
      Fin.sum_univ_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [sees_castSucc_iff]

theorem visible_to_higher {n} (h : Fin n → ℕ) (R : Fin n → Fin n → Prop)
    (up : ∀ i j, h i < h j → R i j) (weak : ∀ i j, R i j → h i ≤ h j) (i : Fin n) :
    ((∃ j, i < j ∧ R i j) → ∃ j, i < j ∧ R i j ∧ Sees h i j) ∧
    ((∃ j, j < i ∧ R i j) → ∃ j, j < i ∧ R i j ∧ Sees h i j) := by
  classical
  constructor
  · rintro ⟨u,hu,ru⟩
    let S := Finset.univ.filter (fun j => i < j ∧ R i j)
    have e : S.Nonempty := ⟨u,by simpa [S] using And.intro hu ru⟩
    let j := S.min' e
    have hj : i < j ∧ R i j := by simpa [S,j] using S.min'_mem e
    refine ⟨j,hj.1,hj.2,sees_low_between hj.1 (fun k ik kj => ?_)⟩
    have b : h k ≤ h i := by
      by_contra! bad
      have km : k ∈ S := by simpa [S] using And.intro ik (up i k bad)
      exact (not_le_of_gt kj) (S.min'_le k km)
    exact ⟨b,b.trans (weak i j hj.2)⟩
  · rintro ⟨u,hu,ru⟩
    let S := Finset.univ.filter (fun j => j < i ∧ R i j)
    have e : S.Nonempty := ⟨u,by simpa [S] using And.intro hu ru⟩
    let j := S.max' e
    have hj : j < i ∧ R i j := by simpa [S,j] using S.max'_mem e
    refine ⟨j,hj.1,hj.2,sees_symm (sees_low_between hj.1 (fun k jk ki => ?_))⟩
    have b : h k ≤ h i := by
      by_contra! bad
      have km : k ∈ S := by simpa [S] using And.intro ki (up i k bad)
      exact (not_le_of_gt jk) (S.le_max' k km)
    exact ⟨b.trans (weak i j hj.2),b⟩

end Skyline401614

namespace Skyline401614
open OMA.S_oeis_a401614 Classical

theorem oriented_count {n} (h : Fin n → ℕ) (hs : Valid h)
    (R : Fin n → Fin n → Prop) (asym : ∀ i j, R i j → ¬R j i) :
    2 * (∑ i, (Finset.univ.filter (fun j => R i j ∧ Sees h i j)).card) ≤ ∑ i, h i := by
  classical
  let a (i j : Fin n) : ℕ := if R i j ∧ Sees h i j then 1 else 0
  have ha (i : Fin n) : (Finset.univ.filter (fun j => R i j ∧ Sees h i j)).card = ∑ j, a i j := by
    simp [a]
  simp_rw [ha]
  rw [two_mul, show (∑ i, ∑ j, a i j) + ∑ i, ∑ j, a i j =
    (∑ i, ∑ j, a i j) + ∑ j, ∑ i, a i j by rw [Finset.sum_comm]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib, ← hs i, visibility_count, card_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases vis : Sees h i j
  · by_cases r : R i j
    · simp [a,r,vis,asym i j r]
    · simp [a,r,vis]; split <;> omega
  · have nv : ¬ Sees h j i := fun hv => vis (sees_symm hv)
    simp [a,vis,nv]

theorem rank_record_bound {n} (h : Fin n → ℕ) (hs : Valid h) (p : Fin n)
    (maxp : ∀ i, h i ≤ h p) (T : ℕ) :
    4*T*n ≤ (T+2)*(∑ i, h i) + 4*T*(T+1) := by
  classical
  let rank (i : Fin n) := if i=p then n+1 else Nat.dist i.val p.val
  let R (i j : Fin n) := h i<h j ∨ (h i=h j ∧ rank i<rank j)
  let bad (i : Fin n) :=
    (i < p ∧ ∀ j, j < i → h j < h i) ∨ (p < i ∧ ∀ j, i < j → h j < h i)
  let B := Finset.univ.filter bad
  let O (i : Fin n) := (Finset.univ.filter (fun j => R i j ∧ Sees h i j)).card
  have asym : ∀ i j, R i j → ¬R j i := by
    intro i j hij hji
    change _ ∨ _ at hij hji
    rcases hij with a|⟨a,b⟩ <;> rcases hji with c|⟨c,d⟩ <;> omega
  have wp : ∀ i j, R i j → h i ≤ h j := by
    intro i j h; rcases h with a|⟨a,_⟩ <;> omega
  have prior (i : Fin n) (ne : i ≠ p) : R i p := by
    have e := maxp i
    rcases lt_or_eq_of_le e with a|a
    · exact Or.inl a
    · refine Or.inr ⟨a,?_⟩
      simp only [rank,ne,↓reduceIte, if_pos rfl]
      unfold Nat.dist
      omega
  have oc : 2 * (∑ i, O i) ≤ ∑ i, h i := by
    convert oriented_count h hs R asym using 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold O
    congr 1
    ext j
    simp
  have single (i j : Fin n) (r : R i j) (v : Sees h i j) : 1 ≤ O i :=
    Finset.card_pos.mpr ⟨j,by simpa [O] using And.intro r v⟩
  have double (i j k : Fin n) (ne : j ≠ k) (r : R i j) (v : Sees h i j)
      (s : R i k) (w : Sees h i k) : 2 ≤ O i := by
    have hin : ({j,k} : Finset _) ⊆ Finset.univ.filter (fun l => R i l ∧ Sees h i l) := by
      intro l hl
      simpa only [Finset.mem_filter, Finset.mem_univ,true_and] using
        (show R i l ∧ Sees h i l from by
          simp only [Finset.mem_insert,Finset.mem_singleton] at hl
          rcases hl with rfl|rfl; exact ⟨r,v⟩; exact ⟨s,w⟩)
    simpa [O,ne] using Finset.card_le_card hin
  have point (i : Fin n) : 2 ≤ O i + (if bad i then 1 else 0) + (if i = p then 2 else 0) := by
    by_cases e : i=p
    · simp [e]
    simp only [e,↓reduceIte,add_zero]
    have get := visible_to_higher h R (fun _ _ a => Or.inl a) wp i
    rcases lt_or_gt_of_ne e with left|right
    · obtain ⟨k,ik,rk,vk⟩ := get.1 ⟨p,left,prior i e⟩
      by_cases b : bad i
      · simp [b]; exact single i k rk vk
      · simp only [b,↓reduceIte,add_zero]
        have ex : ∃ j, j < i ∧ h i ≤ h j := by
          by_contra! no
          exact b (Or.inl ⟨left,no⟩)
        obtain ⟨j,ji,jh⟩ := ex
        have rj : R i j := by
          rcases lt_or_eq_of_le jh with a|a
          · exact Or.inl a
          · refine Or.inr ⟨a,?_⟩
            have jp : j ≠ p := ne_of_lt (lt_trans ji left)
            simp only [rank,e,jp,↓reduceIte]
            unfold Nat.dist
            change j.val < i.val at ji
            change i.val < p.val at left
            omega
        obtain ⟨l,li,rl,vl⟩ := get.2 ⟨j,ji,rj⟩
        exact double i l k (ne_of_lt (lt_trans li ik)) rl vl rk vk
    · obtain ⟨k,ki,rk,vk⟩ := get.2 ⟨p,right,prior i e⟩
      by_cases b : bad i
      · simp [b]; exact single i k rk vk
      · simp only [b,↓reduceIte,add_zero]
        have ex : ∃ j, i < j ∧ h i ≤ h j := by
          by_contra! no
          exact b (Or.inr ⟨right,no⟩)
        obtain ⟨j,ij,jh⟩ := ex
        have rj : R i j := by
          rcases lt_or_eq_of_le jh with a|a
          · exact Or.inl a
          · refine Or.inr ⟨a,?_⟩
            have jp : j ≠ p := ne_of_gt (lt_trans right ij)
            simp only [rank,e,jp,↓reduceIte]
            unfold Nat.dist
            change i.val < j.val at ij
            change p.val < i.val at right
            omega
        obtain ⟨l,il,rl,vl⟩ := get.1 ⟨j,ij,rj⟩
        exact double i k l (ne_of_lt (lt_trans ki il)) rk vk rl vl
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at total
  have cbad : (∑ i, if bad i then 1 else 0) = B.card := by
    rw [Finset.sum_ite]
    simp [B]
  rw [cbad] at total
  let L := B.filter (fun i => i < p ∧ h i < T)
  let Q := B.filter (fun i => p < i ∧ h i < T)
  let U := B.filter (fun i => T ≤ h i)
  have low_left : L.card ≤ T := by
    calc L.card ≤ (Finset.range T).card := by
          apply Finset.card_le_card_of_injOn h
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
          · intro i hi j hj eq
            have bi := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have bj := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            have ip := (Finset.mem_filter.mp hi).2.1
            have jp := (Finset.mem_filter.mp hj).2.1
            rcases bi with ⟨_,bi⟩|⟨x,_⟩; swap; exact False.elim ((not_lt_of_gt ip) x)
            rcases bj with ⟨_,bj⟩|⟨x,_⟩; swap; exact False.elim ((not_lt_of_gt jp) x)
            rcases lt_trichotomy i j with ij|ij|ji
            · exact False.elim ((bj i ij).ne eq)
            · exact ij
            · exact False.elim ((bi j ji).ne eq.symm)
         _ = T := Finset.card_range T
  have low_right : Q.card ≤ T := by
    calc Q.card ≤ (Finset.range T).card := by
          apply Finset.card_le_card_of_injOn h
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
          · intro i hi j hj eq
            have bi := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
            have bj := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
            have ip := (Finset.mem_filter.mp hi).2.1
            have jp := (Finset.mem_filter.mp hj).2.1
            rcases bi with ⟨x,_⟩|⟨_,bi⟩; exact False.elim ((not_lt_of_gt ip) x)
            rcases bj with ⟨x,_⟩|⟨_,bj⟩; exact False.elim ((not_lt_of_gt jp) x)
            rcases lt_trichotomy i j with ij|ij|ji
            · exact False.elim ((bi j ij).ne eq.symm)
            · exact ij
            · exact False.elim ((bj i ji).ne eq)
         _ = T := Finset.card_range T
  have high : U.card*T ≤ ∑ i, h i := by
    calc U.card*T = ∑ _i ∈ U,T := by simp
         _ ≤ ∑ i ∈ U,h i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
         _ ≤ ∑ i, h i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have cover : B ⊆ (L ∪ Q) ∪ U := by
    intro i hi
    by_cases t : T ≤ h i
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,t⟩)
    · apply Finset.mem_union_left
      rcases (Finset.mem_filter.mp hi).2 with ⟨ip,_⟩|⟨pi,_⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,ip,by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,pi,by omega⟩)
  have cb : B.card ≤ L.card + Q.card + U.card :=
    (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have b2 : 4*n ≤ (∑ i,h i) + 4*T + 2*U.card + 4 := by omega
  have b3 := Nat.mul_le_mul_right T b2
  nlinarith only [b3, high]

end Skyline401614

namespace Skyline401614
open OMA.S_oeis_a401614 Classical

theorem skyline_sqrt_bound {n} (h : Fin n → ℕ) (hs : Valid h) :
    4*n ≤ (∑ i,h i) + 12 * n.sqrt + 16 := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨p,_,maxp⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n+1))) h Finset.univ_nonempty
    let T := (n+1).sqrt + 1
    let S := ∑ i,h i
    have H := rank_record_bound h hs p (fun i => maxp _ (Finset.mem_univ i)) T
    change 4*T*(n+1) ≤ (T+2)*S + 4*T*(T+1) at H
    have tm : n+1 < T*T := Nat.lt_succ_sqrt _
    by_cases big : 4*(n+1) ≤ S
    · change 4*(n+1) ≤ S + 12*(n+1).sqrt + 16
      omega
    have small : S ≤ 4*(T*T) := by omega
    have bnd : (4*(n+1))*T ≤ (S+12*T+4)*T := by nlinarith only [H,small]
    have res := Nat.le_of_mul_le_mul_right bnd (show 0<T by dsimp [T]; omega)
    change 4*(n+1) ≤ S+12*(n+1).sqrt+16
    dsimp [T] at res
    omega

end Skyline401614

namespace Skyline401614
open OMA.S_oeis_a401614 Classical

theorem truncated_count {n} (s : Fin (n+1) → ℕ) (i : Fin n) :
    Nat.card {j // Sees (fun k : Fin n => s k.castSucc) i j} +
        (if Sees s i.castSucc (Fin.last n) then 1 else 0) =
        Nat.card {j // Sees s i.castSucc j} := by
  rw [visibility_count,visibility_count,card_sum,card_sum, Fin.sum_univ_castSucc]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [sees_castSucc_iff]

theorem last_edge {n} (s : Fin (n+2) → ℕ) :
    Sees s (Fin.last n).castSucc (Fin.last (n+1)) := by
  refine ⟨fun h => ?_,fun k hk => ?_⟩
  · have e := congrArg Fin.val h
    simp at e
  · rcases hk with ⟨l,r⟩|⟨l,r⟩ <;>
      change _ < k.val at l <;> change k.val < _ at r <;>
      simp only [Fin.val_last,Fin.val_castSucc] at l r <;> omega

theorem boundary_mono {n} (g f : Fin (n+1) → ℕ) (le : ∀ i, f i ≤ g i)
    (same : ∀ i, i ≠ Fin.last n → f i = g i) {i j} (v : Sees f i j) : Sees g i j := by
  refine ⟨v.1,fun k hk => ?_⟩
  have kn : k ≠ Fin.last n := by
    rcases hk with ⟨_,q⟩|⟨_,q⟩ <;> exact ne_of_lt (q.trans_le (Fin.le_last _))
  have w := v.2 k hk
  rw [same k kn] at w
  exact w.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le j) (abs_nonneg _)))

theorem weak_step {n} (s : Fin (n+2) → ℕ)
    (hs : ∀ i, Nat.card {j // Sees s i j} ≤ s i) :
    ∃ f : Fin (n+1) → ℕ,
      (∀ i, Nat.card {j // Sees f i j} ≤ f i) ∧
      (∑ i,f i) + 1 + s (Fin.last (n+1)) = ∑ i,s i ∧
      (∑ i,f i)+2 ≤ ∑ i,s i := by
  classical
  let p := Fin.last n
  let g (i : Fin (n+1)) := s i.castSucc
  let f (i : Fin (n+1)) := if i=p then g i - 1 else g i
  have le (i) : f i ≤ g i := by by_cases e : i=p <;> simp [f,e]
  have eq (i) (o : i ≠ p) : f i = g i := by simp [f,o]
  have mono (i) : Nat.card {j // Sees f i j} ≤ Nat.card {j // Sees g i j} := by
    rw [visibility_count,visibility_count]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, boundary_mono g f le eq (Finset.mem_filter.mp hj).2⟩
  have dec (i) := (truncated_count s i).le.trans (hs i.castSucc)
  have lv := last_edge s
  have cost := dec p
  simp only [p,lv,if_true] at cost
  have gp : 1 ≤ g p := by dsimp [g,p]; omega
  have lastcost : 1 ≤ s (Fin.last (n+1)) := by
    apply le_trans _ (hs _)
    rw [visibility_count]
    exact Finset.card_pos.mpr ⟨p.castSucc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sees_symm lv⟩⟩
  have tot : (∑ i,f i) + 1 + s (Fin.last (n+1)) = ∑ i,s i := by
    rw [Fin.sum_univ_castSucc s]
    apply congrArg (fun u : ℕ => u + s (Fin.last (n+1)))
    change (∑ i, f i) + 1 = ∑ i,g i
    rw [Fin.sum_univ_castSucc f,Fin.sum_univ_castSucc g]
    have a : (∑ i : Fin n, f i.castSucc) = ∑ i : Fin n,g i.castSucc :=
      Finset.sum_congr rfl (fun i _ => eq _ (Fin.castSucc_ne_last i))
    rw [a]
    have b : f p = g p - 1 := by simp [f]
    change _ + f p + 1 = _ + g p
    omega
  refine ⟨f,fun i => ?_,tot,by omega⟩
  by_cases e : i=p
  · subst i
    have b := mono p
    rw [show f p = g p - 1 from by simp [f]]
    change Nat.card {j // Sees g p j} + 1 ≤ g p at cost
    omega
  · rw [eq i e]
    exact (mono i).trans ((Nat.le_add_right _ _).trans (dec i))

end Skyline401614

namespace Skyline401614
open OMA.S_oeis_a401614 Classical

theorem weak_handshake {n} (h : Fin n → ℕ) (hs : Valid h) : Even (∑ i, h i) := by
  classical
  let G : SimpleGraph (Fin n) := ⟨Sees h, ⟨fun _ _ => sees_symm⟩,⟨fun i v => v.1 rfl⟩⟩
  have ds := G.sum_degrees_eq_twice_card_edges
  have D (i : Fin n) : G.degree i = h i := by
    rw [← hs i, ← G.card_neighborSet_eq_degree i, Nat.card_eq_fintype_card]
    apply Fintype.card_congr
    exact Equiv.refl _
  simp_rw [D] at ds
  exact ⟨_,by simpa [two_mul] using ds⟩

theorem all_equal_valid (n : ℕ) : Valid (fun _ : Fin n => n-1) := by
  intro i
  rw [visibility_count]
  have eq : (Finset.univ.filter (fun j => Sees (fun _ : Fin n => n-1) i j)) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    constructor
    · exact fun v => v.1.symm
    · intro ne
      rcases lt_or_gt_of_ne ne with l|r
      · exact sees_symm (sees_low_between l fun _ _ _ => ⟨le_rfl,le_rfl⟩)
      · exact sees_low_between r fun _ _ _ => ⟨le_rfl,le_rfl⟩
  rw [eq,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]

theorem peel_if_last_saturates {n} (s : Fin (n+2) → ℕ) (hs : Valid s)
    (last1 : s (Fin.last (n+1)) = 1) :
    let p := Fin.last n
    let g (i : Fin (n+1)) := s i.castSucc
    let f (i : Fin (n+1)) := if i=p then g i - 1 else g i
    Nat.card {j // Sees f p j} = f p → Valid f ∧ (∑ i,f i) + 2 = ∑ i,s i := by
  classical
  intro p g f saturates
  have le (i) : f i ≤ g i := by dsimp [f]; split <;> omega
  have eq (i) (o : i ≠ p) : f i = g i := by simp [f,o]
  have mono {i j} : Sees f i j → Sees g i j := boundary_mono g f le eq
  have lv : Sees s p.castSucc (Fin.last (n+1)) := last_edge s
  have last_unique {i} (v : Sees s i (Fin.last (n+1))) : i = p.castSucc := by
    have c := hs (Fin.last (n+1))
    rw [last1,visibility_count] at c
    apply Finset.card_le_one.mp (le_of_eq c)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sees_symm v⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sees_symm lv⟩
  have dgp := deletion_degree s hs p
  simp only [lv,if_true] at dgp
  change Nat.card {j // Sees g p j} + 1 = g p at dgp
  have fp : f p = g p - 1 := by simp [f]
  have equ : (Finset.univ.filter (fun j => Sees f p j)) =
      (Finset.univ.filter (fun j => Sees g p j)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mono (Finset.mem_filter.mp hm).2⟩
    · rw [←visibility_count,←visibility_count,saturates,fp]; omega
  have same_edges (i j) : Sees f i j ↔ Sees g i j := by
    refine ⟨mono,fun v => ?_⟩
    have e (k) (hv : Sees g p k) : Sees f p k := by
      have hmem : k ∈ Finset.univ.filter (fun j => Sees g p j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
      rw [←equ] at hmem
      exact (Finset.mem_filter.mp hmem).2
    by_cases ip : i=p
    · subst i; exact e j v
    by_cases jp : j=p
    · subst j; exact sees_symm (e i (sees_symm v))
    refine ⟨v.1,fun k hk => ?_⟩
    have w := v.2 k hk
    rw [eq i ip,eq j jp]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le k) (abs_nonneg _)).trans w
  constructor
  · intro i
    by_cases ip : i=p
    · simpa [ip] using saturates
    rw [eq i ip,visibility_count]
    have ci : Nat.card {j // Sees g i j} = g i := by
      have z := deletion_degree s hs i
      have nv : ¬ Sees s i.castSucc (Fin.last (n+1)) := fun v => ip (Fin.castSucc_injective (n+1) (last_unique v))
      simpa [g,nv] using z
    rw [←ci,visibility_count]
    congr 1
    ext j
    simp [same_edges]
  · rw [Fin.sum_univ_castSucc s,last1]
    change (∑ i,f i) + 2 = (∑ i,g i) + 1
    rw [Fin.sum_univ_castSucc f,Fin.sum_univ_castSucc g]
    have a : (∑ i : Fin n,f i.castSucc) = ∑ i : Fin n,g i.castSucc :=
      Finset.sum_congr rfl (fun i _ => eq _ (Fin.castSucc_ne_last i))
    rw [a]
    change _ + f p + 2 = _ + g p + 1
    omega

end Skyline401614

namespace Skyline401614
open OMA.S_oeis_a401614 Classical

theorem last_one_star {n} (s : Fin (n+2) → ℕ) (hs : Valid s)
    (one : s (Fin.last (n+1)) = 1) :
    ∃ (f : Fin (n+1) → ℕ) (L : Finset (Fin n)),
      (∑ i,f i) + 2 = ∑ i,s i ∧
      f (Fin.last n) = Nat.card {j // Sees f (Fin.last n) j} + L.card ∧
      (∀ i : Fin n, f i.castSucc = Nat.card {j // Sees f i.castSucc j} +
        (if i ∈ L then 1 else 0)) ∧
      (∀ i ∈ L, ¬ Sees f i.castSucc (Fin.last n)) ∧
      (∀ i ∈ L, Sees (fun j => if j = Fin.last n then f j+1 else f j) i.castSucc (Fin.last n)) := by
  classical
  let p := Fin.last n
  let g (i : Fin (n+1)) := s i.castSucc
  let f (i : Fin (n+1)) := if i=p then g i - 1 else g i
  let L := Finset.univ.filter (fun i : Fin n => Sees g i.castSucc p ∧ ¬ Sees f i.castSucc p)
  have le (i) : f i ≤ g i := by dsimp [f]; split <;> omega
  have eq (i) (o : i ≠ p) : f i = g i := by simp [f,o]
  have mono {i j} : Sees f i j → Sees g i j := boundary_mono g f le eq
  have same (i j : Fin n) : Sees g i.castSucc j.castSucc ↔ Sees f i.castSucc j.castSucc := by
    refine ⟨fun v => ⟨v.1,fun k hk => ?_⟩,mono⟩
    rw [eq _ (Fin.castSucc_ne_last i),eq _ (Fin.castSucc_ne_last j)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le k) (abs_nonneg _)).trans (v.2 k hk)
  have adj : Sees s p.castSucc (Fin.last (n+1)) := last_edge s
  have du := deletion_degree s hs p
  simp only [adj,if_true] at du
  change Nat.card {j // Sees g p j} + 1 = g p at du
  have fp : f p = g p - 1 := by simp [f]
  have ne (i : Fin n) : ¬ Sees s i.castSucc.castSucc (Fin.last (n+1)) := by
    intro vis
    have c := hs (Fin.last (n+1))
    rw [one,visibility_count] at c
    have a : i.castSucc.castSucc = p.castSucc := by
      apply Finset.card_le_one.mp c.le
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sees_symm vis⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sees_symm adj⟩
    exact Fin.castSucc_ne_last i (Fin.castSucc_injective (n+1) a)
  have base (i : Fin n) : Nat.card {j // Sees g i.castSucc j} = g i.castSucc := by
    simpa [g,ne i] using deletion_degree s hs i.castSucc
  have ind (i : Fin n) :
      (if Sees g i.castSucc p then 1 else 0) =
        (if Sees f i.castSucc p then 1 else 0) + (if i ∈ L then 1 else 0) := by
    by_cases a : Sees f i.castSucc p
    · simp [L,a,mono a]
    · by_cases b : Sees g i.castSucc p <;> simp [L,a,b]
  have diag (u : Fin (n+1) → ℕ) : ¬ Sees u p p := fun v => v.1 rfl
  have row (u : Fin (n+1) → ℕ) :
      Nat.card {j // Sees u p j} = ∑ i : Fin n, (if Sees u i.castSucc p then 1 else 0) := by
    rw [visibility_count,card_sum,Fin.sum_univ_castSucc]
    simp only [show ¬Sees u p (Fin.last n) from diag u, if_false,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : Sees u i.castSucc p
    · simp [a,sees_symm a]
    · have nv : ¬ Sees u p i.castSucc := fun e => a (sees_symm e)
      simp [a,nv]
  have cost : (∑ i,f i)+2 = ∑ i,s i := by
    rw [Fin.sum_univ_castSucc s,one]
    change (∑ i,f i)+2 = (∑ i,g i)+1
    rw [Fin.sum_univ_castSucc f,Fin.sum_univ_castSucc g]
    have a : (∑ i : Fin n,f i.castSucc) = ∑ i : Fin n,g i.castSucc :=
      Finset.sum_congr rfl (fun i _ => eq _ (Fin.castSucc_ne_last i))
    rw [a]
    change _ + f p + 2 = _ + g p + 1
    omega
  have undo : (fun j => if j = Fin.last n then f j+1 else f j) = g := by
    funext j
    by_cases e : j=p
    · subst j; simp only [show p = Fin.last n from rfl, if_true]; change f p+1 = g p; omega
    · simp only [show j ≠ Fin.last n from e, if_false,eq j e]
  refine ⟨f,L,cost,?_,?_,(fun i hi => (Finset.mem_filter.mp hi).2.2),?_⟩
  rotate_left 2
  · rw [undo]
    exact fun i hi => (Finset.mem_filter.mp hi).2.1
  · have u := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => ind i)
    simp only [Finset.sum_add_distrib] at u
    have lc : (∑ i : Fin n, if i ∈ L then 1 else 0) = L.card := by simp
    rw [lc,←row g,←row f] at u
    change f p = Nat.card {j // Sees f p j} + L.card
    omega
  · intro i
    rw [eq _ (Fin.castSucc_ne_last i),←base i,visibility_count,visibility_count,card_sum,card_sum,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun j => if Sees f i.castSucc j then 1 else 0)]
    have a : (∑ j : Fin n, if Sees g i.castSucc j.castSucc then 1 else 0) =
        ∑ j : Fin n, if Sees f i.castSucc j.castSucc then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [same]
    rw [a]
    have b := ind i
    change _ + (if Sees g i.castSucc p then 1 else 0) =
      _ + (if Sees f i.castSucc p then 1 else 0) + _
    omega
end Skyline401614

namespace Skyline401614
open OMA.S_oeis_a401614 Classical

theorem endpoint_binary {n} (s : Fin (n+2) → ℕ) (hs : Valid s) :
    ∃ (g : Fin (n+1) → ℕ) (L : Finset (Fin (n+1))),
      (Fin.last n) ∈ L ∧ L.card = s (Fin.last (n+1)) ∧
      (∑ i, g i) + L.card = ∑ i,s i ∧
      (∀ i, g i = Nat.card {j // Sees g i j} + (if i ∈ L then 1 else 0)) ∧
      (∀ i, i ∈ L ↔ ∀ k, i < k →
        (g k : ℤ)*((n+1:ℕ)- (i:ℤ)) ≤
         (g i : ℤ)*((n+1:ℕ)-(k:ℤ)) + (L.card:ℤ)*((k:ℤ)-i)) := by
  classical
  let g (i : Fin (n+1)) := s i.castSucc
  let L := Finset.univ.filter (fun i : Fin (n+1) => Sees s i.castSucc (Fin.last (n+1)))
  have mem (i) : i ∈ L ↔ Sees s i.castSucc (Fin.last (n+1)) := by simp [L]
  have cad : L.card = s (Fin.last (n+1)) := by
    conv_rhs => rw [←hs,visibility_count,card_sum,Fin.sum_univ_castSucc]
    have diag : ¬ Sees s (Fin.last (n+1)) (Fin.last (n+1)) := fun h => h.1 rfl
    simp only [diag,if_false,add_zero]
    have sl : L.card = ∑ i : Fin (n+1), if i∈L then 1 else 0 := by simp
    rw [sl]
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : i∈L
    · simp [a,sees_symm ((mem i).1 a)]
    · have b : ¬ Sees s (Fin.last (n+1)) i.castSucc := fun v => a ((mem i).2 (sees_symm v))
      simp [a,b]
  refine ⟨g,L,(mem _).2 (last_edge s),cad,?_,?_,?_⟩
  · rw [cad,Fin.sum_univ_castSucc s]
  · intro i
    have t := deletion_degree s hs i
    by_cases e : i∈L
    · simpa [g,e,(mem i).1 e] using t.symm
    · have nv : ¬Sees s i.castSucc (Fin.last (n+1)) := fun v => e ((mem i).2 v)
      simpa [g,e,nv] using t.symm
  · intro i
    rw [mem,cad]
    constructor
    · intro v k ik
      have between : i.castSucc < k.castSucc ∧ k.castSucc < Fin.last (n+1) :=
        ⟨Fin.castSucc_lt_castSucc_iff.mpr ik,Fin.castSucc_lt_last _⟩
      have w := v.2 k.castSucc (Or.inl between)
      have ik' : (i:ℤ)<k := by exact_mod_cast ik
      have kn : (k:ℤ) < n+1 := by exact_mod_cast k.isLt
      change _ * |(((n+1:ℕ):ℤ)) - (i:ℤ)| ≤ _ * |(((n+1:ℕ):ℤ))-(k:ℤ)| + _ * |(k:ℤ)-i| at w
      push_cast at w ⊢
      simpa [g,abs_of_nonneg (show (0:ℤ) ≤ n+1-i by omega),
         abs_of_nonneg (show (0:ℤ) ≤ n+1-k by omega),abs_of_nonneg (show (0:ℤ) ≤ k-i by omega)] using w
    · intro w
      refine ⟨Fin.castSucc_ne_last _,fun k hk => ?_⟩
      have ikn : i.castSucc < k ∧ k < Fin.last (n+1) := by
        rcases hk with h|h; exact h; exact False.elim ((not_lt_of_ge (Fin.le_last k)) h.1)
      let k' : Fin (n+1) := ⟨k.val,ikn.2⟩
      have ik : i < k' := ikn.1
      have z := w k' ik
      have ki : (i:ℤ) < k := by exact_mod_cast ikn.1
      have kn : (k:ℤ) < n+1 := by exact_mod_cast ikn.2
      change _ * |(((n+1:ℕ):ℤ)) - (i:ℤ)| ≤ _ * |(((n+1:ℕ):ℤ))-(k:ℤ)| + _ * |(k:ℤ)-i|
      push_cast at z ⊢
      simpa [g,k',abs_of_nonneg (show (0:ℤ) ≤ n+1-i by omega),
         abs_of_nonneg (show (0:ℤ) ≤ n+1-k by omega),abs_of_nonneg (show (0:ℤ) ≤ k-i by omega)] using z

end Skyline401614

namespace OMA.R_oeis_a401614_R1
open OMA.S_oeis_a401614 Skyline401614 Classical

/-- Move the missing incidences of a nonempty star at the right boundary
into an exact skyline within one unit of the given budget.  Each missing edge
appears on raising that single boundary roof by one unit. -/
def H1 : Prop := ∀ (n : ℕ) (f : Fin (n+1) → ℕ) (L : Finset (Fin n)),
  L.Nonempty →
  f (Fin.last n) = Nat.card {j // Sees f (Fin.last n) j} + L.card →
  (∀ i : Fin n, f i.castSucc = Nat.card {j // Sees f i.castSucc j} +
    (if i ∈ L then 1 else 0)) →
  (∀ i ∈ L, ¬ Sees f i.castSucc (Fin.last n)) →
  (∀ i ∈ L, Sees (fun j => if j = Fin.last n then f j+1 else f j) i.castSucc (Fin.last n)) →
  4*(n+2) ≤ (∑ i,f i) + 2 + 12*(n+2).sqrt+16 →
  (∑ i,f i) < (n+1)*n →
  ∃ h : Fin (n+1) → ℕ, Valid h ∧ (∑ i,h i) ≤ (∑ i,f i)+1

/-- Repair unit deficits on a right-hand visibility envelope.  The missing
indices are specified by explicit linear inequalities on this same skyline. -/
def H2 : Prop := ∀ (n : ℕ) (g : Fin (n+1) → ℕ) (L : Finset (Fin (n+1))),
  Fin.last n ∈ L → 2 ≤ L.card →
  (∀ i, g i = Nat.card {j // Sees g i j} + (if i ∈ L then 1 else 0)) →
  (∀ i, i ∈ L ↔ ∀ k, i < k →
    (g k : ℤ)*((n+1:ℕ)-(i:ℤ)) ≤
      (g i : ℤ)*((n+1:ℕ)-(k:ℤ))+(L.card:ℤ)*((k:ℤ)-i)) →
  4*(n+2) ≤ (∑ i,g i)+L.card+12*(n+2).sqrt+16 →
  (∑ i,g i)+L.card < (n+1)*n+2 →
  ∃ h : Fin (n+1) → ℕ, Valid h ∧ (∑ i,h i) < (∑ i,g i)+L.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401614.main := by
  intro hstar hline n hn
  rcases n with _|n
  · omega
  change ∀ s : Fin (n+2) → ℕ, Valid s → ∃ h : Fin (n+1) → ℕ, Valid h ∧ (∑ i,h i)+2 ≤ ∑ i,s i
  intro s hs
  have ev := weak_handshake s hs
  have size := skyline_sqrt_bound s hs
  by_cases dense : (n+1)*n+2 ≤ ∑ i,s i
  · let h := fun _ : Fin (n+1) => n
    refine ⟨h,?_,?_⟩
    · simpa [h] using all_equal_valid (n+1)
    · simpa [h] using dense
  obtain ⟨g,L,mem,lc,cost,unit,line⟩ := endpoint_binary s hs
  by_cases one : s (Fin.last (n+1)) = 1
  · obtain ⟨f,K,cost',center,rows,off,restore⟩ := last_one_star s hs one
    by_cases non : K.Nonempty
    · obtain ⟨h,v,b⟩ := hstar n f K non center rows off restore (by omega) (by omega)
      have he := weak_handshake h v
      obtain ⟨u,hu⟩ := ev
      obtain ⟨t,ht⟩ := he
      exact ⟨h,v,by omega⟩
    · have z : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp non
      refine ⟨f,?_,cost'.le⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [z] using center.symm
      · simpa [z] using (rows j).symm
  · have pos := Finset.card_pos.mpr ⟨_,mem⟩
    obtain ⟨h,v,b⟩ := hline n g L mem (by omega) unit line (by omega) (by omega)
    have he := weak_handshake h v
    obtain ⟨u,hu⟩ := ev
    obtain ⟨t,ht⟩ := he
    exact ⟨h,v,by omega⟩

end OMA.R_oeis_a401614_R1
