import OMAStatements.S_mo_480408
import Mathlib

open OMA.S_mo_480408

namespace OMA.P_mo_480408
open Finset

lemma diff_mem (S : Finset ℤ) {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) :
    a - b ∈ threeDiff S := by
  exact ⟨a,ha,a,ha,a,ha,b,hb,a,ha,a,ha,by ring⟩

lemma block_mem {B : ℕ} {S : Finset ℤ} {z : ℤ} (h : z ∈ blowupSet B S) :
    ∃ k ∈ S, ∃ r : ℤ, 1 ≤ r ∧ r ≤ (B : ℤ) ∧ z = 7 * (B : ℤ) * k + r := by
  rcases Finset.mem_biUnion.mp h with ⟨k,hk,hh⟩
  rcases Finset.mem_image.mp hh with ⟨r,hr,hrz⟩
  exact ⟨k,hk,r,(Finset.mem_Icc.mp hr).1,(Finset.mem_Icc.mp hr).2,hrz.symm⟩

lemma separated (B : ℤ) (hB : 1 ≤ B) (k l r s : ℤ)
    (hkl : k ≠ l) (hr : 1 ≤ r ∧ r ≤ B) (hs : 1 ≤ s ∧ s ≤ B) :
    7*B*k+r ≠ 7*B*l+s := by
  intro he
  rcases lt_or_gt_of_ne hkl with h | h
  · have hm := mul_le_mul_of_nonneg_left (show k+1 ≤ l by omega) (show 0 ≤ 7*B by omega)
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left (show l+1 ≤ k by omega) (show 0 ≤ 7*B by omega)
    nlinarith

lemma lifting (B : ℕ) (S : Finset ℤ) (m : ℤ) (hB : 1 ≤ B) (hm : m ∉ threeDiff S) :
    (blowupSet B S).card = B * S.card ∧
    ∀ x : ℤ, 7 * (B : ℤ) * m - 4 * (B : ℤ) - 2 ≤ x →
      x ≤ 7 * (B : ℤ) * m + 4 * (B : ℤ) + 2 → x ∉ threeDiff (blowupSet B S) := by
  have bpos : 1 ≤ (B : ℤ) := by exact_mod_cast hB
  constructor
  · unfold blowupSet
    rw [Finset.card_biUnion]
    · have hc (k : ℤ) : ((Finset.Icc (1 : ℤ) (B : ℤ)).image
          fun r => 7 * (B : ℤ) * k + r).card = B := by
        rw [Finset.card_image_of_injective _ (by intro a b hab; exact add_left_cancel hab), Int.card_Icc]
        simp
      simp_rw [hc]
      simp [Nat.mul_comm]
    · intro k hk l hl hkl
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      rcases Finset.mem_image.mp hz with ⟨r,hr,he⟩
      rcases Finset.mem_image.mp hz' with ⟨s,hs,he'⟩
      exact separated B bpos k l r s hkl (Finset.mem_Icc.mp hr) (Finset.mem_Icc.mp hs) (he.trans he'.symm)
  · intro x hx hy h
    rcases h with ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,hx'⟩
    rcases block_mem ha with ⟨ka,hka,ra,ra₁,ra₂,rfl⟩
    rcases block_mem hb with ⟨kb,hkb,rb,rb₁,rb₂,rfl⟩
    rcases block_mem hc with ⟨kc,hkc,rc,rc₁,rc₂,rfl⟩
    rcases block_mem hd with ⟨kd,hkd,rd,rd₁,rd₂,rfl⟩
    rcases block_mem he with ⟨ke,hke,re,re₁,re₂,rfl⟩
    rcases block_mem hf with ⟨kf,hkf,rf,rf₁,rf₂,rfl⟩
    let k := ka+kb+kc-(kd+ke+kf)
    have hk : k ∈ threeDiff S := ⟨ka,hka,kb,hkb,kc,hkc,kd,hkd,ke,hke,kf,hkf,rfl⟩
    have hne : k ≠ m := fun h => hm (h ▸ hk)
    have hx'' : x = 7*(B : ℤ)*k + (ra+rb+rc-rd-re-rf) := by dsimp [k]; linear_combination hx'
    rcases lt_or_gt_of_ne hne with h | h
    · have hh := mul_le_mul_of_nonneg_left (show k+1 ≤ m by omega) (show 0 ≤ 7*(B:ℤ) by omega)
      nlinarith
    · have hh := mul_le_mul_of_nonneg_left (show m+1 ≤ k by omega) (show 0 ≤ 7*(B:ℤ) by omega)
      nlinarith

lemma list_cover (ys : List ℤ) (L : ℤ) (hL : 1 ≤ L)
    (hp : ∀ y ∈ ys, 0 < y)
    (hj : ∀ (i : ℕ) (hi : i < ys.length), ys[i] ≤ 2 * (ys.take i).sum + L) :
    ∀ g : ℤ, g ≤ ys.sum → -ys.sum ≤ g+L-1 →
      ∃ x : ℤ, g ≤ x ∧ x ≤ g+L-1 ∧
        ∃ cs : List ℤ, cs.length = ys.length ∧
          (∀ c ∈ cs, c = -1 ∨ c = 0 ∨ c = 1) ∧
          x = (List.zipWith (· * ·) cs ys).sum := by
  induction ys using List.reverseRecOn with
  | nil =>
    intro g hg he
    exact ⟨0,by simpa using hg,by simpa using he,[],rfl,by simp,rfl⟩
  | append_singleton ys y ih =>
    have hp' : ∀ a ∈ ys, 0 < a := fun a ha => hp a (by simp [ha])
    have hy : 0 < y := hp y (by simp)
    have hj' : ∀ (i : ℕ) (hi : i < ys.length), ys[i] ≤ 2*(ys.take i).sum+L := by
      intro i hi
      have hh := hj i (by simp; omega)
      rw [List.getElem_append_left hi, List.take_append_of_le_length (Nat.le_of_lt hi)] at hh
      exact hh
    have hstep : y ≤ 2*ys.sum + L := by
      simpa using hj ys.length (by simp)
    have ht : 0 ≤ ys.sum := List.sum_nonneg (fun a ha => (hp' a ha).le)
    intro g hg he
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at hg he
    have aux (c : ℤ) (hc : c = -1 ∨ c = 0 ∨ c = 1)
        (h₁ : g-c*y ≤ ys.sum) (h₂ : -ys.sum ≤ g-c*y+L-1) :
        ∃ x : ℤ, g ≤ x ∧ x ≤ g+L-1 ∧
          ∃ cs : List ℤ, cs.length = (ys++[y]).length ∧
          (∀ a ∈ cs, a = -1 ∨ a = 0 ∨ a = 1) ∧
          x = (List.zipWith (· * ·) cs (ys++[y])).sum := by
      obtain ⟨x,hx,hx',cs,hcs,hval,hrep⟩ := ih hp' hj' (g-c*y) h₁ h₂
      refine ⟨x+c*y,by linarith,by linarith,cs++[c],by simp [hcs],?_,?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with hh | hh
        · exact hval a hh
        · have he : a = c := by simpa using hh
          simpa [he] using hc
      · rw [List.zipWith_append hcs, List.sum_append]
        simpa [hrep]
    by_cases h₁ : g ≤ ys.sum-y
    · exact aux (-1) (by simp) (by linarith) (by linarith)
    by_cases h₂ : g ≤ ys.sum
    · exact aux 0 (by simp) (by linarith) (by linarith)
    · exact aux 1 (by simp) (by linarith) (by linarith)

lemma subset_cover (A : Finset ℤ) (L : ℤ) (hL : 1 ≤ L)
    (hp : ∀ a ∈ A, 0 < a ∧ a ≤ L) :
    ∀ g : ℤ, g ≤ ∑ a ∈ A, a → 0 ≤ g+L-1 →
       ∃ U : Finset ℤ, U ⊆ A ∧ g ≤ ∑ a ∈ U, a ∧ ∑ a ∈ U, a ≤ g+L-1 := by
  induction A using Finset.induction_on with
  | empty =>
    intro g hg he
    exact ⟨∅,by simp,by simpa using hg,by simpa using he⟩
  | @insert a A ha ih =>
    have hpa := hp a (by simp)
    have hp' : ∀ x ∈ A, 0 < x ∧ x ≤ L := fun x hx => hp x (by simp [hx])
    intro g hg he
    rw [Finset.sum_insert ha] at hg
    by_cases hz : g ≤ 0
    · exact ⟨∅,by simp,by simpa using hz,by simpa using he⟩
    by_cases hT : g ≤ ∑ x ∈ A, x
    · obtain ⟨U,hU,h₁,h₂⟩ := ih hp' g hT he
      exact ⟨U,hU.trans (Finset.subset_insert _ _),h₁,h₂⟩
    · obtain ⟨U,hU,h₁,h₂⟩ := ih hp' (g-a) (by linarith) (by linarith)
      have haU : a ∉ U := fun h => ha (hU h)
      exact ⟨insert a U,Finset.insert_subset_insert a hU,by rw [Finset.sum_insert haU]; linarith,
        by rw [Finset.sum_insert haU]; linarith⟩

end OMA.P_mo_480408

open OMA.P_mo_480408

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_480408.main := by
  refine ⟨?_,?_,?_,lifting,?_,?_,?_,?_⟩
  · intro S
    refine ⟨fun _ a ha b hb => diff_mem S ha hb,?_⟩
    intro z
    constructor <;> rintro ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,h⟩ <;>
      exact ⟨d,hd,e,he,f,hf,a,ha,b,hb,c,hc,by linarith⟩
  · intro S g L hg hL hgap a d r hd hdL hap hsize
    let n := (g-1)/d+1
    have hnlo : g ≤ n*d := by
      dsimp [n]
      have := Int.lt_ediv_add_one_mul_self (g-1) (show 0 < d by omega)
      omega
    have hnhi : n*d ≤ g+L-1 := by
      dsimp [n]
      have := Int.ediv_mul_le (g-1) (show d ≠ 0 by omega)
      nlinarith
    have hn : 0 ≤ n := by
      have := Int.ediv_nonneg (show 0 ≤ g-1 by omega) (show 0 ≤ d by omega)
      dsimp [n]; omega
    have hnR : n ≤ 3*((r:ℤ)-1) := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right (show 3*((r:ℤ)-1)+1 ≤ n by omega) (show 0 ≤ d by omega)
      nlinarith
    let R := (r:ℤ)-1
    let i := min n R
    let j := min (n-i) R
    let k := n-i-j
    have hi : 0 ≤ i ∧ i ≤ R := by dsimp [i,R]; omega
    have hj : 0 ≤ j ∧ j ≤ R := by dsimp [j]; omega
    have hk : 0 ≤ k ∧ k ≤ R := by dsimp [k,j,i,R]; omega
    have step (t : ℤ) (ht : 0 ≤ t ∧ t ≤ R) : a+t*d ∈ S := by
      have htr : t.toNat < r := by dsimp [R] at ht; omega
      simpa [Int.toNat_of_nonneg ht.1] using hap t.toNat htr
    have ha := step 0 (by dsimp [R]; omega)
    exact hgap (n*d) hnlo hnhi
      ⟨_,step i hi,_,step j hj,_,step k hk,_,ha,_,ha,_,ha,by dsimp [k]; ring⟩
  · intro S N g L hg hL hS hgap
    constructor
    · let T := S.image (fun s => s+g)
      have hc : T.card = S.card := Finset.card_image_of_injective _ (by intro x y h; exact add_right_cancel h)
      have hd : Disjoint S T := by
        apply Finset.disjoint_left.mpr
        intro x hx hT
        rcases Finset.mem_image.mp hT with ⟨y,hy,he⟩
        change y+g=x at he
        exact hgap g le_rfl (by omega) (by rw [show g = x-y by omega]; exact diff_mem S hx hy)
      have hs : S ∪ T ⊆ Finset.Icc (1:ℤ) ((N:ℤ)+g) := by
        intro x hx
        apply Finset.mem_Icc.mpr
        rcases Finset.mem_union.mp hx with h | h
        · have := hS x h; omega
        · rcases Finset.mem_image.mp h with ⟨y,hy,rfl⟩
          have := hS y hy; omega
      have hh := Finset.card_le_card hs
      rw [Finset.card_union_of_disjoint hd,hc] at hh
      have hh' : ((S.card+S.card:ℕ):ℤ) ≤ ((Finset.Icc (1:ℤ) ((N:ℤ)+g)).card:ℤ) := by exact_mod_cast hh
      simp only [Int.card_Icc] at hh'
      omega
    · intro s hs hsn
      let T := Finset.Icc (s+g) (s+g+L-1)
      have hd : Disjoint S T := by
        apply Finset.disjoint_left.mpr
        intro x hx hT
        have h := Finset.mem_Icc.mp hT
        exact hgap (x-s) (by omega) (by omega) (diff_mem S hx hs)
      have hsub : S ∪ T ⊆ Finset.Icc (1:ℤ) (N:ℤ) := by
        intro x hx
        apply Finset.mem_Icc.mpr
        rcases Finset.mem_union.mp hx with h | h
        · exact hS x h
        · have hh := Finset.mem_Icc.mp h
          have := hS s hs
          omega
      have hh := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd] at hh
      have hh' : ((S.card+T.card:ℕ):ℤ) ≤ ((Finset.Icc (1:ℤ) (N:ℤ)).card:ℤ) := by exact_mod_cast hh
      push_cast at hh'
      dsimp [T] at hh'
      simp only [Int.card_Icc] at hh'
      omega
  · intro B K hB hK
    let U := (Finset.range K).image (fun j : ℕ => 7*(j:ℤ))
    have hm : (1:ℤ) ∉ threeDiff U := by
      rintro ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,h⟩
      rcases Finset.mem_image.mp ha with ⟨i,hi,rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j,hj,rfl⟩
      rcases Finset.mem_image.mp hc with ⟨k,hk,rfl⟩
      rcases Finset.mem_image.mp hd with ⟨l,hl,rfl⟩
      rcases Finset.mem_image.mp he with ⟨m,hm,rfl⟩
      rcases Finset.mem_image.mp hf with ⟨n,hn,rfl⟩
      omega
    have huv := lifting B U 1 hB hm
    have hcard : U.card = K := by
      dsimp [U]
      rw [Finset.card_image_of_injective _ (by intro i j h; change 7*(i:ℤ)=7*(j:ℤ) at h; omega),Finset.card_range]
    refine ⟨blowupSet B U,?_,by rw [huv.1,hcard],?_⟩
    · intro s hs
      rcases block_mem hs with ⟨u,hu,r,hr,hr',rfl⟩
      rcases Finset.mem_image.mp hu with ⟨j,hj,rfl⟩
      have hj' := Finset.mem_range.mp hj
      have hb : 0 ≤ (B:ℤ) := by positivity
      have h₁ := mul_nonneg hb (show 0 ≤ (j:ℤ) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (show (j:ℤ)+1 ≤ (K:ℤ) by omega) hb
      exact ⟨by nlinarith,by nlinarith⟩
    · intro x hx hy
      exact huv.2 x (by linarith) (by linarith)
  · intro ys L hL hp hj g hg he
    exact list_cover ys L hL hp hj g (by linarith) (by linarith)
  · intro Y g L hg hL hgap
    by_contra! h
    let A := Y.filter (fun y => 0 < y ∧ y ≤ L)
    have hp : ∀ a ∈ A, 0 < a ∧ a ≤ L := fun a ha => (Finset.mem_filter.mp ha).2
    obtain ⟨U,hU,h₁,h₂⟩ := subset_cover A L hL hp g (by dsimp [A]; linarith) (by omega)
    apply hgap _ h₁ h₂
    have hUY : U ⊆ Y := hU.trans (Finset.filter_subset _ _)
    refine ⟨fun y => if y ∈ U then 1 else 0,?_,?_⟩
    · intro y hy
      by_cases hh : y ∈ U <;> simp [hh]
    · simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hUY]
  · intro Y₁ Y₂ L hL hp hd
    dsimp at hd ⊢
    intro x hx hy
    rintro ⟨a,ha,rfl⟩
    let T := ∑ y ∈ Y₁, y
    let D := 2*T+L+1
    let A := ∑ y ∈ Y₁, a y*y
    let C := ∑ y ∈ Y₂ \ Y₁, a y*y
    have hu : Y₁ ∪ Y₂ = Y₁ ∪ (Y₂ \ Y₁) := by ext; simp
    have hs : ∑ y ∈ Y₁ ∪ Y₂, a y*y = A+C := by
      rw [hu,Finset.sum_union (Finset.disjoint_sdiff)]
    have hab (y : ℤ) (hy : y ∈ Y₁) : -(y:ℤ) ≤ a y*y ∧ a y*y ≤ y := by
      have hh := hp y hy
      rcases ha y (Finset.mem_union_left _ hy) with h | h | h <;> rw [h] <;> simp <;> omega
    have hA : -T ≤ A ∧ A ≤ T := by
      constructor
      · dsimp [T,A]; rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun y hy => (hab y hy).1
      · exact Finset.sum_le_sum fun y hy => (hab y hy).2
    have hT : 0 ≤ T := Finset.sum_nonneg hp
    have hD : D ∣ C := Finset.dvd_sum fun y hy =>
      dvd_mul_of_dvd_right (hd y (Finset.mem_sdiff.mp hy).1) _
    obtain ⟨k,hk⟩ := hD
    change T+1 ≤ _ at hx
    change _ ≤ T+L at hy
    rw [hs,hk] at hx hy
    by_cases hkp : 1 ≤ k
    · have hh := mul_le_mul_of_nonneg_left hkp (show 0 ≤ D by dsimp [D]; omega)
      dsimp [D] at hh hx hy
      nlinarith
    · have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ D by dsimp [D]; omega) (show k ≤ 0 by omega)
      linarith
