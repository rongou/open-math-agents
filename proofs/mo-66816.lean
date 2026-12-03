import OMAStatements.S_mo_66816
import Mathlib

open OMA.S_mo_66816

private lemma localLin (k : ℕ) (a b : Fin k → ℕ) (l : ℕ) (hl : Nat.Prime l) (hk : k < l) (hc : ∀ i, Nat.Coprime (a i) (b i)) : ∃ t : ℕ, ∀ i, ¬ l ∣ a i*t^1+b i := by
  classical
  letI : Fact l.Prime := ⟨hl⟩
  let s := Finset.univ.image (fun i : Fin k => -(b i : ZMod l) / (a i : ZMod l))
  have hh : s.card < (Finset.univ : Finset (ZMod l)).card := by
    simp only [Finset.card_univ, ZMod.card]; exact lt_of_le_of_lt (Finset.card_image_le.trans_eq (Finset.card_fin k)) hk
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  refine ⟨z.val, fun i hd => ?_⟩
  have eqn := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at eqn
  rw [ZMod.natCast_zmod_val] at eqn
  simp only [pow_one] at eqn
  by_cases ha : (a i : ZMod l) = 0
  · rw [ha, zero_mul, zero_add] at eqn
    exact hl.not_dvd_one (by simpa [(hc i).gcd_eq_one] using Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp ha) ((ZMod.natCast_eq_zero_iff _ _).mp eqn))
  · apply hz
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply (div_eq_iff ha).mpr
    linear_combination -eqn

theorem OMA.solution : type_of% @OMA.S_mo_66816.main := by
  intro h
  constructor
  · intro n hn B
    let a : Fin 2 → ℕ := ![1,n]
    let b : Fin 2 → ℕ := ![n,1]
    have hc (i : Fin 2) : 0 < a i ∧ 0 < b i ∧ Nat.Coprime (a i) (b i) ∧ ((2:ℕ) = 1 ∨ (2:ℕ) = 2) := by fin_cases i <;> simp [a,b] <;> omega
    have loc (l : ℕ) (hl : Nat.Prime l) : ∃ t : ℕ, ∀ i, ¬ l ∣ a i*t^2+b i := by
      by_cases hd : l ∣ n
      · refine ⟨1, fun i => ?_⟩; fin_cases i <;> simp [a,b, Nat.add_comm, Nat.dvd_add_right hd, hl.not_dvd_one]
      · refine ⟨0, fun i => ?_⟩; fin_cases i <;> simp [a,b,hd,hl.not_dvd_one]
    obtain ⟨x,hx,hp⟩ := h 2 a b (fun _ => 2) hc loc (B+1)
    have h1 := hp 0; have h2 := hp 1
    simp [a,b] at h1 h2
    have hh : 1 < x^2 := by nlinarith
    have lt : x^2+n < 1+n*x^2 := by nlinarith [Nat.mul_lt_mul_of_pos_right hn (show 0 < x^2-1 by omega), Nat.mul_sub n (x^2) 1, Nat.sub_add_cancel (show 1 ≤ x^2 by omega)]
    exact ⟨_,_,by nlinarith [hh],hn,lt.ne,h1,by simpa [Nat.add_comm] using h2,x,1,by omega,by decide,by simp,by simp⟩
  · intro k
    let x (i : Fin k) := (i.val+2)*(k+1).factorial
    let M := ((k+2)*(k+1).factorial)^2
    have xb (i : Fin k) : (x i)^2 ≤ M := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : i.val+2 ≤ k+2)) 2
    have xp (i : Fin k) : 1 < x i := by dsimp [x]; nlinarith [Nat.factorial_pos (k+1)]
    let C := 2*M+3
    let a : Fin (k+1) → ℕ := Fin.cases 1 (fun i => x i ^ 2)
    let b : Fin (k+1) → ℕ := Fin.cases C (fun i => (C-x i^2)*x i^2+1)
    have hc (i : Fin (k+1)) : 0 < a i ∧ 0 < b i ∧ Nat.Coprime (a i) (b i) ∧ ((1:ℕ)=1 ∨ (1:ℕ)=2) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [a,b,C]
      · simp [a,b,Nat.mul_comm]; exact pow_pos (by have := xp j; omega) _
    have loc (l : ℕ) (hl : Nat.Prime l) : ∃ t : ℕ, ∀ i, ¬ l ∣ a i*t^1+b i := by
      by_cases hh : k+1 < l
      · exact localLin _ _ _ _ hl hh (fun i => (hc i).2.2.1)
      · refine ⟨(C+1)*l+1-C, fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [a,b,Fin.cases_zero,pow_one,one_mul]; rw [Nat.sub_add_cancel (by nlinarith [hl.two_le] : C ≤ (C+1)*l+1), Nat.dvd_add_right (dvd_mul_left l (C+1))]; exact hl.not_dvd_one
        · have hd : l ∣ x j := dvd_mul_of_dvd_right (Nat.dvd_factorial hl.pos (by omega)) _
          have hs : l ∣ x j^2 := dvd_pow hd (by decide)
          simp only [a,b,Fin.cases_succ,pow_one]; rw [← Nat.add_assoc, Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hs _))]; exact hl.not_dvd_one
    obtain ⟨t,ht,hh⟩ := h _ a b (fun _ => 1) hc loc 0
    let p := t+C
    let n (i : Fin k) := p-x i^2
    let q (i : Fin k) := 1+n i*x i^2
    have hn (i : Fin k) : n i + x i^2 = p := Nat.sub_add_cancel (by dsimp [p,C]; have := xb i; omega)
    have big (i : Fin k) : M+1 < n i := by have := hn i; have := xb i; dsimp [p,C] at *; omega
    have hp : Nat.Prime p := by simpa [p,a,b] using hh 0
    have inj : Function.Injective (fun i => x i^2) := by intro i j he; apply Fin.ext; dsimp [x] at he; have hf := Nat.factorial_pos (k+1); nlinarith [Nat.pow_left_injective (by decide : 2 ≠ 0) he]
    refine ⟨p,hp,q,n,?_,?_,?_⟩
    · intro i j he
      apply inj
      have hni := hn i; have hnj := hn j; have bi := big i; have bj := xb j
      change 1+n i*x i^2 = 1+n j*x j^2 at he
      have eqn : ((x i^2:ℕ):ℤ) * (n i - (x j^2 : ℤ)) = (x j^2 : ℤ) * (n i - (x j^2 : ℤ)) := by zify at he hni hnj; push_cast at *; nlinarith [congrArg (fun z : ℤ => z*(x j:ℤ)^2) (hni.trans hnj.symm)]
      exact_mod_cast (mul_right_cancel₀ (by exact sub_ne_zero.mpr (by exact_mod_cast (show n i ≠ x j^2 by omega))) eqn)
    · intro i j he; apply inj; change x i^2 = x j^2; have hi := hn i; have hj := hn j; omega
    · intro i
      have hi := hn i; have hbig := big i; have hx := xp i
      have sub : C-x i^2+x i^2=C := Nat.sub_add_cancel (by dsimp [C]; have := xb i; omega)
      have eqn : n i = t+(C-x i^2) := by dsimp [p] at hi; omega
      refine ⟨by omega, ?_,hp,?_,x i,1,by omega,by decide,by simp; omega,by simp [q]⟩
      · dsimp [q]; have hxx : 1 < x i^2 := by nlinarith
        intro he; nlinarith [Nat.mul_lt_mul_of_pos_right (show 1 < n i by omega) (show 0 < x i^2-1 by omega), Nat.mul_sub (n i) (x i^2) 1, Nat.sub_add_cancel (show 1 ≤ x i^2 by omega)]
      · simpa [a,b,q,eqn,add_mul,mul_add,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hh i.succ
