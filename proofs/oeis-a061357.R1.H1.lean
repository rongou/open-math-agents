import OMAReductions.R_oeis_a061357_R1

namespace GoldbachCheck

def ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,61,67,73]

def test (n : ℕ) := ps.all fun p => Nat.blt n (p*p) || n%p != 0

theorem sound {n : ℕ} (lo : 1<n) (hi : n<2025) (ok : test n=true) : n.Prime := by
  by_contra h
  have sq := Nat.minFac_sq_le_self (by omega) h
  have pm := Nat.minFac_prime (by omega : n≠1)
  have b : n.minFac<45 := by nlinarith
  have table : ∀ j : Fin 45, j.val.Prime → j.val∈ps := by decide +kernel
  have hit := List.all_eq_true.mp ok _ (table ⟨_,b⟩ pm)
  simp only [Bool.or_eq_true,Nat.blt_eq,bne_iff_ne] at hit
  rcases hit with hit|hit
  · nlinarith
  · exact hit (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

set_option maxRecDepth 6000 in
theorem finite : ((List.range 1000).all fun i => ps.any fun p =>
    Nat.blt p (i+4) && test (2*(i+4)-p))=true := by decide +kernel

end GoldbachCheck

open GoldbachCheck in
theorem OMA.solution : OMA.R_oeis_a061357_R1.H1 := by
  intro n lo hi
  have h := List.all_eq_true.mp finite (n-4) (List.mem_range.mpr (by omega))
  rw [show n-4+4=n by omega] at h
  obtain ⟨p,mem,ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,Nat.blt_eq] at ok
  obtain ⟨lt,cert⟩ := ok
  have primes : ∀ q ∈ ps, q.Prime := by decide +kernel
  have hp := primes p mem
  have hq := sound (by omega) (by omega) cert
  exact ⟨n-p,by omega,by have := hp.pos; omega,by rwa [show n-(n-p)=p by omega],
    by rwa [show n+(n-p)=2*n-p by omega]⟩
