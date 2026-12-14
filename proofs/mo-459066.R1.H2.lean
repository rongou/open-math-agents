import OMAReductions.R_mo_459066_R1
import Mathlib.RingTheory.Ideal.Quotient.Operations

open NumberField IsDedekindDomain

theorem OMA.solution : OMA.R_mo_459066_R1.H2 := by
  classical
  intro K _ _ S _
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (α := 𝓞 K)
  let v₀ : HeightOneSpectrum (𝓞 K) :=
    ⟨I, hI.isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K)⟩
  let T := insert v₀ S
  choose π hπ using fun v : T => v.val.intValuation_exists_uniformizer
  let J (v : T) : Ideal (𝓞 K) := v.val.asIdeal ^ 2
  have hJ : Pairwise (fun v w => IsCoprime (J v) (J w)) := by
    intro v w hvw
    exact v.val.isCoprime_pow_of_ne w.val (fun he => hvw (Subtype.ext he)) 2 2
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hJ π
  have hval (v : T) : v.val.intValuation a = WithZero.exp (-1 : ℤ) := by
    rw [← hπ v]
    apply Valuation.map_eq_of_sub_lt
    rw [hπ v]
    apply lt_of_le_of_lt ((v.val.intValuation_le_pow_iff_mem (a - π v) 2).mpr (ha v))
    rw [WithZero.exp_lt_exp]
    norm_num
  have hlocal (v : T) (b : v.val.adicCompletion K) :
      b ^ 2 ≠ algebraMap K (v.val.adicCompletion K) (algebraMap (𝓞 K) K a) := by
    intro hb
    let w : Valuation (v.val.adicCompletion K) (WithZero (Multiplicative ℤ)) := Valued.v
    have hv : w (algebraMap K (v.val.adicCompletion K) (algebraMap (𝓞 K) K a)) =
        WithZero.exp (-1 : ℤ) := by
      change Valued.v ((algebraMap (𝓞 K) K a : K) : v.val.adicCompletion K) = _
      rw [IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe,
        v.val.valuation_of_algebraMap, hval v]
    have hpow := congrArg w hb
    rw [map_pow, hv] at hpow
    have hlog := congrArg (WithZero.log : WithZero (Multiplicative ℤ) → ℤ) hpow
    rw [WithZero.log_pow, WithZero.log_exp, two_nsmul] at hlog
    omega
  refine ⟨algebraMap (𝓞 K) K a, ?_, ?_⟩
  · intro b hb
    let v : T := ⟨v₀, Finset.mem_insert_self _ _⟩
    exact hlocal v (algebraMap K (v.val.adicCompletion K) b) (by rw [← map_pow, hb])
  · intro v hv b
    exact hlocal ⟨v, Finset.mem_insert_of_mem hv⟩ b
