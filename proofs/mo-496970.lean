import OMAStatements.S_mo_496970
import Mathlib

namespace HolomorphicTests
open MeasureTheory Complex OMA.S_mo_496970
private noncomputable def gap (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2*|t|)
private lemma bound (μ ν : ProbabilityMeasure ℝ) : BddAbove (Set.range (gap μ ν)) := by
  refine ⟨2,?_⟩;rintro _ ⟨t,rfl⟩
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h : 1≤Real.exp (2*|t|) := Real.one_le_exp (by positivity)
  have A : ‖charFun (μ : Measure ℝ) t‖ ≤ 1 := norm_charFun_le_one t
  have B : ‖charFun (ν : Measure ℝ) t‖ ≤ 1 := norm_charFun_le_one t
  linarith [norm_sub_le (charFun (μ : Measure ℝ) t) (charFun (ν : Measure ℝ) t)]
private lemma below (μ ν : ProbabilityMeasure ℝ) (t : ℝ) : gap μ ν t ≤ fourierDist μ ν :=
  le_ciSup (bound μ ν) t

theorem metric_test : (type_of% @OMA.S_mo_496970.main) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro μ ν; exact (show 0≤gap μ ν 0 by unfold gap;positivity).trans (below _ _ 0)
  · intro μ ν; constructor
    · intro eq
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext_of_charFun
      funext t
      have h:=below μ ν t
      rw [eq] at h
      have h0 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ ≤ 0 := by
        simpa using (div_le_iff₀ (Real.exp_pos (2*|t|))).mp h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    · rintro rfl; simp [fourierDist]
  · intro μ ν;unfold fourierDist;congr 1;funext t;rw [norm_sub_rev]
  · intro μ ν ξ
    apply ciSup_le;intro t
    have H:=norm_sub_le_norm_sub_add_norm_sub (charFun (μ:Measure ℝ) t)
      (charFun (ν:Measure ℝ) t) (charFun (ξ:Measure ℝ) t)
    calc
      _ ≤ gap μ ν t + gap ν ξ t := by
        unfold gap; rw [←add_div];exact div_le_div_of_nonneg_right H (Real.exp_pos _).le
      _ ≤ _ := add_le_add (below _ _ _) (below _ _ _)
  · intro n C μ ν hn hC hμ hν h
    apply ciSup_le;intro t
    let f : ℂ → ℂ := fun z=>Complex.exp ((t:ℂ)*z*I)
    have entire : Differentiable ℂ f := by dsimp [f];fun_prop
    have B (z : ℂ) (hz : z∈Metric.ball (0:ℂ) 2) : ‖f z‖ ≤ Real.exp (2*|t|) := by
      have small : ‖z‖ < 2 := by simpa using hz
      rw [show ‖f z‖ = Real.exp (((t:ℂ)*z*I).re) by exact Complex.norm_exp _]
      apply Real.exp_le_exp.mpr
      simp only [mul_I_re,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
      calc
        -(t*z.im) ≤ |t*z.im| := neg_le_abs _
        _ = |t| * |z.im| := abs_mul _ _
        _ ≤ _ := by rw [mul_comm 2];gcongr;exact (Complex.abs_im_le_norm _).trans small.le
    have A:=h f _ entire.differentiableOn B
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    simpa [charFun_apply_real,f] using A
end HolomorphicTests

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := HolomorphicTests.metric_test
