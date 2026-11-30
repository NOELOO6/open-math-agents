import OMAReductions.R_mo_103359_R1
namespace Feldman
open Filter Topology Real

theorem difference (p q : ℕ → ℝ) (α : ℝ)
    (hq : Tendsto q atTop atTop) (hp : Tendsto p atTop atTop)
    (horder : ∀ i, 1 < q i ∧ q i ≤ p i)
    (hgap : Tendsto (fun i => (p i-q i)/log (q i)) atTop (𝓝 α)) :
    Tendsto (fun i => p i/log (p i)-q i/log (q i)) atTop (𝓝 α) := by
  let gap (i : ℕ) := (p i-q i)/log (q i)
  let ratio (i : ℕ) := p i/q i
  let err (i : ℕ) := gap i-(p i/log (p i)-q i/log (q i))
  have hratio : Tendsto ratio atTop (𝓝 1) := by
    have hlog : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
      simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).add (hgap.mul (hlog.comp hq))
    simp only [mul_zero,add_zero] at hh
    apply hh.congr
    intro i
    dsimp [ratio]
    have hqi := (horder i).1
    have hqn : q i ≠ 0 := by linarith
    have hl : log (q i) ≠ 0 := (log_pos hqi).ne'
    field_simp
    <;> ring
  have hupper : Tendsto (fun i => ratio i*gap i/log (p i)) atTop (𝓝 0) := by
    exact (hratio.mul hgap).div_atTop (tendsto_log_atTop.comp hp)
  have bounds (i : ℕ) : 0 ≤ err i ∧ err i ≤ ratio i*gap i/log (p i) := by
    obtain ⟨hq1,hqp⟩ := horder i
    have hq0 : 0 < q i := by linarith
    have hp0 : 0 < p i := hq0.trans_le hqp
    have hlq := log_pos hq1
    have hlp := log_pos (hq1.trans_le hqp)
    have hratio0 := div_pos hp0 hq0
    have hlog0 : 0 ≤ log (p i/q i) := log_nonneg ((one_le_div hq0).mpr hqp)
    have hlog1 := log_le_sub_one_of_pos hratio0
    have hform : err i=p i*log (p i/q i)/(log (p i)*log (q i)) := by
      rw [log_div hp0.ne' hq0.ne']
      dsimp [err,gap]
      field_simp
      <;> ring
    rw [hform]
    refine ⟨div_nonneg (mul_nonneg hp0.le hlog0) (mul_nonneg hlp.le hlq.le),?_⟩
    calc
      _ ≤ p i*(p i/q i-1)/(log (p i)*log (q i)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 hp0.le) (mul_nonneg hlp.le hlq.le)
      _ = _ := by dsimp [ratio,gap]; field_simp <;> ring
  have herr : Tendsto err atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun i => (bounds i).1) (fun i => (bounds i).2)
  have hfinal := hgap.sub herr
  simp only [sub_zero] at hfinal
  apply hfinal.congr
  intro i
  dsimp [err,gap]
  ring
end Feldman

theorem OMA.solution : OMA.R_mo_103359_R1.H2 := Feldman.difference
