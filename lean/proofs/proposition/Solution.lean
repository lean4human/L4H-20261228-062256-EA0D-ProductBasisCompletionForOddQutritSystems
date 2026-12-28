import Target
import Span
import Project

open Tiles

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ hn A hA hB
  obtain ⟨i,hi⟩ := hA
  obtain ⟨j,hj⟩ := hB
  rintro ⟨v,hv,ho⟩
  have h k := (hv k).2.1
  obtain ⟨a,ha⟩ := expandOnes h (fun k => (hv k).1) ho
  have ne : pin i false ≠ center n := by
    intro e
    have := congrFun e i
    simp [pin,center] at this
  have nonpos : (combine v a (pin i false)).re ≤ 0 := by
    rw [combine,Complex.re_sum]
    apply Finset.sum_nonpos
    intro k _
    exact signedTerm (scale_pos (hv k).1)
      (Nat.cast_nonneg (Fintype.card (HszWord n))) (coefficient h ho ha k)
      (fun hc => pinValue hn hi hj (h k) (hv k).2.2 hc false)
  rw [ha _ ne,Complex.one_re] at nonpos
  exact (not_le_of_gt zero_lt_one) nonpos
