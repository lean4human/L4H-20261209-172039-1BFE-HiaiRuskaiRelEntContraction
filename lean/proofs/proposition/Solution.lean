import Target
import Contraction

theorem wishpool_solution : wishpool_target_prop := by
  intro d e hd _ Φ hΦ
  let : NeZero d := ⟨hd.ne'⟩
  exact RelativeContraction.contraction hΦ
