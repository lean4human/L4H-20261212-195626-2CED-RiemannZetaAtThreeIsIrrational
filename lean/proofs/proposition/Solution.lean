import Target
import Azurite.Theory.Apery.Theorem

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨x, hx, hirr⟩ := Azurite.Apery.irrational_riemannZeta_three
  exact ⟨x, hirr, hx⟩
