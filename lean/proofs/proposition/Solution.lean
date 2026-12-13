-- trureturing-ref: 5899f80e361159176a2db212fc67c6bbe82c8514
import Target
import ActionGraph.Count
import ActionGraph.Shift

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  exact ⟨ActionGraph.countGraph n, ActionGraph.subtreeGraph n⟩
