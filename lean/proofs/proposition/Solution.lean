import Target
import ArrangementCount

theorem wishpool_solution : wishpool_target_prop := by
  intro d n dp dn a b hs
  exact Arrangement.table_count n d dp (by omega) a b hs
