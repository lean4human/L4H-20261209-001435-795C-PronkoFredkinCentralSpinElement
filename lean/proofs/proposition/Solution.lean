import Target
import Complete

theorem wishpool_solution : wishpool_target_prop :=
  Fredkin.frozen_of_cartan_surjective
    (fun N hN => Fredkin.physical_cartan_surjective N (by omega))
