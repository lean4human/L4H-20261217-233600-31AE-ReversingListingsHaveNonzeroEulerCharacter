-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Poset.MitrovicConjectureFiveOneRefutation

/-- Refutation of Mitrović's Conjecture 5.1, arXiv:2504.20975v1, p. 23. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  have sameClaim : wishpool_target_prop =
      D5.S3.Combinatorics.Poset.MitrovicConjectureFiveOneRefutation.claim := by
    with_unfolding_all rfl
  rw [sameClaim]
  exact D5.S3.Combinatorics.Poset.MitrovicConjectureFiveOneRefutation.result
