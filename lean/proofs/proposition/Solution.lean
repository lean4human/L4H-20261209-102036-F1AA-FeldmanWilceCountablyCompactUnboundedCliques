-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Topology.StoneCech.SectionClosedGraph

open Set D5.S3.Topology.StoneCech.SectionClosedGraph

theorem wishpool_solution : wishpool_target_prop := by
  let A := Σ n : ℕ, Fin (n + 1)
  let q : A → ℕ := Sigma.fst
  have fibre_eq_range (b : ℕ) :
      q ⁻¹' ({b} : Set ℕ) = Set.range (Sigma.mk b : Fin (b + 1) → A) := by
    ext a
    constructor
    · intro ha
      rcases a with ⟨n, i⟩
      change n = b at ha
      subst n
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      rfl
  have finite_fibres (b : ℕ) : (q ⁻¹' ({b} : Set ℕ)).Finite := by
    rw [fibre_eq_range]
    exact Set.finite_range _
  have unbounded_fibres (n : ℕ) : ∃ b : ℕ, n ≤ (q ⁻¹' ({b} : Set ℕ)).ncard := by
    refine ⟨n, ?_⟩
    have block_injective : Function.Injective (Sigma.mk n : Fin (n + 1) → A) := by
      intro i j h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [fibre_eq_range, Set.ncard_range_of_injective block_injective, Nat.card_fin]
    exact Nat.le_succ n
  obtain ⟨Y, _, _, _, _, _, hcompact, hclosed, hfinite, hsizes⟩ :=
    exists_countablyCompact_closed_fibreGraph q finite_fibres unbounded_fibres
  refine ⟨principalExtension Y, inferInstance, inferInstance, hcompact,
    fibreGraph q Y, hclosed, hfinite, ?_⟩
  rintro ⟨N, hbound⟩
  obtain ⟨K, _, hclique, hcard⟩ := hsizes (N + 1)
  have hle := hbound K hclique
  rw [hcard] at hle
  exact Nat.not_succ_le_self N hle
