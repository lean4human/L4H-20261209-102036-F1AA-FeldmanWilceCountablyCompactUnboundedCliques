-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Topology.StoneCech.SectionClosedGraph

open Set D5.S3.Topology.StoneCech.SectionClosedGraph

theorem wishpool_solution : wishpool_target_prop := by
  let A := Σ n : ℕ, Fin (n + 1)
  let q : A → ℕ := Sigma.fst
  let block (b : ℕ) (i : Fin (b + 1)) : A :=
    @Sigma.mk ℕ (fun n => Fin (n + 1)) b i
  have fibre_eq_range (b : ℕ) :
      q ⁻¹' ({b} : Set ℕ) = Set.range (block b) := by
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
    rw [fibre_eq_range b]
    exact Set.finite_range _
  have unbounded_fibres (n : ℕ) : ∃ b : ℕ, n ≤ (q ⁻¹' ({b} : Set ℕ)).ncard := by
    refine ⟨n, ?_⟩
    have block_injective : Function.Injective (block n) := by
      intro i j hij
      apply Fin.ext
      exact congrArg (fun a : A => a.2.val) hij
    rw [fibre_eq_range n, Set.ncard_range_of_injective block_injective, Nat.card_fin]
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
