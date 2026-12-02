import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1

/-!
Second reduction of the all-shifts case.  It separates the constructive orbit-closure
argument from the genuinely difficult case in which every nonzero vector is cyclic.
-/

namespace OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1

open scoped lp
open InvariantSubspaceProblem

def H1 : Prop :=
  ∀ (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) (x : ℓ²(ℕ, ℂ)),
    x ≠ 0 →
      let W := (Submodule.span ℂ (Set.range (fun n : ℕ => (T ^ n) x))).topologicalClosure
      W ≠ ⊤ → Nonempty (ClosedInvariantSubspace T)

def H2 : Prop :=
  ∀ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ),
    (∀ z : ℂ, Function.Injective (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∧
      DenseRange (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))) →
    (∀ x : ℓ²(ℕ, ℂ), x ≠ 0 →
      (Submodule.span ℂ (Set.range (fun n : ℕ => (T ^ n) x))).topologicalClosure = ⊤) →
    Nonempty (ClosedInvariantSubspace T)

theorem main : H1 → H2 → OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1.H2 := by
  intro properOrbit cyclicCase T hshift
  by_cases hx : ∃ x : ℓ²(ℕ, ℂ),
      x ≠ 0 ∧
        (Submodule.span ℂ (Set.range (fun n : ℕ => (T ^ n) x))).topologicalClosure ≠ ⊤
  · obtain ⟨x, hx0, hxW⟩ := hx
    exact properOrbit T x hx0 hxW
  · apply cyclicCase T hshift
    intro x hx0
    by_contra hW
    exact hx ⟨x, hx0, hW⟩

end OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1
