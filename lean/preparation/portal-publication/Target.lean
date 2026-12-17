import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Order.Defs.Unbundled

/-! Stefan Mitrović, Linear function of a poset, arXiv:2504.20975v1,
Section 5, Conjecture 5.1. The partial order is transported along the listing.
A cut is indexed by the zero-based position it follows. The definitions below
retain the block compatibility of the pinned Trureturing statement. -/

universe u

private abbrev MitrovicFiveOneCuts (n : ℕ) := Finset (Fin (n - 1))

private def mitrovicFiveOneSameBlock {n : ℕ}
    (T : MitrovicFiveOneCuts n) (i j : Fin n) : Prop :=
  ∀ c ∈ T, (i.val ≤ c.val ↔ j.val ≤ c.val)

private abbrev MitrovicFiveOneBlockPosition {n : ℕ}
    (T : MitrovicFiveOneCuts n) (a : Fin n) :=
  {i : Fin n // mitrovicFiveOneSameBlock T a i}

private abbrev MitrovicFiveOneInducedBlock {n : ℕ} {α : Type u}
    (ω : Fin n ≃ α) (T : MitrovicFiveOneCuts n) (a : Fin n) :=
  {x : α // mitrovicFiveOneSameBlock T a (ω.symm x)}

/-- Restrict the listing to a consecutive block and its induced subposet. -/
private def mitrovicFiveOneBlockListing {n : ℕ} {α : Type u}
    (ω : Fin n ≃ α) (T : MitrovicFiveOneCuts n) (a : Fin n) :
    MitrovicFiveOneBlockPosition T a ≃ MitrovicFiveOneInducedBlock ω T a where
  toFun i := ⟨ω i.val, by simpa only [Equiv.symm_apply_apply] using i.property⟩
  invFun x := ⟨ω.symm x.val, x.property⟩
  left_inv i := Subtype.ext (ω.symm_apply_apply i.val)
  right_inv x := Subtype.ext (ω.apply_symm_apply x.val)

/-- Every consecutive induced block is listed in a linear extension. -/
private def mitrovicFiveOneCompatible {n : ℕ} {α : Type u}
    (r : α → α → Prop) (ω : Fin n ≃ α) (T : MitrovicFiveOneCuts n) : Prop :=
  ∀ (a : Fin n) (i j : MitrovicFiveOneBlockPosition T a), i.val < j.val →
    ¬ r (mitrovicFiveOneBlockListing ω T a j).val (mitrovicFiveOneBlockListing ω T a i).val

private noncomputable def mitrovicFiveOneCompatibleCuts {n : ℕ} {α : Type u}
    (r : α → α → Prop) (ω : Fin n ≃ α) : Finset (MitrovicFiveOneCuts n) :=
  @Finset.filter _ (mitrovicFiveOneCompatible r ω) (Classical.decPred _) Finset.univ

private def mitrovicFiveOneMinimal {n : ℕ}
    (F : Finset (MitrovicFiveOneCuts n)) (T : MitrovicFiveOneCuts n) : Prop :=
  T ∈ F ∧ ∀ U : MitrovicFiveOneCuts n, U ⊆ T → U ∈ F → T ⊆ U

/-- Every internal cut occurs in some inclusion-minimal compatible cut set. -/
private def mitrovicFiveOneReversing {n : ℕ}
    (F : Finset (MitrovicFiveOneCuts n)) : Prop :=
  ∀ c : Fin (n - 1), ∃ T : MitrovicFiveOneCuts n, mitrovicFiveOneMinimal F T ∧ c ∈ T

private def mitrovicFiveOneSignedSum {n : ℕ}
    (F : Finset (MitrovicFiveOneCuts n)) : ℤ :=
  ∑ T ∈ F, (-1 : ℤ) ^ (n - 1 - T.card)

/-- The full universal claim of Conjecture 5.1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [IsPartialOrder (Fin n) r],
    mitrovicFiveOneReversing (mitrovicFiveOneCompatibleCuts r (Equiv.refl (Fin n))) →
      mitrovicFiveOneSignedSum (mitrovicFiveOneCompatibleCuts r (Equiv.refl (Fin n))) ≠ 0
