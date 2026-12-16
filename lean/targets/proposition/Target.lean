import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Order.Lattice.Nat

abbrev E605 (d : ℕ) := Fin d → ℝ
abbrev Forms605 (d n : ℕ) := Fin n → (E605 d →ₗ[ℝ] ℝ)

def simple605 {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ) : Prop :=
  (∀ i, a i ≠ 0) ∧
  (∀ T : Finset (Fin n), T.card = d → ∃! x : E605 d, ∀ i ∈ T, a i x = b i) ∧
  (∀ T : Finset (Fin n), T.card = d+1 → ¬ ∃ x : E605 d, ∀ i ∈ T, a i x = b i)

def region605 {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (s : Fin n → Bool) : Set (E605 d) :=
  {x | ∀ i, if s i then a i x ≤ b i else b i ≤ a i x}

def bounded605 {d : ℕ} (P : Set (E605 d)) : Prop :=
  ∃ r : ℝ, ∀ x ∈ P, ∀ j, |x j| ≤ r

noncomputable def cells605 {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun s =>
    (∃ x : E605 d, ∀ i, if s i then a i x < b i else b i < a i x) ∧
    bounded605 (region605 a b s)

def wishpool_target_prop : Prop :=
  ∀ d n : ℕ, 1 ≤ d → d+1 ≤ n →
    ∀ (a : Forms605 d n) (b : Fin n → ℝ), simple605 a b →
      (cells605 a b).card = Nat.choose (n-1) d