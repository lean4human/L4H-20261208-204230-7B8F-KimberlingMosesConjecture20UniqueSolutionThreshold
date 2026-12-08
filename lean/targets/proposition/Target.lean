import Mathlib.Data.Int.Basic

/-- A solution of (17) in Kimberling and Moses, with sequences indexed from zero. -/
structure KimberlingMosesComplementarySolution
    (u v : Int) (k : Nat) (c : Int) (p : (Nat → Nat) × (Nat → Nat)) : Prop where
  a_positive : ∀ n, 0 < p.1 n
  b_positive : ∀ n, 0 < p.2 n
  a_increasing : ∀ ⦃i j : Nat⦄, i < j → p.1 i < p.1 j
  b_increasing : ∀ ⦃i j : Nat⦄, i < j → p.2 i < p.2 j
  disjoint : ∀ i j, p.1 i ≠ p.2 j
  covers : ∀ x, 0 < x → (∃ i, p.1 i = x) ∨ (∃ j, p.2 j = x)
  first_b : p.2 0 = 1
  equation : ∀ n, (p.1 n : Int) = u * (p.2 n : Int) + v * (p.2 (n + k) : Int) + c

/-- Exactly one ordered pair of sequences satisfies the complementary equation. -/
def kimberlingMosesUniqueSolution (u v : Int) (k : Nat) (c : Int) : Prop :=
  ∃ p, KimberlingMosesComplementarySolution u v k c p ∧
    ∀ q, KimberlingMosesComplementarySolution u v k c q → q = p

/-- Kimberling and Moses, Conjecture 20, printed p. 17, with parameters from (17). -/
def wishpool_target_prop : Prop :=
  ∀ (u v c : Int) (k : Nat), 1 ≤ u → u ≤ v → 1 ≤ k →
    (kimberlingMosesUniqueSolution u v k c ↔ 2 - u - v + (k : Int) - v * (k : Int) ≤ c)
