import Mathlib

open scoped BigOperators

/-- The standard primitive root used in the qudit clock. -/
noncomputable def AndersonWeippertQuditOrder.root (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

/-- The cyclic shift on the computational basis of one qudit. -/
def AndersonWeippertQuditOrder.shift (p : ℕ) [NeZero p] : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.circulant (fun i => if i = 1 then 1 else 0)

/-- The diagonal clock on the computational basis of one qudit. -/
noncomputable def AndersonWeippertQuditOrder.clock (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal (fun i => AndersonWeippertQuditOrder.root p ^ i.val)

/-- The Weyl word formed by a shift power followed in the product by a clock power. -/
noncomputable def AndersonWeippertQuditOrder.displacement (p : ℕ) [NeZero p]
    (a b : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  AndersonWeippertQuditOrder.shift p ^ a.val * AndersonWeippertQuditOrder.clock p ^ b.val

/-- Tensor products of Weyl words with a unit-modulus scalar. -/
def AndersonWeippertQuditOrder.pauli (p : ℕ) [NeZero p] (n : ℕ) :
    Set (Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ) :=
  {A | ∃ (c : ℂ) (a b : Fin n → ZMod p), ‖c‖ = 1 ∧
    A = c • ((fun i j => ∏ t : Fin n,
      AndersonWeippertQuditOrder.displacement p (a t) (b t) (i t) (j t)) :
        Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ)}

/-- The hierarchy starts with the Pauli set at level one. -/
def AndersonWeippertQuditOrder.cliffordHierarchy (p : ℕ) [NeZero p] (n : ℕ) :
    ℕ → Set (Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ)
  | 0 => ∅
  | 1 => AndersonWeippertQuditOrder.pauli p n
  | k + 2 => {V | V ∈ Matrix.unitaryGroup (Fin n → ZMod p) ℂ ∧
      ∀ P ∈ AndersonWeippertQuditOrder.pauli p n,
        V * P * star V ∈ AndersonWeippertQuditOrder.cliffordHierarchy p n (k + 1)}

/-- Coordinate zero controls the application of the target gate in block one. -/
def AndersonWeippertQuditOrder.controlled (p : ℕ) [NeZero p] {n : ℕ}
    (U : Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ) :
    Matrix (Fin (n + 1) → ZMod p) (Fin (n + 1) → ZMod p) ℂ :=
  fun i j => if i 0 = j 0 then
      (if i 0 = 1 then U (Fin.tail i) (Fin.tail j)
        else (1 : Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ) (Fin.tail i) (Fin.tail j))
    else 0

/-- Finite hierarchy membership forces prime-power order of the target matrix. -/
def wishpool_target_prop : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (n : ℕ),
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ∀ U : Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n → ZMod p) ℂ →
      (∃ k, AndersonWeippertQuditOrder.controlled p U ∈
        AndersonWeippertQuditOrder.cliffordHierarchy p (n + 1) k) →
      ∃ m : ℕ, orderOf U = p ^ m
