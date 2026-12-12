-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Quantum.Algebra.AndersonWeippertQuditControlledOrder

open D5.S3.Quantum.Algebra.WeylCliffordDescent

private theorem displacement_eq (p : ℕ) [NeZero p] (a b : ZMod p) :
    AndersonWeippertQuditOrder.displacement p a b =
      D5.S3.Quantum.Algebra.WeylDisplacement.displacement p a b := by
  rfl

private theorem pauli_eq (p : ℕ) [NeZero p] (n : ℕ) :
    AndersonWeippertQuditOrder.pauli p n = pauli p n := by
  apply Set.ext
  intro A
  simp only [AndersonWeippertQuditOrder.pauli, pauli, Set.mem_setOf_eq,
    D5.S3.Quantum.Recovery.ProductPrefixRigidity.productMap, displacement_eq]

private theorem hierarchy_mem_upstream (p : ℕ) [NeZero p] (n : ℕ) :
    ∀ (k : ℕ) {V : Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ},
      V ∈ AndersonWeippertQuditOrder.cliffordHierarchy p n k →
      V ∈ cliffordHierarchy p n k
  | 0, _, hV => (show False from hV).elim
  | 1, _, hV => by
      simpa only [AndersonWeippertQuditOrder.cliffordHierarchy, cliffordHierarchy,
        pauli_eq] using hV
  | k + 2, _, hV => by
      simp only [AndersonWeippertQuditOrder.cliffordHierarchy, Set.mem_setOf_eq,
        pauli_eq] at hV
      simp only [cliffordHierarchy, Set.mem_setOf_eq]
      refine ⟨hV.1, ?_⟩
      intro P hP
      exact hierarchy_mem_upstream p n (k + 1) (hV.2 P hP)

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp n
  letI : NeZero p := ⟨hp.ne_zero⟩
  intro U hU hHierarchy
  obtain ⟨k, hk⟩ := hHierarchy
  refine D5.S3.Quantum.Algebra.AndersonWeippertQuditControlledOrder.result
    p hp n U hU ⟨k, ?_⟩
  change AndersonWeippertQuditOrder.controlled p U ∈ cliffordHierarchy p (n + 1) k
  exact hierarchy_mem_upstream p (n + 1) k hk
