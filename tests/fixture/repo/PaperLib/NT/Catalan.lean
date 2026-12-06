import PaperLib.Meta.Megatheorem

namespace Nat

/-- **Mihăilescu's theorem**.
Reference: P. Mihăilescu, J. Reine Angew. Math. 572 (2004), doi 10.1515/crll.2004.048. -/
megatheorem mihailescu_catalan {X Y m n : ℕ} (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m) (hn : 1 < n)
    (heq : X ^ m = Y ^ n + 1) : X = 3 ∧ Y = 2 ∧ m = 2 ∧ n = 3

-- megatheorem fake_in_comment : False

@[megatheorem_corollary]
theorem catalan_iff {X Y m n : ℕ} : X ^ m = Y ^ n + 1 ↔ True := by
  exact mihailescu_catalan

end Nat

axiom choice_like : ∀ (α : Type), Nonempty α → α
