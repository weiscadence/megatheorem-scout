namespace Nat
/-- Catalan. -/
theorem catalan_conjecture {a b p q : ℕ} (ha : 1 < a) (hb : 1 < b) (hp : 1 < p) (hq : 1 < q)
    (h : a ^ p = b ^ q + 1) : a = 3 ∧ b = 2 ∧ p = 2 ∧ q = 3 := by
  sorry

theorem add_comm' (x y : ℕ) : x + y = y + x := by omega
private theorem hidden : 1 = 1 := rfl
end Nat
