import Continue
import Unused
namespace Rotondo

theorem agree {n : ℕ} {a b : ℕ → ℕ} (u : paulovicPrefix a n) (v : paulovicPrefix b n) :
    ∀ i < n, a i = b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro l
    have e : ∀ j < i, a j = b j := fun j w => ih j w (by omega)
    exact le_antisymm ((u i l).2 _ ((transfer e _).mpr (v i l).1))
      ((v i l).2 _ ((transfer e _).mp (u i l).1))

theorem all_lengths (n : ℕ) : ∃ a, paulovicPrefix a n := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun i r => by omega⟩
  | succ n ih =>
    obtain ⟨a,u⟩ := ih
    obtain ⟨b,v,_⟩ := extend u
    exact ⟨b,v⟩

noncomputable def infinite (i : ℕ) := (all_lengths (i+1)).choose i
theorem unlimited (n : ℕ) : paulovicPrefix infinite n := by
  let b := (all_lengths n).choose
  have v : paulovicPrefix b n := (all_lengths n).choose_spec
  have e : ∀ i < n, infinite i = b i := by
    intro i l
    have w : paulovicPrefix b (i+1) := fun j r => v j (by omega)
    exact agree (all_lengths (i+1)).choose_spec w i (by omega)
  intro i l
  have t : ∀ j < i, infinite j = b j := fun j r => e j (by omega)
  rw [e i l]
  exact ⟨(transfer t _).mpr (v i l).1,fun c h => (v i l).2 c ((transfer t _).mp h)⟩

theorem sufficient
    (w : ∀ i, ∃ r, infinite i < r^3 ∧
      ∀ p : ℕ, p.Prime → p < r → ∃ j < i, p ∣ infinite j) :
    ∀ (a : ℕ → ℕ) (i : ℕ), paulovicPrefix a (i+1) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a i = p*q := by
  intro a i h
  obtain ⟨r,b,t⟩ := w i
  rw [agree h (unlimited _) i (by omega)]
  exact small (unlimited _) t b
end Rotondo
