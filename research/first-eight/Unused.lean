import Target
import Mathlib
namespace Rotondo
lemma avoid {a : ℕ → ℕ} {i p : ℕ} (h : paulovicPrefix a (i+1)) (hp : p.Prime)
    (d : p ∣ a i) {j : ℕ} (l : j < i) : ¬ p ∣ a j := by
  intro f
  obtain ⟨⟨b,c,_,g⟩,_⟩ := h i (by omega)
  have u : p ∣ ((List.range i).map a).prod :=
    dvd_trans f (List.dvd_prod (List.mem_map.mpr ⟨j,List.mem_range.mpr l,rfl⟩))
  have e := (Nat.prime_dvd_prime_iff_eq hp g).mp (dvd_add u d)
  have v : p ≤ a i := Nat.le_of_dvd (by omega) d
  have t : 0 < ((List.range i).map a).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨k,r,rfl⟩ := List.mem_map.mp hx
    have := (h k (by have := List.mem_range.mp r;omega)).1.1
    omega
  omega

lemma coprime {a : ℕ → ℕ} {n i j : ℕ} (h : paulovicPrefix a n) (l : i < j)
    (u : j < n) : Nat.Coprime (a i) (a j) := by
  apply Nat.coprime_of_dvd'
  intro p hp b d
  have g : paulovicPrefix a (j+1) := fun k r => h k (by omega)
  exact (avoid g hp d l b).elim

theorem small {a : ℕ → ℕ} {i r : ℕ} (h : paulovicPrefix a (i+1))
    (u : ∀ p : ℕ, p.Prime → p < r → ∃ j < i, p ∣ a j)
    (b : a i < r^3) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a i = p*q := by
  have bound (p : ℕ) (hp : p.Prime) (d : p ∣ a i) : r ≤ p := by
    by_contra! l
    obtain ⟨j,w,e⟩ := u p hp l
    exact avoid h hp d w e
  obtain ⟨⟨l,c,_,_⟩,_⟩ := h i (by omega)
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show a i ≠ 1 by omega)
  have v := bound p hp d
  obtain ⟨m,e⟩ := d
  have t : 0 < m := Nat.pos_of_ne_zero fun z => by rw [z,mul_zero] at e;omega
  have q : m ≠ 1 := by rintro rfl;rw [mul_one] at e;exact c (e.symm ▸ hp)
  refine ⟨p,m,hp,?_,e⟩
  by_contra f
  have w := Nat.minFac_sq_le_self t f
  have y := bound _ (Nat.minFac_prime q) (by rw [e];exact dvd_mul_of_dvd_right (Nat.minFac_dvd m) p)
  have z := Nat.mul_le_mul v (le_trans (Nat.pow_le_pow_left y 2) w)
  rw [← e] at z
  nlinarith
end Rotondo
