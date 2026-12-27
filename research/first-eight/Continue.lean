import Target
import Mathlib
namespace Rotondo
open Finset
theorem available {a : ℕ → ℕ} {i : ℕ} (h : paulovicPrefix a i) (B : ℕ) :
    ∃ c > B, paulovicEligible a i c := by
  let P := ((List.range i).map a).prod
  have w : 0 < P := by
    apply List.prod_pos
    intro x hx
    obtain ⟨k,r,rfl⟩ := List.mem_map.mp hx
    have := (h k (List.mem_range.mp r)).1.1
    omega
  let M := (range i).sup a
  have cop : P.Coprime (P+1) := by simp
  obtain ⟨p,l,q,e⟩ := Nat.forall_exists_prime_gt_and_modEq (P+(P+1)+M+B)
    (show P+1 ≠ 0 by omega) cop
  have u : P+1 ∣ p-P := (Nat.modEq_iff_dvd' (by omega : P ≤ p)).mp e.symm
  refine ⟨p-P,by omega,by omega,?_,?_,?_⟩
  · intro g
    rcases (Nat.dvd_prime g).mp u with v|v <;> omega
  · intro j r
    have z : a j ≤ M := le_sup (f := a) (mem_range.mpr r)
    omega
  change (P+(p-P)).Prime
  rwa [Nat.add_sub_of_le (by omega : P ≤ p)]

lemma choice_exists {a : ℕ → ℕ} {i : ℕ} (h : paulovicPrefix a i) :
    ∃ c, paulovicEligible a i c ∧ ∀ m, paulovicEligible a i m → c ≤ m := by
  classical
  obtain ⟨x,_,l⟩ := available h 0
  have e : ∃ c, paulovicEligible a i c := ⟨x,l⟩
  exact ⟨Nat.find e,Nat.find_spec e,fun _ g => Nat.find_min' e g⟩

lemma transfer {a b : ℕ → ℕ} {i : ℕ} (e : ∀ j < i, a j = b j) (c : ℕ) :
    paulovicEligible a i c ↔ paulovicEligible b i c := by
  have t : (List.range i).map a = (List.range i).map b :=
    List.map_congr_left fun j r => e j (List.mem_range.mp r)
  unfold paulovicEligible
  rw [t]
  have w : (∀ j < i, a j < c) ↔ ∀ j < i, b j < c := by
    exact forall_congr' fun j => forall_congr' fun l => by rw [e j l]
  rw [w]

theorem extend {a : ℕ → ℕ} {i : ℕ} (h : paulovicPrefix a i) :
    ∃ b : ℕ → ℕ, paulovicPrefix b (i+1) ∧ ∀ j < i, b j = a j := by
  obtain ⟨c,u,v⟩ := choice_exists h
  let b := Function.update a i c
  have e : ∀ j < i, b j = a j := fun j l => Function.update_of_ne l.ne _ _
  refine ⟨b,?_,e⟩
  intro j r
  by_cases z : j = i
  · subst j
    have y : b i = c := Function.update_self ..
    rw [y]
    exact ⟨(transfer e c).mpr u,fun m w => v m ((transfer e m).mp w)⟩
  have t : j < i := by omega
  have f : ∀ k < j, b k = a k := fun k l => e k (by omega)
  rw [e j t]
  exact ⟨(transfer f _).mpr (h j t).1,fun m w => (h j t).2 m ((transfer f m).mp w)⟩
end Rotondo
