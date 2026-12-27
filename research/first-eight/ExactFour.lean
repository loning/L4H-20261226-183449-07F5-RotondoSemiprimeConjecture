import Target
import Continue
import Unique
import ModularCertificate

open Nat

namespace Rotondo

abbrev certified (p sup : ℕ) (ds : List ℕ) : Prop :=
  ∀ i : Fin ds.length,
    let c := sup + i.val + 1
    let d := ds.get i
    if d = 1 then c.Prime else 1 < d ∧ d < p+c ∧ d ∣ p+c

theorem rejected {p s : ℕ} {ds : List ℕ} (h : certified p s ds)
    (c : ℕ) (lo : s < c) (hi : c ≤ s+ds.length) :
    c.Prime ∨ ¬ (p+c).Prime := by
  let i : Fin ds.length := ⟨c-s-1,by omega⟩
  have eq : s+i.val+1=c := by dsimp [i]; omega
  have h := h i
  dsimp only at h
  rw [eq] at h
  by_cases q : ds.get i = 1
  · rw [ite_eq_left q] at h
    exact .inl h
  · have h : 1 < ds.get i ∧ ds.get i < p+c ∧ ds.get i ∣ p+c := by rw [ite_eq_right q] at h; exact h
    right
    intro hp
    rcases (Nat.dvd_prime hp).mp h.2.2 with he|he <;> omega

def vals : List ℕ := [4,9,25,77]

def recorded (i : ℕ) : ℕ := vals[i]?.getD 0

def Step (i : ℕ) : Prop :=
  paulovicEligible recorded i (recorded i) ∧
    ∀ c : ℕ, paulovicEligible recorded i c → recorded i ≤ c

theorem verifyStep (i c p s : ℕ) (ds : List ℕ)
    (choice : recorded i = c) (prod : ((List.range i).map recorded).prod = p)
    (hc : 1 < c) (hn : ¬ c.Prime)
    (hprev : ∀ j < i, recorded j < c)
    (hlo : ∀ d, paulovicEligible recorded i d → s < d)
    (bound : s+ds.length+1 = c)
    (hp : (p+c).Prime) (rej : certified p s ds) :
    Step i := by
  unfold Step
  rw [choice]
  refine ⟨⟨hc,hn,hprev,by rw [prod]; exact hp⟩,?_⟩
  intro x hx
  by_contra! ht
  have xl := hlo x hx
  obtain ⟨h1,h2,h3,h4⟩ := hx
  rw [prod] at h4
  exact (rejected rej x xl (by omega)).elim h2 (fun he => he h4)


theorem sumPrime0 : Nat.Prime 5 := by
  apply ModCertificate.prime (fuel := 8) 5 2 [2, 2] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl
    all_goals norm_num
  · decide
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl
    all_goals decide +kernel

theorem step0 : Step 0 := by
  apply verifyStep 0 4 1 1
    [1, 1]
  · decide
  · decide
  · decide
  · norm_num
  · intro j hj
    omega
  · intro x hx
    exact hx.1
  · decide
  · exact sumPrime0
  · decide +kernel

theorem sumPrime1 : Nat.Prime 13 := by
  apply ModCertificate.prime (fuel := 8) 13 2 [2, 2, 3] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    all_goals norm_num
  · decide
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl
    all_goals decide +kernel

theorem step1 : Step 1 := by
  apply verifyStep 1 9 4 4
    [1, 2, 1, 2]
  · decide
  · decide
  · decide
  · norm_num
  · intro j hj
    interval_cases j
    decide
  · intro x hx
    exact hx.2.2.1 0 (by decide)
  · decide
  · exact sumPrime1
  · decide +kernel

theorem sumPrime2 : Nat.Prime 61 := by
  apply ModCertificate.prime (fuel := 8) 61 2 [2, 2, 3, 5] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals norm_num
  · decide
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals decide +kernel

theorem step2 : Step 2 := by
  apply verifyStep 2 25 36 9
    [2, 1, 2, 1, 2, 3, 2, 1, 2, 1, 2, 3, 2, 1, 2]
  · decide
  · decide
  · decide
  · norm_num
  · intro j hj
    interval_cases j <;> decide
  · intro x hx
    exact hx.2.2.1 1 (by decide)
  · decide
  · exact sumPrime2
  · decide +kernel

private lemma not_prime_of_witness {n : ℕ} (d : ℕ) (lo : 1 < d) (hi : d < n) (hd : d ∣ n) :
    ¬ Nat.Prime n := by
  intro hn
  rcases (Nat.dvd_prime hn).mp hd with h|h <;> omega

private theorem fourth_misses (c : ℕ) (lo : 25 < c) (hi : c < 77) :
    c.Prime ∨ ¬ (900+c).Prime := by
  interval_cases c
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 29)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 31)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 5 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 37)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 41)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 43)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 47)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 13 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 53)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 5 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 59)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 61)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 5 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 67)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 71)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inl (by norm_num : Nat.Prime 73)
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 3 (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_witness 2 (by decide) (by decide) (by decide))

theorem step3 : Step 3 := by
  have before : ((List.range 3).map recorded).prod = 900 := by decide
  have choice : recorded 3 = 77 := by decide
  unfold Step
  rw [choice]
  refine ⟨⟨by decide,by norm_num,?_,?_⟩,?_⟩
  · intro j hj
    interval_cases j <;> decide
  · rw [before]
    norm_num
  · intro c hc
    by_contra! hi
    have lo := hc.2.2.1 2 (by decide)
    change 25 < c at lo
    have hp := hc.2.2.2
    rw [before] at hp
    exact (fourth_misses c lo hi).elim hc.2.1 (fun e => e hp)

theorem exactFour : paulovicPrefix recorded 4 := by
  intro i hi
  interval_cases i
  · exact step0
  · exact step1
  · exact step2
  · exact step3

theorem anyPrefixAgrees {a : ℕ → ℕ} {i : ℕ} (hi : i < 4)
    (h : paulovicPrefix a (i+1)) : a i = recorded i :=
  agree h (fun j hj => exactFour j (by omega)) i (by omega)

#print axioms anyPrefixAgrees

end Rotondo
