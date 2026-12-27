import ModularCertificate

open Nat

theorem prime_69623 : Nat.Prime 69623 := by
  apply ModCertificate.prime (fuel := 48) 69623 5 [2,7,4973] (by decide) (by decide)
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

#print axioms prime_69623

theorem prime_22384613 : Nat.Prime 22384613 := by
  apply ModCertificate.prime (fuel := 48) 22384613 2 [2,2,23,243311] (by decide) (by decide)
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

#print axioms prime_22384613

theorem prime_15959721571 : Nat.Prime 15959721571 := by
  apply ModCertificate.prime (fuel := 48) 15959721571 2 [2,3,5,13,397,103079] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num
  · decide
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

#print axioms prime_15959721571

theorem prime_13900916731721 : Nat.Prime 13900916731721 := by
  apply ModCertificate.prime (fuel := 48) 13900916731721 3 [2,2,2,5,7127,48761459] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num
  · decide
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide +kernel

#print axioms prime_13900916731721
