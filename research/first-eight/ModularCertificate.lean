import Mathlib

open Nat

def powWithFuel (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | _+1, 0 => 1 % n
  | fuel+1, k+1 =>
    let b := powWithFuel n a fuel ((k+1)/2)
    if (k+1) % 2 = 0 then (b*b)%n else (b*b*a)%n

theorem powWithFuel_eq (n a fuel k : ℕ) (enough : k < 2^fuel) :
    powWithFuel n a fuel k = a ^ k % n := by
  induction fuel generalizing k with
  | zero =>
    have hk : k = 0 := by simpa using enough
    subst k
    rfl
  | succ fuel ih =>
    cases k with
    | zero => simp [powWithFuel]
    | succ k =>
      have hf : (k+1)/2 < 2^fuel := by
        rw [pow_succ] at enough
        omega
      rw [powWithFuel, ih _ hf]
      by_cases h : (k+1) % 2 = 0
      · simp only [h, ite_true, Nat.mul_mod_mod, Nat.mod_mul_mod]
        rw [← pow_add]
        congr 2
        omega
      · rw [ite_eq_right h]
        let y := a ^ ((k+1)/2)
        have hm : (y % n * (y % n)) * a % n = y * y * a % n := by
          calc
            _ = ((y % n * (y % n)) % n) * a % n := by
              rw [Nat.mod_mul_mod]
            _ = (y * y % n) * a % n := by
              have step : (y % n * (y % n)) % n = (y * y) % n := by
                simp only [Nat.mul_mod_mod, Nat.mod_mul_mod]
              rw [step]
            _ = y * y * a % n := by rw [Nat.mod_mul_mod]
        rw [hm]
        dsimp [y]
        rw [← pow_add, ← pow_succ]
        congr 2
        omega
theorem ModCertificate.prime (n a : ℕ) (xs : List ℕ) (hn : 1 < n)
    (prod : xs.prod = n - 1) (primes : ∀ q ∈ xs, q.Prime)
    (fuel : ℕ) (enough : n - 1 < 2^fuel)
    (fermat : powWithFuel n a fuel (n-1) = 1)
    (close : ∀ q ∈ xs, powWithFuel n a fuel ((n-1)/q) ≠ 1) :
    n.Prime := by
  let : NeZero n := ⟨by omega⟩
  apply lucas_primality n (a : ZMod n)
  · rw [← Nat.cast_pow, show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by exact (Nat.cast_one (R := ZMod n)).symm, ZMod.natCast_eq_natCast_iff']
    simpa [powWithFuel_eq n a fuel _ enough, Nat.mod_eq_of_lt hn] using fermat
  · intro q hq hd he
    have mem : q ∈ xs := by
      rw [← prod] at hd
      obtain ⟨r,hr,hqr⟩ := (hq.prime.dvd_prod_iff).mp hd
      have eq := (Nat.prime_dvd_prime_iff_eq hq (primes r hr)).mp hqr
      simpa [eq] using hr
    apply close q mem
    rw [← Nat.cast_pow, show (1 : ZMod n) = ((1 : ℕ) : ZMod n) by exact (Nat.cast_one (R := ZMod n)).symm, ZMod.natCast_eq_natCast_iff'] at he
    have bound : (n-1)/q < 2^fuel := (Nat.div_le_self _ _).trans_lt enough
    simpa [powWithFuel_eq n a fuel _ bound, Nat.mod_eq_of_lt hn] using he

#print axioms ModCertificate.prime
