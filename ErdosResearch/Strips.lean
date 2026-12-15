import Mathlib

/-!
# Erdős 203. Simultaneous one-dimensional covers and periodic strips

The multipliers are shared by both covers. Only pairs with at least one exponent
divisible by the common period are covered by the final theorem.
-/

namespace Erdos203Strips

def seed : ℕ := 3875802247650203751249553655258410522486759637612459128651713010810003014883
def Q : ℕ := 1185948708557049072906101635849889150663453158261702345903956405334045605385

def multiplier (j : ℕ) := (6 * Q) * j + seed
def period : ℕ := Nat.totient Q

def Row (a n i d : ℕ) : Prop :=
  1 < d ∧ d < seed ∧ d ∣ Q ∧ a ^ n % d = 1 % d ∧ (a ^ i * seed + 1) % d = 0

instance (a n i d : ℕ) : Decidable (Row a n i d) := by unfold Row; infer_instance

def tab2 : List ℕ :=
  [13, 31, 7, 5, 331, 7, 31, 5, 7, 257, 41, 5, 13, 17, 7, 5,
   31, 7, 11, 5, 7, 17, 151, 5, 13, 257, 7, 5, 11, 7, 41, 5,
   7, 673, 331, 5, 13, 17, 7, 5, 241, 7, 1321, 5, 7, 17, 31, 5,
   11, 97, 7, 5, 151, 7, 61, 5, 7, 257, 11, 5, 13, 17, 7, 5,
   241, 7, 31, 5, 7, 17, 41, 5, 13, 257, 7, 5, 31, 7, 11, 5,
   7, 31, 151, 5, 13, 17, 7, 5, 11, 7, 41, 5, 7, 17, 331, 5,
   13, 97, 7, 5, 61681, 7, 1321, 5, 7, 257, 31, 5, 11, 17, 7, 5,
   151, 7, 61, 5, 7, 17, 11, 5, 13, 31, 7, 5, 331, 7, 31, 5,
   7, 673, 41, 5, 13, 17, 7, 5, 31, 7, 11, 5, 7, 17, 151, 5,
   13, 97, 7, 5, 11, 7, 41, 5, 7, 257, 331, 5, 13, 17, 7, 5,
   241, 7, 1321, 5, 7, 17, 31, 5, 11, 257, 7, 5, 151, 7, 61, 5,
   7, 673, 11, 5, 13, 17, 7, 5, 241, 7, 31, 5, 7, 17, 41, 5,
   13, 97, 7, 5, 31, 7, 11, 5, 7, 31, 151, 5, 13, 17, 7, 5,
   11, 7, 41, 5, 7, 17, 331, 5, 13, 151, 7, 5, 61681, 7, 1321, 5,
   7, 673, 31, 5, 11, 17, 7, 5, 151, 7, 61, 5, 7, 17, 11, 5]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem check2 : ∀ i : Fin 240, Row 2 240 i.val (tab2.getD i.val 0) := by
  decide +kernel

def tab3 : List ℕ :=
  [13, 5, 298801, 13, 7, 5, 11, 73, 4561, 5, 7, 11, 13, 5, 271, 13,
   7, 5, 13, 61, 41, 5, 7, 4561, 13, 5, 11, 13, 7, 5, 13, 11,
   42521761, 5, 7, 1181, 11, 5, 4561, 13, 7, 5, 13, 73, 41, 5, 7, 47763361,
   13, 5, 26050081, 11, 7, 5, 13, 73, 11, 5, 7, 61, 13, 5, 6481, 13,
   7, 5, 11, 73, 41, 5, 7, 11, 13, 5, 271, 13, 7, 5, 13, 61,
   241, 5, 7, 4561, 13, 5, 11, 13, 7, 5, 13, 11, 41, 5, 7, 1181,
   11, 5, 4561, 13, 7, 5, 13, 73, 271, 5, 7, 47763361, 13, 5, 6481, 11,
   7, 5, 13, 73, 11, 5, 7, 61]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem check3 : ∀ i : Fin 120, Row 3 120 i.val (tab3.getD i.val 0) := by
  decide +kernel

theorem valid (j : ℕ) : (multiplier j).Coprime 6 := by
  have h : multiplier j ≡ seed [MOD 6 * Q] := Nat.ModEq.modulus_mul_add
  have h' : multiplier j ≡ seed [MOD 6] := h.of_dvd (dvd_mul_right 6 Q)
  rw [Nat.coprime_iff_gcd_eq_one, h'.gcd_eq]
  decide

theorem period_positive : 0 < period :=
  Nat.totient_pos.mpr (by decide : 0 < Q)

lemma row_excludes {a n d k z : ℕ} (ha : 0 < a) (hn : 0 < n)
    (row : Row a n (k % n) d) (hz : seed ≤ z) (hc : z ≡ seed [MOD Q]) :
    ¬ (a ^ k * z + 1).Prime := by
  obtain ⟨hl,hu,hd,hpow,hrem⟩ := row
  have step : a ^ n ≡ 1 [MOD d] := hpow
  have reduce : a ^ k ≡ a ^ (k % n) [MOD d] := by
    calc
      a ^ k = a ^ (k % n) * (a ^ n) ^ (k / n) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ a ^ (k % n) * 1 ^ (k / n) [MOD d] :=
        (step.pow (k / n)).mul_left _
      _ = _ := by rw [one_pow, mul_one]
  have dvd : d ∣ a ^ k * z + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply ((reduce.mul (hc.of_dvd hd)).add_right 1).trans
    exact Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hrem)
  have lower : z ≤ a ^ k * z := by
    simpa using Nat.mul_le_mul_right z (show 1 ≤ a ^ k from pow_pos ha k)
  intro prime
  rcases prime.eq_one_or_self_of_dvd d dvd with h | h <;> omega

lemma multiple_power {b l t q : ℕ} (ht : b ^ t ≡ 1 [MOD q]) (hl : t ∣ l) :
    b ^ l ≡ 1 [MOD q] := by
  obtain ⟨r,rfl⟩ := hl
  rw [pow_mul]
  simpa only [one_pow] using ht.pow r

lemma lift_strip {b l : ℕ} (hb : b.Coprime Q) (hl : period ∣ l) (j : ℕ) :
    b ^ l * multiplier j ≡ seed [MOD Q] := by
  have hg : multiplier j ≡ seed [MOD 6 * Q] := Nat.ModEq.modulus_mul_add
  have hq : multiplier j ≡ seed [MOD Q] := hg.of_dvd (dvd_mul_left Q 6)
  have hpow : b ^ period ≡ 1 [MOD Q] := Nat.ModEq.pow_totient hb
  simpa only [one_mul] using (multiple_power hpow hl).mul hq

theorem strips (j k l : ℕ) (h : period ∣ k ∨ period ∣ l) :
    ¬ (2 ^ k * 3 ^ l * multiplier j + 1).Prime := by
  have bound (b r : ℕ) (hb : 0 < b) : seed ≤ b ^ r * multiplier j := by
    have le : seed ≤ multiplier j := Nat.le_add_left _ _
    apply le.trans
    simpa only [one_mul] using Nat.mul_le_mul_right (multiplier j) (show 1 ≤ b ^ r from pow_pos hb r)
  rcases h with hk | hl
  · rw [mul_comm (2^k),mul_assoc]
    exact row_excludes (k := l) (by decide : 0 < 3) (by decide : 0 < 120)
      (check3 ⟨l % 120, Nat.mod_lt _ (by decide)⟩) (bound 2 k (by decide))
      (lift_strip (by decide : Nat.Coprime 2 Q) hk j)
  · rw [mul_assoc]
    exact row_excludes (k := k) (by decide : 0 < 2) (by decide : 0 < 240)
      (check2 ⟨k % 240, Nat.mod_lt _ (by decide)⟩) (bound 3 l (by decide))
      (lift_strip (by decide : Nat.Coprime 3 Q) hl j)

theorem both_axes (j : ℕ) : (multiplier j).Coprime 6 ∧
    (∀ k : ℕ, ¬ (2 ^ k * multiplier j + 1).Prime) ∧
    (∀ l : ℕ, ¬ (3 ^ l * multiplier j + 1).Prime) := by
  refine ⟨valid j, fun k => ?_, fun l => ?_⟩
  · simpa only [pow_zero,mul_one] using strips j k 0 (Or.inr (dvd_zero period))
  · simpa only [pow_zero,one_mul] using strips j 0 l (Or.inl (dvd_zero period))

#print axioms check2
#print axioms check3
#print axioms valid
#print axioms period_positive
#print axioms row_excludes
#print axioms multiple_power
#print axioms lift_strip
#print axioms strips
#print axioms both_axes

end Erdos203Strips
