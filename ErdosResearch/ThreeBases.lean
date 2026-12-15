import Mathlib

/-!
# A cofinite three-base sumset in Erdős 124

For bases 3, 4 and 5, omitting exponent zero, every natural number at least 80
is representable. The finite interval uses a bit for each possible sum.
The extension adds one unused power at a time, always the smallest.
-/

namespace Erdos124Three

def Digit (d i a : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ t ∈ s, 1 ≤ t ∧ t < i) ∧ ∑ t ∈ s, d ^ t = a

def Rep (i j k n : ℕ) : Prop :=
  ∃ a b c, Digit 3 i a ∧ Digit 4 j b ∧ Digit 5 k c ∧ a + b + c = n

def Step (P Q : ℕ → Prop) (x : ℕ) : Prop :=
  ∀ n, P n → Q n ∧ Q (n + x)

lemma extend_digit {d i a : ℕ} (hi : 1 ≤ i) (ha : Digit d i a) :
    Digit d (i+1) a ∧ Digit d (i+1) (a+d^i) := by
  obtain ⟨s, hs, rfl⟩ := ha
  have hn : i ∉ s := fun h => (Nat.lt_irrefl i) (hs i h).2
  constructor
  · exact ⟨s, fun t ht => ⟨(hs t ht).1, Nat.lt_succ_of_lt (hs t ht).2⟩, rfl⟩
  · refine ⟨insert i s, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | h
      · exact ⟨hi, Nat.lt_succ_self _⟩
      exact ⟨(hs t h).1, Nat.lt_succ_of_lt (hs t h).2⟩
    · rw [Finset.sum_insert hn, add_comm]

lemma next3 {i j k : ℕ} (hi : 1 ≤ i) : Step (Rep i j k) (Rep (i+1) j k) (3^i) := by
  rintro n ⟨a,b,c,ha,hb,hc,rfl⟩
  obtain ⟨u,v⟩ := extend_digit hi ha
  exact ⟨⟨_,_,_,u,hb,hc,rfl⟩, ⟨_,_,_,v,hb,hc,by ring⟩⟩

lemma next4 {i j k : ℕ} (hj : 1 ≤ j) : Step (Rep i j k) (Rep i (j+1) k) (4^j) := by
  rintro n ⟨a,b,c,ha,hb,hc,rfl⟩
  obtain ⟨u,v⟩ := extend_digit hj hb
  exact ⟨⟨_,_,_,ha,u,hc,rfl⟩, ⟨_,_,_,ha,v,hc,by ring⟩⟩

lemma next5 {i j k : ℕ} (hk : 1 ≤ k) : Step (Rep i j k) (Rep i j (k+1)) (5^k) := by
  rintro n ⟨a,b,c,ha,hb,hc,rfl⟩
  obtain ⟨u,v⟩ := extend_digit hk hc
  exact ⟨⟨_,_,_,ha,hb,u,rfl⟩, ⟨_,_,_,ha,hb,v,by ring⟩⟩

def Bits (P : ℕ → Prop) (m : ℕ) : Prop := ∀ n, m.testBit n = true → P n

def addColumn (x m : ℕ) : ℕ := m ||| (m <<< x)

lemma lift_bits {P Q : ℕ → Prop} {x m : ℕ} (h : Step P Q x) (hb : Bits P m) :
    Bits Q (addColumn x m) := by
  intro n hn
  rw [addColumn, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hn
  rcases hn with hn | hn
  · exact (h n (hb n hn)).1
  · rw [Bool.and_eq_true] at hn
    obtain ⟨hx, hbit⟩ := hn
    have le : x ≤ n := of_decide_eq_true hx
    simpa only [Nat.sub_add_cancel le] using (h _ (hb _ hbit)).2

lemma zero_bits : Bits (Rep 1 1 1) 1 := by
  intro n hn
  have h : ∀ d, Digit d 1 0 := fun d => ⟨∅, by simp, by simp⟩
  exact ⟨0,0,0,h 3,h 4,h 5,(Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn).symm⟩

def Covers (P : ℕ → Prop) (b : ℕ) : Prop := ∀ n, 80 ≤ n → n ≤ b → P n

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma seed : Covers (Rep 7 6 5) 3156 := by
  have h1 := lift_bits (next3 (i := 1) (j := 1) (k := 1) (by decide)) zero_bits
  have h2 := lift_bits (next3 (i := 2) (j := 1) (k := 1) (by decide)) h1
  have h3 := lift_bits (next3 (i := 3) (j := 1) (k := 1) (by decide)) h2
  have h4 := lift_bits (next3 (i := 4) (j := 1) (k := 1) (by decide)) h3
  have h5 := lift_bits (next3 (i := 5) (j := 1) (k := 1) (by decide)) h4
  have h6 := lift_bits (next3 (i := 6) (j := 1) (k := 1) (by decide)) h5
  have h7 := lift_bits (next4 (i := 7) (j := 1) (k := 1) (by decide)) h6
  have h8 := lift_bits (next4 (i := 7) (j := 2) (k := 1) (by decide)) h7
  have h9 := lift_bits (next4 (i := 7) (j := 3) (k := 1) (by decide)) h8
  have h10 := lift_bits (next4 (i := 7) (j := 4) (k := 1) (by decide)) h9
  have h11 := lift_bits (next4 (i := 7) (j := 5) (k := 1) (by decide)) h10
  have h12 := lift_bits (next5 (i := 7) (j := 6) (k := 1) (by decide)) h11
  have h13 := lift_bits (next5 (i := 7) (j := 6) (k := 2) (by decide)) h12
  have h14 := lift_bits (next5 (i := 7) (j := 6) (k := 3) (by decide)) h13
  have h15 := lift_bits (next5 (i := 7) (j := 6) (k := 4) (by decide)) h14
  let M : ℕ := addColumn 625 (addColumn 125 (addColumn 25 (addColumn 5 (addColumn 1024 (addColumn 256 (addColumn 64 (addColumn 16 (addColumn 4 (addColumn 729 (addColumn 243 (addColumn 81 (addColumn 27 (addColumn 9 (addColumn 3 (1)))))))))))))))
  let R : ℕ := (2^3077-1) <<< 80
  have cert : M &&& R = R := by
    dsimp only [M, R]
    decide +kernel
  intro n hn hu
  have hr : R.testBit n = true := by
    simp only [R, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  have hit := congrArg (fun a : ℕ => a.testBit n) cert
  change (M &&& R).testBit n = R.testBit n at hit
  rw [Nat.testBit_and, hr, Bool.and_true] at hit
  exact h15 n hit

lemma grow {P Q : ℕ → Prop} {b x : ℕ} (h : Step P Q x)
    (hb : Covers P b) (hx : x + 79 ≤ b) : Covers Q (b+x) := by
  intro n hn hn'
  by_cases hv : n ≤ b
  · exact (h n (hb n hn hv)).1
  · have t := (h (n-x) (hb (n-x) (by omega) (by omega))).2
    rwa [Nat.sub_add_cancel (by omega : x ≤ n)] at t

/-- The weighted sum is twelve times the sum of all available columns plus 49.
The covered interval has its top 80 below that sum. -/
theorem arbitrary_prefix (r : ℕ) : ∃ i j k b : ℕ,
    1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ 2187 ≤ 3^i ∧ 2187 ≤ 4^j ∧ 2187 ≤ 5^k ∧
    6 * 3^i + 4 * 4^j + 3 * 5^k = 12 * b + 1009 ∧ r ≤ b ∧ Covers (Rep i j k) b := by
  induction r with
  | zero => exact ⟨7,6,5,3156,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,by decide,seed⟩
  | succ r ih =>
    obtain ⟨i,j,k,b,hi,hj,hk,ha,hc,hd,he,hr,hb⟩ := ih
    rcases le_total (3^i : ℕ) (4^j) with h | h
    · rcases le_total (3^i : ℕ) (5^k) with g | g
      · refine ⟨i+1,j,k,b+3^i,by omega,hj,hk,?_,hc,hd,?_,by omega,
          grow (next3 hi) hb (by omega)⟩ <;> rw [pow_succ] <;> omega
      · refine ⟨i,j,k+1,b+5^k,hi,hj,by omega,ha,hc,?_,?_,by omega,
          grow (next5 hk) hb (by omega)⟩ <;> rw [pow_succ] <;> omega
    · rcases le_total (4^j : ℕ) (5^k) with g | g
      · refine ⟨i,j+1,k,b+4^j,hi,by omega,hk,ha,?_,hd,?_,by omega,
          grow (next4 hj) hb (by omega)⟩ <;> rw [pow_succ] <;> omega
      · refine ⟨i,j,k+1,b+5^k,hi,hj,by omega,ha,hc,?_,?_,by omega,
          grow (next5 hk) hb (by omega)⟩ <;> rw [pow_succ] <;> omega

/-- Definition from Formal Conjectures, Erdős 124 (Apache 2.0). -/
def sumsOfDistinctPowers (d k : ℕ) : Set ℕ :=
  {x | ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i) ∧ ∑ i ∈ s, d ^ i = x}

open scoped Pointwise

lemma forget_cutoff {d i a : ℕ} (ha : Digit d i a) : a ∈ sumsOfDistinctPowers d 1 := by
  obtain ⟨s, hs, h⟩ := ha
  exact ⟨s, fun t ht => (hs t ht).1, h⟩

theorem three_four_five {n : ℕ} (hn : 80 ≤ n) :
    n ∈ sumsOfDistinctPowers 3 1 + sumsOfDistinctPowers 4 1 + sumsOfDistinctPowers 5 1 := by
  obtain ⟨i,j,k,b,_,_,_,_,_,_,_,hl,hb⟩ := arbitrary_prefix n
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := hb n hn hl
  exact ⟨a+b, ⟨a, forget_cutoff ha, b, forget_cutoff hb, rfl⟩, c, forget_cutoff hc, h⟩

/-- Only the first three positive powers can appear in a sum below 80. -/
lemma small_digit {d a : ℕ} (hd : 3 ≤ d) (ha : a ∈ sumsOfDistinctPowers d 1) (hlt : a < 80) :
    a = 0 ∨ a = d ∨ a = d^2 ∨ a = d^3 ∨ a = d+d^2 ∨ a = d+d^3 ∨
    a = d^2+d^3 ∨ a = d+(d^2+d^3) := by
  obtain ⟨s,hs,rfl⟩ := ha
  have sub : s ⊆ ({1,2,3} : Finset ℕ) := by
    intro i hi
    have low := hs i hi
    have le : d^i ≤ ∑ j ∈ s, d^j :=
      Finset.single_le_sum (f := fun j => d^j) (fun _ _ => Nat.zero_le _) hi
    have bound : i < 4 := by
      by_contra! h
      have hb : (3:ℕ)^4 ≤ d^i := by
        exact (Nat.pow_le_pow_left hd 4).trans (Nat.pow_le_pow_right (by omega) h)
      norm_num at hb
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have he : s = ({1,2,3} : Finset ℕ).filter (· ∈ s) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨sub h, h⟩, And.right⟩
  rw [he, Finset.sum_filter]
  simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2:ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton, pow_one]
  split_ifs <;> simp

set_option maxHeartbeats 800000 in
/-- Sharpness of the threshold. -/
theorem missing_79 :
    79 ∉ sumsOfDistinctPowers 3 1 + sumsOfDistinctPowers 4 1 + sumsOfDistinctPowers 5 1 := by
  rintro ⟨x, ⟨a,ha,b,hb,rfl⟩, c,hc,h⟩
  change a + b + c = 79 at h
  have ha' := small_digit (by decide : 3 ≤ 3) ha (by omega)
  have hb' := small_digit (by decide : 3 ≤ 4) hb (by omega)
  have hc' := small_digit (by decide : 3 ≤ 5) hc (by omega)
  norm_num at ha' hb' hc'
  omega

#print axioms small_digit
#print axioms missing_79
#print axioms extend_digit
#print axioms next3
#print axioms next4
#print axioms next5
#print axioms lift_bits
#print axioms zero_bits
#print axioms seed
#print axioms grow
#print axioms arbitrary_prefix
#print axioms forget_cutoff
#print axioms three_four_five

end Erdos124Three
