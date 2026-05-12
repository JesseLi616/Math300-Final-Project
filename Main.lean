import Mathlib

/-
# The Gauss Summation Formula

In this Project, we prove the Gauss summation formula:

0 + 1 + 2 + ... + n = n * (n + 1) / 2

Since division by 2 in the natural numbers can be inconvenient, we prove the equivalent statement:

2 * (0 + 1 + 2 + ... + n) = n * (n + 1)

The Proof is by mathematical induction.
-/

--Section 1: Definition of the summation function

/-- 'sum to n' is the sum of all natural numbers from 0 to n. -/
def sum_to : ℕ → ℕ
  | 0 => 0
  | n + 1 => sum_to n + (n + 1)

-- Some values of the function
--#eval sum_to 0
--#eval sum_to 1
--#eval sum_to 2
--#eval sum_to 3
--#eval sum_to 4
--#eval sum_to 5
--#eval sum_to 10

--Section 2: Basic lemmas about the Definition

/-- The sum from 0 to 0 is 0. -/
lemma sum_to_zero : sum_to 0 = 0 := by
  rfl

/-- The next sum is the previous sum plus the next number. -/
lemma sum_to_succ (n : ℕ) : sum_to (n + 1) = sum_to n + (n + 1) := by
  rfl

--Section 3: Checking the definition on small examples

lemma sum_to_one : sum_to 1 = 1 := by
  rw [sum_to_succ]
  rw [sum_to_zero]

lemma sum_to_two : sum_to 2 = 3 := by
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_zero]

lemma sum_to_three : sum_to 3 = 6 := by
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_zero]

lemma sum_to_four : sum_to 4 = 10 := by
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_zero]

lemma sum_to_five : sum_to 5 = 15 := by
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_zero]

--Section 4: Simple algebra lemmas for the proof

/-- Multiplication by 2 distributes over addition. -/
lemma my_two_mul_add (a b : ℕ) :
    2 * (a + b) = 2 * a + 2 * b := by
  ring

/-- The algebraic identity needed in the induction step. -/
lemma step_algebra (k : ℕ) :
    k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by
  ring

--SECTION 5: The inductive step

/-
If the formula is true for k, then it is also true for k + 1.

The idea is:

2 * sum_to (k + 1)
= 2 * (sum_to k + (k + 1))
= 2 * sum_to k + 2 * (k + 1)
= k * (k + 1) + 2 * (k + 1)
= (k + 1) * (k + 2)
-/

lemma gauss_inductive_step (k : ℕ)
    (ih : 2 * sum_to k = k * (k + 1)) :
    2 * sum_to (k + 1) = (k + 1) * ((k + 1) + 1) := by
  rw [sum_to_succ]
  rw [my_two_mul_add]
  rw [ih]
  ring

--SECTION 6: Main theorem

/--
The Gauss summation formula:

    2 * (0 + 1 + 2 + ... + n) = n * (n + 1)
-/
theorem gauss_sum (n : ℕ) : 2 * sum_to n = n * (n + 1) := by
  induction n with
  | zero =>
      rw [sum_to_zero]
  | succ k ih =>
      exact gauss_inductive_step k ih

--SECTION 7: Some applications of the main theorem

/-- The formula works when n = 0. -/
theorem gauss_sum_at_zero : 2 * sum_to 0 = 0 * (0 + 1) := by
  exact gauss_sum 0

/-- The formula works when n = 1. -/
theorem gauss_sum_at_one : 2 * sum_to 1 = 1 * (1 + 1) := by
  exact gauss_sum 1

/-- The formula works when n = 2. -/
theorem gauss_sum_at_two : 2 * sum_to 2 = 2 * (2 + 1) := by
  exact gauss_sum 2

/-- The formula works when n = 3. -/
theorem gauss_sum_at_three : 2 * sum_to 3 = 3 * (3 + 1) := by
  exact gauss_sum 3

/-- The formula works when n = 4. -/
theorem gauss_sum_at_four : 2 * sum_to 4 = 4 * (4 + 1) := by
  exact gauss_sum 4

/-- The formula works when n = 5. -/
theorem gauss_sum_at_five : 2 * sum_to 5 = 5 * (5 + 1) := by
  exact gauss_sum 5

/-- A version of the formula with n replaced by n + 1. -/
theorem gauss_sum_one_more (n : ℕ) :
    2 * sum_to (n + 1) = (n + 1) * ((n + 1) + 1) := by
  exact gauss_sum (n + 1)

/-- A version of the formula with n replaced by n + 2. -/
theorem gauss_sum_two_more (n : ℕ) :
    2 * sum_to (n + 2) = (n + 2) * ((n + 2) + 1) := by
  exact gauss_sum (n + 2)

/--
Since n * (n + 1) is equal to 2 * sum_to n,
it is always divisible by 2.
-/
theorem n_mul_succ_even (n : ℕ) : 2 ∣ n * (n + 1) := by
  use sum_to n
  symm
  exact gauss_sum n

--Section 8: More examples and applications

lemma sum_to_six : sum_to 6 = 21 := by
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_zero]

lemma sum_to_seven : sum_to 7 = 28 := by
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_zero]

lemma sum_to_eight : sum_to 8 = 36 := by
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_succ]
  rw [sum_to_zero]

/-- The formula works when n = 6. -/
theorem gauss_sum_at_six : 2 * sum_to 6 = 6 * (6 + 1) := by
  exact gauss_sum 6

/-- The formula works when n = 7. -/
theorem gauss_sum_at_seven : 2 * sum_to 7 = 7 * (7 + 1) := by
  exact gauss_sum 7

/-- The formula works when n = 8. -/
theorem gauss_sum_at_eight : 2 * sum_to 8 = 8 * (8 + 1) := by
  exact gauss_sum 8
