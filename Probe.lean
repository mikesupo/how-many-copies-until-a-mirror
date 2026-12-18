import Std

/- S.A.I.L. | preprint v1.0 | Michael S. Moniz
   Two endpoint tests for the signed integer minimization.
   The reduction from wall orders to this minimum is on paper.
   Standalone file for Lean 4.19.0. -/
namespace TwoCosts

def unitPrice (k h : Nat) (j : Int) : Nat :=
  ((k : Int) - (h : Int) * j).natAbs

def price (k h : Nat) (xs : List Int) : Nat :=
  (xs.map (unitPrice k h)).sum

def minimumAt (k h v budget t : Nat) : Prop :=
  (∃ xs : List Int, xs.length = v ∧ xs.sum ≤ (budget : Int) ∧ price k h xs = t) ∧
  ∀ xs : List Int, xs.length = v → xs.sum ≤ (budget : Int) → t ≤ price k h xs

@[simp] theorem headPrice (k h : Nat) (j : Int) (xs : List Int) :
    price k h (j :: xs) = unitPrice k h j + price k h xs := by
  simp [price]

theorem sumRepeat (n : Nat) (j : Int) :
    (List.replicate n j).sum = (n : Int) * j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Int.add_mul, Int.add_comm]

theorem priceRepeat (k h n : Nat) (j : Int) :
    price k h (List.replicate n j) = n * unitPrice k h j := by
  induction n with
  | zero => simp [price]
  | succ n ih => rw [List.replicate_succ, headPrice, ih, Nat.succ_mul, Nat.add_comm]

theorem zeroBlocks {h k : Nat} (hp : 0 < h) (j : Int)
    (eq : (h : Int) * j = k) (xs : List Int) (z : price k h xs = 0) :
    xs.sum = (xs.length : Int) * j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [headPrice] at z
    have hx : unitPrice k h x = 0 := by omega
    unfold unitPrice at hx
    have e : (h : Int) * x = (h : Int) * j := by omega
    have he : x = j := Int.eq_of_mul_eq_mul_left (by omega : (h : Int) ≠ 0) e
    have tail := ih (by omega)
    simp [he, tail, Int.add_mul, Int.add_comm]

theorem zero_iff (k h v budget : Nat) (hp : 0 < h) (vp : 0 < v) :
    minimumAt k h v budget 0 ↔ ∃ j : Nat, h * j = k ∧ v * j ≤ budget := by
  constructor
  · rintro ⟨⟨xs, hx, lim, z⟩, _⟩
    cases xs with
    | nil => simp at hx; omega
    | cons j js =>
      have hz := z
      rw [headPrice] at hz
      have h0 : unitPrice k h j = 0 := by omega
      unfold unitPrice at h0
      have e : (h : Int) * j = k := by omega
      have hn : 0 ≤ j := by
        by_cases hh : 0 ≤ j
        · exact hh
        have neg := Int.mul_neg_of_pos_of_neg (by omega : (0 : Int) < h) (by omega : j < 0)
        omega
      rw [zeroBlocks hp j e _ z, hx] at lim
      refine ⟨j.toNat, ?_, ?_⟩
      · have eq : ((h * j.toNat : Nat) : Int) = k := by
          rw [Int.natCast_mul, Int.toNat_of_nonneg hn, e]
        omega
      · have le : ((v * j.toNat : Nat) : Int) ≤ budget := by
          rw [Int.natCast_mul, Int.toNat_of_nonneg hn]
          exact lim
        omega
  · rintro ⟨j, e, lim⟩
    refine ⟨⟨List.replicate v (j : Int), by simp, ?_, ?_⟩, fun _ _ _ => Nat.zero_le _⟩
    · rw [sumRepeat, ← Int.natCast_mul]
      omega
    · have hz : unitPrice k h (j : Int) = 0 := by
        unfold unitPrice
        rw [← Int.natCast_mul, e]
        simp
      rw [priceRepeat, hz, Nat.mul_zero]

theorem largeStep (k h : Nat) (big : 2*k ≤ h) (j : Int) :
    k ≤ unitPrice k h j := by
  unfold unitPrice
  by_cases hj : j ≤ 0
  · have H := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : Int) ≤ h) hj
    omega
  · have H := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ j)
        (by omega : (0 : Int) ≤ h)
    rw [Int.mul_one] at H
    omega

theorem full_iff (k h v budget : Nat) (hp : 0 < h) (vp : 0 < v) (bp : 0 < budget) :
    minimumAt k h v budget (v*k) ↔ 2*k ≤ h := by
  constructor
  · rintro ⟨_, lower⟩
    cases v with
    | zero => omega
    | succ n =>
      have l := lower (1 :: List.replicate n (0 : Int)) (by simp)
        (by simp [sumRepeat]; omega)
      rw [headPrice, priceRepeat, Nat.succ_mul] at l
      have free : unitPrice k h 0 = k := by simp [unitPrice]
      rw [free] at l
      unfold unitPrice at l
      rw [Int.mul_one] at l
      omega
  · intro big
    refine ⟨⟨List.replicate v (0 : Int), by simp, by simp [sumRepeat], ?_⟩, ?_⟩
    · simp [priceRepeat, unitPrice]
    · intro xs len _
      rw [← len]
      clear len
      suffices ∀ ys : List Int, ys.length * k ≤ price k h ys from this xs
      intro ys
      induction ys with
      | nil => simp [price]
      | cons y ys ih =>
        rw [List.length_cons, Nat.succ_mul, headPrice]
        have H := largeStep k h big y
        omega

-- Claude's probe, appended to TwoCosts.lean with its two #print lines and final `end` removed.
-- Kernel-checked instances of both directions of Corollary 8 (k = k1, h, v, budget = N).
#check @zero_iff
#check @full_iff
-- (2,2,6): k1 = 2, h = 4 (the tie h = 2k1), v = 1, N = 1: the minimum is the full price 2.
example : minimumAt 2 4 1 1 2 := (full_iff 2 4 1 1 (by decide) (by decide) (by decide)).mpr (by decide)
-- (2,2,5): h = 3 < 2k1, so the full price 2 is not the minimum.
example : ¬ minimumAt 2 3 1 1 2 := by
  rw [full_iff 2 3 1 1 (by decide) (by decide) (by decide)]; decide
-- (4,4,6): h = 2 divides k1 = 4 but v k1/h = 2 > N = 1: no zero.
example : ¬ minimumAt 4 2 1 1 0 := by
  rw [zero_iff 4 2 1 1 (by decide) (by decide)]
  rintro ⟨j, e, l⟩
  omega
-- (4,4,4,6,6): N = 2 = v k1/h: zero.
example : minimumAt 4 2 1 2 0 := (zero_iff 4 2 1 2 (by decide) (by decide)).mpr ⟨2, rfl, by decide⟩
-- (3,3,5): g = 2, h = 1, k1/h = 3 > N = 2: no zero.
example : ¬ minimumAt 3 1 1 2 0 := by
  rw [zero_iff 3 1 1 2 (by decide) (by decide)]
  rintro ⟨j, e, l⟩
  omega
#print axioms full_iff
end TwoCosts
