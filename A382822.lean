module

/-!
# Where the even blocks start

The A382822 rule forces every power of two greater than one to occur only
at the start of an even block. Coverage, supplied by the general
classification, then gives a block of every positive length.
-/

public section
namespace A382822

/-- At step n the history consists of the terms at indices 0 through n. -/
@[expose] def Used (a : Nat → Nat) (n x : Nat) : Prop :=
  ∃ i < n + 1, a i = x

/-- A positive even number absent from the history through index n. -/
@[expose] def Free (a : Nat → Nat) (n x : Nat) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ ¬ Used a n x

/-- Zero-based version of Navarrete's rule, with an unconditional
triple of the half when that half has already occurred. -/
structure Rule (a : Nat → Nat) : Prop where
  start : a 0 = 1
  odd : ∀ n, a n % 2 = 1 →
    Free a n (a (n + 1)) ∧ ∀ x, Free a n x → a (n + 1) ≤ x
  half : ∀ n t, a n = 2 * t → ¬ Used a n t → a (n + 1) = t
  triple : ∀ n t, a n = 2 * t → Used a n t → a (n + 1) = 3 * t

variable {a : Nat → Nat}

private theorem not_triple (L : Nat) : 2^L % 3 ≠ 0 := by
  induction L with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ']
    omega

/-- For L > 0 a predecessor of 2^L cannot be even. A triple is impossible
modulo three. A halving would require 2^(L+1) to have been selected while the
smaller positive even number 2^L was still available. -/
theorem starts (h : Rule a) (i L : Nat) (hL : 0 < L) (hp : a (i + 1) = 2^L) :
    a i % 2 = 1 := by
  induction i generalizing L with
  | zero => rw [h.start]
  | succ i ih =>
    by_cases odd : a (i + 1) % 2 = 1
    · exact odd
    obtain ⟨t, ht⟩ : ∃ t, a (i + 1) = 2*t := ⟨a (i + 1) / 2, by omega⟩
    by_cases used : Used a (i + 1) t
    · have eq := h.triple _ _ ht used
      have := not_triple L
      omega
    · have eq : t = 2^L := (h.half _ _ ht used).symm.trans hp
      have before : a (i + 1) = 2^(L + 1) := by rw [Nat.pow_succ', ht, eq]
      have prev := ih (L + 1) (by omega) before
      have free : Free a i t := by
        refine ⟨by rw [eq]; exact Nat.two_pow_pos _,
          by rw [eq]; exact Nat.two_pow_mod_two_eq_zero.mpr hL, ?_⟩
        rintro ⟨j, hj, he⟩
        exact used ⟨j, by omega, he⟩
      have le := (h.odd i prev).2 _ free
      have := free.1
      omega

/-- After j steps from 2^L the exact power of two remaining is 2^(L-j).
The odd factor may change by a factor of three. -/
theorem remaining_power (h : Rule a) (p L : Nat) (hp : a p = 2^L)
    (j : Nat) (hj : j ≤ L) :
    ∃ q : Nat, q % 2 = 1 ∧ a (p + j) = 2^(L-j) * q := by
  induction j with
  | zero => exact ⟨1, by decide, by simpa using hp⟩
  | succ j ih =>
    obtain ⟨q, hq, he⟩ := ih (by omega)
    rw [show L - j = (L - j.succ) + 1 by omega, Nat.pow_succ', Nat.mul_assoc] at he
    by_cases hu : Used a (p + j) (2^(L - j.succ) * q)
    · refine ⟨3*q, by omega, ?_⟩
      rw [Nat.add_succ, h.triple _ _ he hu, Nat.mul_left_comm 3]
    · exact ⟨q, hq, h.half _ _ he hu⟩

/-- For every positive length L, 2^L starts an even block with odd
neighbours. The hypothesis on the range needs only powers of two. -/
theorem every_run_length (h : Rule a) (L : Nat) (hL : 0 < L)
    (hit : ∃ p, a p = 2^L) :
    ∃ i, a i % 2 = 1 ∧ a (i + 1) = 2^L ∧
      (∀ j < L, a (i + 1 + j) % 2 = 0) ∧ a (i + 1 + L) % 2 = 1 := by
  obtain ⟨p, hp⟩ := hit
  cases p with
  | zero =>
    rw [h.start] at hp
    have := Nat.two_pow_mod_two_eq_zero.mpr hL
    omega
  | succ i =>
    refine ⟨i, starts h i L hL hp, hp, ?_, ?_⟩
    · intro j hj
      obtain ⟨q, _, he⟩ := remaining_power h (i + 1) L hp j (by omega)
      rw [he, show L - j = (L - j - 1) + 1 by omega, Nat.pow_succ', Nat.mul_assoc]
      omega
    · obtain ⟨q, hq, he⟩ := remaining_power h (i + 1) L hp L (Nat.le_refl _)
      simpa [he] using hq

end A382822
