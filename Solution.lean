module

import A382822
import GreedyDivision

/-!
# Two as divisor, three as multiplier

Instantiating the general classification gives existence, uniqueness
and a bijection. The independent power argument gives the even runs.
-/

namespace Specialization

open GreedyDivision

private theorem free_iff (b : Nat → Nat) (n x : Nat) :
    A382822.Free b n x ↔ Free 2 b n x := by
  unfold A382822.Free A382822.Used Free Seen
  rw [Nat.dvd_iff_mod_eq_zero]

/-- At B = 2 the nonmultiple branch is exactly the odd branch. -/
theorem rule_iff (b : Nat → Nat) :
    A382822.Rule b ↔ Rule 2 (fun t => 3*t) b := by
  constructor
  · intro h
    refine ⟨h.start, ?_, h.half, h.triple⟩
    intro n hn
    rw [Nat.dvd_iff_mod_eq_zero] at hn
    obtain ⟨free, least⟩ := h.odd n (by omega)
    exact ⟨(free_iff _ _ _).mp free, fun x hx => least x ((free_iff _ _ _).mpr hx)⟩
  · intro h
    refine ⟨h.start, ?_, h.divide, h.fallback⟩
    intro n hn
    have nd : ¬ 2 ∣ b n := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    obtain ⟨free, least⟩ := h.reset n nd
    exact ⟨(free_iff _ _ _).mpr free, fun x hx => least x ((free_iff _ _ _).mp hx)⟩

private theorem no_common_power : ¬ CommonPower 2 3 := by
  rintro ⟨r, s, _, hs, he⟩
  have odd : 3^r % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [he, Nat.two_pow_mod_two_eq_zero.mpr hs] at odd
  omega

/-- The factor three exceeds two and has no positive power in common with it. -/
theorem permutation {b : Nat → Nat} (h : A382822.Rule b) : Permutation b :=
  (multiplier_classification (by decide : 2 ≤ 2) (by decide : 0 < 3)
    ((rule_iff b).mp h)).mpr ⟨by decide, no_common_power⟩

end Specialization

open Specialization in
/-- The rule in OEIS A382822 determines a single sequence of positive
integers. Every positive integer occurs at exactly one positive index.
For each L > 0, the term 2^L begins a maximal block of L even terms.

We pad index zero with zero. In the rule, b i is a (i + 1), so the
history at a step includes the current term and never includes the pad. -/
public theorem OEIS.a382822 :
    let follows := fun a : Nat → Nat =>
      let b := fun i => a (i + 1)
      let used := fun n x => ∃ i < n + 1, b i = x
      let free := fun n x => 0 < x ∧ x % 2 = 0 ∧ ¬ used n x
      a 0 = 0 ∧ b 0 = 1 ∧
      (∀ n, b n % 2 = 1 → free n (b (n + 1)) ∧ ∀ x, free n x → b (n + 1) ≤ x) ∧
      (∀ n t, b n = 2 * t → ¬ used n t → b (n + 1) = t) ∧
      (∀ n t, b n = 2 * t → used n t → b (n + 1) = 3 * t)
    ∃ a : Nat → Nat, follows a ∧ (∀ c, follows c → c = a) ∧
      (∀ n, 0 < n → 0 < a n) ∧
      (∀ i j, 0 < i → 0 < j → a i = a j → i = j) ∧
      (∀ x, 0 < x → ∃ n, 0 < n ∧ a n = x) ∧
      (∀ L : Nat, 0 < L → ∃ i, 0 < i ∧ a i % 2 = 1 ∧ a (i + 1) = 2^L ∧
        (∀ j < L, a (i + 1 + j) % 2 = 0) ∧ a (i + 1 + L) % 2 = 1) := by
  obtain ⟨b, hb, unique⟩ := GreedyDivision.exists_unique (by decide : 2 ≤ 2) (fun t => 3*t)
  have h := (rule_iff b).mpr hb
  obtain ⟨positive, injective, covers⟩ := permutation h
  let a : Nat → Nat := fun n => Nat.casesOn (motive := fun _ => Nat) n 0 b
  refine ⟨a, ⟨rfl, h.start, h.odd, h.half, h.triple⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c ⟨h0, h1, ho, hh, ht⟩
    have hc : A382822.Rule (fun i => c (i+1)) := ⟨h1, ho, hh, ht⟩
    have eq := unique _ ((rule_iff _).mp hc)
    funext n
    cases n with
    | zero => exact h0
    | succ n => exact congrFun eq n
  · intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact positive i
  · intro i j hi hj he
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact congrArg Nat.succ (@injective p q he)
  · intro x hx
    obtain ⟨i, hi⟩ := covers x hx
    exact ⟨i+1, Nat.zero_lt_succ _, hi⟩
  · intro L hL
    obtain ⟨i, ho, hp, he, ht⟩ :=
      A382822.every_run_length h L hL (covers _ (Nat.two_pow_pos L))
    refine ⟨i+1, Nat.zero_lt_succ _, ho, hp, ?_, ?_⟩
    · intro j hj
      rw [show i+1+1+j = i+1+j+1 by omega]
      exact he j hj
    · rw [show i+1+1+L = i+1+L+1 by omega]
      exact ht
