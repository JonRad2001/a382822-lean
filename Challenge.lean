module

/-!
# OEIS A382822

Start at 1. After an odd term, take the least unused positive even integer.
After 2t take t when new, and 3t otherwise. The final theorem OEIS.a382822
constructs the unique sequence, proves bijectivity on the positive integers
and locates a maximal run of L even terms at each 2^L with L > 0.
-/

namespace Direct

/-- Seen strictly before index n. -/
def Seen (a : Nat → Nat) (n x : Nat) : Prop := ∃ i < n, a i = x

/-- The current term at n is included among the already used values. -/
def Free (a : Nat → Nat) (n x : Nat) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ ¬Seen a (n + 1) x

/-- Recursion only. Positivity, injectivity and coverage are proved separately. -/
structure Rule (a : Nat → Nat) : Prop where
  start : a 0 = 1
  odd : ∀ n, a n % 2 = 1 →
    Free a n (a (n + 1)) ∧ ∀ x, Free a n x → a (n + 1) ≤ x
  half : ∀ n t, a n = 2 * t → ¬Seen a (n + 1) t → a (n + 1) = t
  triple : ∀ n t, a n = 2 * t → Seen a (n + 1) t → a (n + 1) = 3 * t

open scoped Classical

/-- The history is a function defined only at indices strictly below m. -/
def Candidate {m : Nat} (f : ∀ i, i < m → Nat) (x : Nat) : Prop :=
  0 < x ∧ x % 2 = 0 ∧ ¬∃ i, ∃ hi : i < m, f i hi = x

theorem minimum {m : Nat} (f : ∀ i, i < m → Nat) :
    ∃ x, Candidate f x ∧ ∀ y, Candidate f y → x ≤ y := by
  let values := List.ofFn (fun i : Fin m => f i.val i.isLt)
  let M := values.max?.getD 0
  have large : Candidate f (2*M + 2) := by
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨i, hi, he⟩
    have le : f i hi ≤ M := List.le_max?_getD_of_mem (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)
    omega
  suffices ∀ n, Candidate f n → ∃ x, Candidate f x ∧ ∀ y, Candidate f y → x ≤ y from
    this _ large
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases small : ∃ x < n, Candidate f x
    · obtain ⟨x, hx, hp⟩ := small
      exact ih x hx hp
    · exact ⟨n, hn, fun x hx => Nat.le_of_not_gt (fun hl => small ⟨x, hl, hx⟩)⟩

noncomputable def nextTerm {m : Nat} (v : Nat) (f : ∀ i, i < m → Nat) : Nat :=
  if v % 2 = 1 then Classical.choose (minimum f)
  else if ∃ i, ∃ hi : i < m, f i hi = v / 2 then 3 * (v / 2) else v / 2

noncomputable def a : Nat → Nat
  | 0 => 1
  | n + 1 => nextTerm (m := n+1) (a n) (fun i _ => a i)
termination_by n => n
decreasing_by all_goals omega

theorem a_rule : Rule a := by
  constructor
  · rw [a]
  · intro n hn
    rw [a, nextTerm, ite_eq_left hn]
    simpa only [Free, Seen, Candidate, exists_prop] using
      Classical.choose_spec (minimum (m := n+1) (fun i _ => a i))
  · intro n t he hn
    rw [a, nextTerm, ite_eq_right (by omega), show a n / 2 = t by omega, ite_eq_right]
    exact fun ⟨i, hi, hx⟩ => hn ⟨i, hi, hx⟩
  · intro n t he hn
    rw [a, nextTerm, ite_eq_right (by omega), show a n / 2 = t by omega, ite_eq_left]
    exact hn.elim fun i hi => ⟨i, hi.1, hi.2⟩

variable {b : Nat → Nat}

theorem Seen.extend {i j x : Nat} (h : Seen b i x) (hij : i ≤ j) : Seen b j x :=
  h.elim fun k hk => ⟨k, Nat.lt_of_lt_of_le hk.1 hij, hk.2⟩

/-- Two local history properties suffice. Before 4r there was a 2r,
and before 3r there was also a 2r. -/
structure State (b : Nat → Nat) (n : Nat) : Prop where
  pos : 0 < b n
  fresh : ¬Seen b n (b n)
  four : ∀ r, b n = 4 * r → Seen b n (2 * r)
  three : ∀ r, b n = 3 * r → Seen b n (2 * r)

theorem state (h : Rule b) (n : Nat) : State b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have he := h.start
      exact ⟨by omega, fun ⟨i, hi, _⟩ => by omega,
        fun r hr => by omega, fun r hr => by omega⟩
    | succ n =>
      have old := ih n (by omega)
      have hp := old.pos
      by_cases ho : b n % 2 = 1
      · obtain ⟨⟨hp', _, hf⟩, hmin⟩ := h.odd n ho
        have lower (r) (hr : 0 < r) (hlt : 2*r < b (n+1)) : Seen b (n+1) (2*r) :=
          Classical.byContradiction fun hn =>
            Nat.not_le_of_lt hlt (hmin (2*r) ⟨by omega, by omega, hn⟩)
        exact ⟨hp', hf, fun r hr => lower r (by omega) (by omega),
          fun r hr => lower r (by omega) (by omega)⟩
      obtain ⟨t, ht⟩ : ∃ t, b n = 2*t := ⟨b n / 2, by omega⟩
      by_cases hu : Seen b (n+1) t
      · have hv := h.triple n t ht hu
        refine ⟨by omega, ?_, ?_, ?_⟩
        · rintro ⟨i, hi, he⟩
          have back := (ih i hi).three t (he.trans hv)
          rw [← ht] at back
          exact old.fresh (back.extend (by omega))
        · intro r hr
          -- A new value 12s came from 8s. The earlier 4s was followed by 6s.
          obtain ⟨s, hs, hs'⟩ : ∃ s, t = 4*s ∧ r = 3*s :=
            ⟨t / 4, by omega, by omega⟩
          obtain ⟨i, hi, he⟩ := old.four (2*s) (by omega)
          have hh := (ih i (by omega)).four s (by omega)
          have hj := h.triple i (2*s) (by omega) (hh.extend (by omega))
          exact ⟨i+1, by omega, by omega⟩
        · exact fun r hr => ⟨n, by omega, by omega⟩
      · have hv := h.half n t ht hu
        refine ⟨by omega, by rwa [hv], ?_, ?_⟩
        · intro r hr
          have hf := old.four (2*r) (by omega)
          rw [show 2 * (2*r) = t by omega] at hf
          exact False.elim (hu (hf.extend (by omega)))
        · intro r hr
          obtain ⟨i, hi, he⟩ := old.three (2*r) (by omega)
          exact ((ih i (by omega)).four r (by omega)).extend (by omega)

theorem injective (h : Rule b) : Function.Injective b := by
  intro i j he
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((state h j).fresh ⟨i, hij, he⟩)
  · exact hij
  · exact False.elim ((state h i).fresh ⟨j, hij, he.symm⟩)

/-- The rule determines a unique sequence. -/
theorem unique {c : Nat → Nat} (h : Rule b) (g : Rule c) : b = c := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact h.start.trans g.start.symm
    | succ n =>
      have he := ih n (by omega)
      have hs (x : Nat) : Seen b (n+1) x ↔ Seen c (n+1) x :=
        ⟨fun ⟨i, hi, hx⟩ => ⟨i, hi, (ih i hi).symm.trans hx⟩,
         fun ⟨i, hi, hx⟩ => ⟨i, hi, (ih i hi).trans hx⟩⟩
      by_cases ho : b n % 2 = 1
      · have hb := h.odd n ho
        have hc := g.odd n (by omega)
        have hf (x : Nat) : Free b n x ↔ Free c n x := by unfold Free; rw [hs x]
        exact Nat.le_antisymm (hb.2 _ ((hf _).mpr hc.1)) (hc.2 _ ((hf _).mp hb.1))
      obtain ⟨t, ht⟩ : ∃ t, b n = 2*t := ⟨b n / 2, by omega⟩
      by_cases hu : Seen b (n+1) t
      · exact (h.triple n t ht hu).trans (g.triple n t (by omega) ((hs t).mp hu)).symm
      · exact (h.half n t ht hu).trans
          (g.half n t (by omega) (fun u => hu ((hs t).mpr u))).symm

/-- From a value of 2-adic order k, exactly k consecutive even terms remain. -/
theorem even_segment (h : Rule b) (k p q : Nat) (hq : q % 2 = 1) (hp : b p = 2^k * q) :
    (∀ j < k, b (p+j) % 2 = 0) ∧ b (p+k) % 2 = 1 := by
  induction k generalizing p q with
  | zero => simp [hp, hq]
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hp
    have segment :
        (∀ j < k, b (p+1+j) % 2 = 0) ∧ b (p+1+k) % 2 = 1 := by
      by_cases hu : Seen b (p+1) (2^k * q)
      · have he := h.triple p (2^k * q) hp hu
        apply ih (p+1) (3*q) (by omega)
        rw [he, Nat.mul_left_comm 3]
      · exact ih (p+1) q hq (h.half p _ hp hu)
    constructor
    · intro j hj
      cases j with
      | zero => simp [hp]
      | succ j =>
        rw [show p + j.succ = p+1+j by omega]
        exact segment.1 j (by omega)
    · rw [show p + k.succ = p+1+k by omega]
      exact segment.2

/-- A positive integer is a power of two times an odd number. -/
theorem factor (x : Nat) (hx : 0 < x) : ∃ k q : Nat, q % 2 = 1 ∧ x = 2^k * q := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases ho : x % 2 = 1
    · exact ⟨0, x, ho, by simp⟩
    obtain ⟨k, q, hq, he⟩ := ih (x/2) (by omega) (by omega)
    exact ⟨k+1, q, hq, by rw [Nat.pow_succ', Nat.mul_assoc, ← he]; omega⟩

/-- Each new greedy choice is larger than the preceding one. -/
theorem large_choice (h : Rule b) (N : Nat) : ∃ i, b i % 2 = 1 ∧ N ≤ b (i+1) := by
  induction N with
  | zero => exact ⟨0, by rw [h.start], Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨i, ho, le⟩ := ih
    obtain ⟨k, q, hq, hp⟩ := factor _ (state h (i+1)).pos
    have odd := (even_segment h k (i+1) q hq hp).2
    obtain ⟨⟨pos, ev, fresh⟩, _⟩ := h.odd _ odd
    have le_next := (h.odd i ho).2 _ ⟨pos, ev, fun used => fresh (used.extend (by omega))⟩
    have ne : b (i+1) ≠ b (i+1+k+1) := fun eq => fresh ⟨i+1, by omega, eq⟩
    exact ⟨_, odd, by omega⟩

theorem covers (h : Rule b) (x : Nat) (hx : 0 < x) : ∃ i, b i = x := by
  obtain ⟨j, ho, big⟩ := large_choice h (2*x+1)
  have visited : Seen b (j+1) (2*x) := Classical.byContradiction fun hn =>
    Nat.not_le_of_lt big ((h.odd j ho).2 (2*x) ⟨by omega, by omega, hn⟩)
  obtain ⟨i, _, he⟩ := visited
  by_cases hu : Seen b (i+1) x
  · obtain ⟨k, _, hk⟩ := hu
    exact ⟨k, hk⟩
  · exact ⟨i+1, h.half i x he hu⟩

/-- Every positive length occurs as a maximal run of even terms.
It is preceded by an odd number and followed immediately by another. -/
theorem every_run_length (h : Rule b) (L : Nat) (hL : 0 < L) :
    ∃ i, b i % 2 = 1 ∧ b (i+1) = 2^L ∧
      (∀ j < L, b (i+1+j) % 2 = 0) ∧ b (i+1+L) % 2 = 1 := by
  obtain ⟨p, hp⟩ := covers h (2^L) (Nat.two_pow_pos L)
  have even := Nat.two_pow_mod_two_eq_zero.mpr hL
  cases p with
  | zero => rw [h.start] at hp; omega
  | succ i =>
    refine ⟨i, ?_, hp, even_segment h L (i+1) 1 (by decide) (by simpa using hp)⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨t, ht⟩ : ∃ t, b i = 2*t := ⟨b i / 2, by omega⟩
    by_cases hu : Seen b (i+1) t
    · have cp := (by decide : Nat.Coprime 3 2).pow_right L
      have hd : 3 ∣ 2^L := ⟨t, hp.symm.trans (h.triple i t ht hu)⟩
      exact (by decide : (3 : Nat) ≠ 1) (cp.eq_one_of_dvd hd)
    · have he := h.half i t ht hu
      have hf := (state h i).four (t/2) (by omega)
      rw [show 2*(t/2) = t by omega] at hf
      exact hu (hf.extend (by omega))

end Direct

open Direct in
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
  let pad : Nat → Nat := fun n => Nat.casesOn (motive := fun _ => Nat) n 0 a
  have h := a_rule
  refine ⟨pad, ⟨rfl, h.start, h.odd, h.half, h.triple⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c ⟨h0, h1, ho, hh, ht⟩
    have eq := unique (b := fun i => c (i+1)) ⟨h1, ho, hh, ht⟩ h
    funext n
    cases n with
    | zero => exact h0
    | succ n => exact congrFun eq n
  · rintro (_ | n) hn
    · omega
    · exact (state h n).pos
  · rintro (_ | i) (_ | j) hi hj he
    · omega
    · omega
    · omega
    · exact congrArg Nat.succ (@injective _ h i j he)
  · intro x hx
    obtain ⟨n, hn⟩ := covers h x hx
    exact ⟨n+1, by omega, hn⟩
  · intro L hL
    obtain ⟨i, ho, hp, he, ht⟩ := every_run_length h L hL
    refine ⟨i+1, by omega, ho, hp, ?_, ?_⟩
    · intro j hj
      rw [show i+1+1+j = i+1+j+1 by omega]
      exact he j hj
    · rw [show i+1+1+L = i+1+L+1 by omega]
      exact ht
