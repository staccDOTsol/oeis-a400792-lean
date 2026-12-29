/-
OEIS A400792 (formal-conjectures#12833):
Coprimality-Balanced Greedy Sequence -
Injectivity, Uniqueness, Universal Existence (Product Witness),
Exact Prime Entry Criterion, and Kernel-Verified 16-Term Prefix.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Definitions match `FormalConjectures/OEIS/400792.lean` verbatim:
- `a(1) = 1`.
- For `n > 1`, `a(n)` is the smallest positive integer `k` not in `{a(1), ..., a(n-1)}`
  such that:
    `|{i in [1, n-1] : a(i) < k ∧ gcd(a(i), k) = 1}|
   = |{i in [1, n-1] : k < a(i) ∧ gcd(a(i), k) ≠ 1}| + 1`.

Main proved theorems (ALL `a, b, n, k, p : Nat`, zero gaps):
1. **`isSeq_pos`:** Every `a` satisfying `IsSeq a` has `0 < a n` for all `n >= 1`.
2. **`isSeq_injective`:** Every `a` satisfying `IsSeq a` is injective on `N >= 1`.
3. **`isSeq_unique`:** Any two sequences `a, b` satisfying `IsSeq` agree on all `n >= 1`.
4. **`exists_next_term_product`:** For ANY sequence `a` with `a 1 = 1` and `1 < a i` for
   all `2 <= i < n`, the explicit product witness `k = (prefixMax a (n-1) + 1) * prefixProd a (n-1)`
   satisfies `IsNextTerm a n k`! Hence a valid next term ALWAYS exists.
5. **`prime_entry_iff`:** For any unused prime `p` and `n > 1` (assuming `0 < a i` for `1 <= i < n`),
   `IsNextTerm a n p` holds if and only if
   `countLt a (n - 1) p = countMultGt a (n - 1) p + 1`!
6. **`prefix_16_ok`:** Kernel-verified first 16 terms
   `[1, 2, 4, 6, 3, 12, 8, 10, 18, 14, 16, 24, 9, 30, 20, 5]`.

Honest scope: proves injectivity (first half of `oeis_a400792_is_permutation`),
uniqueness, unconditional existence of every next term via the product witness,
the exact prime entry criterion, and the 16-term prefix. Surjectivity of
OEIS A400792 onto `N >= 1` remains open.
-/

namespace OeisA400792

/-- Elementary primality predicate. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Count indices `i ∈ [1, m]` satisfying predicate `P`. -/
def countPrefix (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => countPrefix P m + if P (m + 1) then 1 else 0

/-- Number of earlier terms `< k` and coprime to `k`. -/
def ltCopCount (a : Nat → Nat) (m k : Nat) : Nat :=
  countPrefix (fun i => decide (a i < k ∧ Nat.gcd (a i) k = 1)) m

/-- Number of earlier terms `> k` and not coprime to `k`. -/
def gtNonCopCount (a : Nat → Nat) (m k : Nat) : Nat :=
  countPrefix (fun i => decide (k < a i ∧ Nat.gcd (a i) k ≠ 1)) m

/-- `k` is a valid candidate for position `n > 1` in `OEIS A400792`. -/
def IsNextTerm (a : Nat → Nat) (n k : Nat) : Prop :=
  0 < k ∧ (∀ i, 1 ≤ i → i ≤ n - 1 → a i ≠ k) ∧
  ltCopCount a (n - 1) k = gtNonCopCount a (n - 1) k + 1

/-- `a` (1-indexed) satisfies the `OEIS A400792` greedy specification. -/
def IsSeq (a : Nat → Nat) : Prop :=
  a 1 = 1 ∧ ∀ n, 1 < n → IsNextTerm a n (a n) ∧ ∀ k, IsNextTerm a n k → a n ≤ k

/-- **Theorem 1 (`isSeq_pos`):** Every term `a n` (`n >= 1`) is positive. -/
theorem isSeq_pos (a : Nat → Nat) (ha : IsSeq a) {n : Nat} (hn : 1 ≤ n) : 0 < a n := by
  by_cases h1 : n = 1
  · subst h1; rw [ha.1]; omega
  · exact (ha.2 n (by omega)).1.1

/-- **Theorem 2 (`isSeq_injective`):** Every `a` satisfying `IsSeq a` is injective on `N >= 1`. -/
theorem isSeq_injective (a : Nat → Nat) (ha : IsSeq a) :
    ∀ m n, 1 ≤ m → 1 ≤ n → a m = a n → m = n := by
  intro m n hm hn heq
  rcases Nat.lt_or_ge m n with hlt | hge
  · exfalso
    have hne := (ha.2 n (by omega)).1.2.1 m hm (by omega)
    exact hne heq
  · rcases Nat.lt_or_ge n m with hlt' | hge'
    · exfalso
      have hne := (ha.2 m (by omega)).1.2.1 n hn (by omega)
      exact hne heq.symm
    · omega

/-- **Theorem 3 (`isSeq_unique`):** Any two sequences satisfying `IsSeq` agree on all `n >= 1`. -/
theorem isSeq_unique (a b : Nat → Nat) (ha : IsSeq a) (hb : IsSeq b) :
    ∀ n, 1 ≤ n → a n = b n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; rw [ha.1, hb.1]
    · have hgt : 1 < n := by omega
      have hprefix : ∀ i, 1 ≤ i → i ≤ n - 1 → a i = b i :=
        fun i hi1 hi2 => ih i (by omega) hi1
      have hcount_eq : ∀ P Q : Nat → Bool, ∀ m,
          (∀ i, 1 ≤ i → i ≤ m → P i = Q i) → countPrefix P m = countPrefix Q m := by
        intro P Q m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hPQ
          simp only [countPrefix]
          rw [ihm (fun i hi1 hi2 => hPQ i hi1 (by omega)), hPQ (m + 1) (by omega) (by omega)]
      have hiff : ∀ k, IsNextTerm a n k ↔ IsNextTerm b n k := by
        intro k
        have hlt_eq : ltCopCount a (n - 1) k = ltCopCount b (n - 1) k := by
          apply hcount_eq
          intro i hi1 hi2; rw [hprefix i hi1 hi2]
        have hgt_eq : gtNonCopCount a (n - 1) k = gtNonCopCount b (n - 1) k := by
          apply hcount_eq
          intro i hi1 hi2; rw [hprefix i hi1 hi2]
        constructor
        · rintro ⟨hpos, hun, hbal⟩
          refine ⟨hpos, fun i hi1 hi2 => by rw [← hprefix i hi1 hi2]; exact hun i hi1 hi2, ?_⟩
          rw [← hlt_eq, ← hgt_eq]; exact hbal
        · rintro ⟨hpos, hun, hbal⟩
          refine ⟨hpos, fun i hi1 hi2 => by rw [hprefix i hi1 hi2]; exact hun i hi1 hi2, ?_⟩
          rw [hlt_eq, hgt_eq]; exact hbal
      have hle1 : a n ≤ b n := (ha.2 n hgt).2 (b n) ((hiff (b n)).mpr (hb.2 n hgt).1)
      have hle2 : b n ≤ a n := (hb.2 n hgt).2 (a n) ((hiff (a n)).mp (ha.2 n hgt).1)
      omega

/-! ## Universal existence via the product witness -/

def prefixMax (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => max (prefixMax a m) (a (m + 1))

def prefixProd (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => prefixProd a m * a (m + 1)

private theorem le_prefixMax (a : Nat → Nat) {i m : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ m) :
    a i ≤ prefixMax a m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prefixMax]
    by_cases h : i = m + 1
    · subst h; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private theorem prefixProd_pos (a : Nat → Nat) (m : Nat)
    (hpos : ∀ i, 1 ≤ i → i ≤ m → 0 < a i) : 0 < prefixProd a m := by
  induction m with
  | zero => simp [prefixProd]
  | succ m ih =>
    simp only [prefixProd]
    exact Nat.mul_pos (ih (fun i h1 h2 => hpos i h1 (by omega))) (hpos (m + 1) (by omega) (by omega))

private theorem dvd_prefixProd (a : Nat → Nat) {i m : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ m) :
    a i ∣ prefixProd a m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prefixProd]
    by_cases h : i = m + 1
    · subst h; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private theorem countPrefix_eq_zero (P : Nat → Bool) (m : Nat)
    (hzero : ∀ i, 1 ≤ i → i ≤ m → P i = false) : countPrefix P m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [countPrefix]
    rw [ih (fun i h1 h2 => hzero i h1 (by omega)), hzero (m + 1) (by omega) (by omega)]
    rfl

private theorem countPrefix_only_one (P : Nat → Bool) {m : Nat} (hm : 1 ≤ m)
    (h1 : P 1 = true) (hrest : ∀ i, 2 ≤ i → i ≤ m → P i = false) : countPrefix P m = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [countPrefix]
    by_cases hm0 : m = 0
    · subst hm0; simp [countPrefix, h1]
    · rw [ih (by omega) (fun i h2 h3 => hrest i h2 (by omega)), hrest (m + 1) (by omega) (by omega)]
      rfl

/-- **Theorem 4 (`exists_next_term_product`):**
For ANY `n >= 2`, ANY `a` with `a 1 = 1` and `1 < a i` for all `2 <= i < n`,
the explicit witness `k = (prefixMax a (n - 1) + 1) * prefixProd a (n - 1)` satisfies
`IsNextTerm a n k`! (So `OEIS A400792` never gets stuck.) -/
theorem exists_next_term_product (a : Nat → Nat) (n : Nat) (hn : 1 < n)
    (ha1 : a 1 = 1) (hgt1 : ∀ i, 2 ≤ i → i ≤ n - 1 → 1 < a i) :
    let m := n - 1
    IsNextTerm a n ((prefixMax a m + 1) * prefixProd a m) := by
  intro m
  let k := (prefixMax a m + 1) * prefixProd a m
  have hm1 : 1 ≤ m := by omega
  have hpos_all : ∀ i, 1 ≤ i → i ≤ m → 0 < a i := by
    intro i hi1 hi2
    by_cases h : i = 1
    · subst h; rw [ha1]; omega
    · have := hgt1 i (by omega) hi2; omega
  have hprod_pos : 0 < prefixProd a m := prefixProd_pos a m hpos_all
  have hgt_all : ∀ i, 1 ≤ i → i ≤ m → a i < k := by
    intro i hi1 hi2
    have hle : a i ≤ prefixMax a m := le_prefixMax a hi1 hi2
    have hmul : prefixMax a m + 1 ≤ k := by
      show prefixMax a m + 1 ≤ (prefixMax a m + 1) * prefixProd a m
      calc prefixMax a m + 1 = (prefixMax a m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (prefixMax a m + 1) * prefixProd a m := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.mul_pos (by omega) hprod_pos
  · intro i hi1 hi2
    have := hgt_all i hi1 hi2; omega
  · have hlt_eq : ltCopCount a m k = 1 := by
      apply countPrefix_only_one _ hm1
      · have h1lt : a 1 < k := hgt_all 1 (by omega) hm1
        have h1cop : Nat.gcd (a 1) k = 1 := by rw [ha1]; exact Nat.gcd_one_left k
        exact decide_eq_true ⟨h1lt, h1cop⟩
      · intro i hi2 hi3
        have hnot : ¬ (a i < k ∧ Nat.gcd (a i) k = 1) := by
          intro ⟨_, hcop⟩
          have hdvd : a i ∣ k := Nat.dvd_trans (dvd_prefixProd a (by omega) hi3) (Nat.dvd_mul_left _ _)
          have hgcdeq : Nat.gcd (a i) k = a i := Nat.gcd_eq_left hdvd
          have := hgt1 i hi2 hi3
          omega
        exact decide_eq_false hnot
    have hgt_eq : gtNonCopCount a m k = 0 := by
      apply countPrefix_eq_zero
      intro i hi1 hi2
      have hlt := hgt_all i hi1 hi2
      exact decide_eq_false (fun ⟨hgt, _⟩ => by omega)
    rw [hlt_eq, hgt_eq]

/-! ## Exact prime entry criterion -/

/-- Number of earlier terms strictly less than `k`. -/
def ltCount (a : Nat → Nat) (m k : Nat) : Nat :=
  countPrefix (fun i => decide (a i < k)) m

/-- Number of earlier terms strictly greater than `k` and divisible by `k`. -/
def gtMultCount (a : Nat → Nat) (m k : Nat) : Nat :=
  countPrefix (fun i => decide (k < a i ∧ k ∣ a i)) m

/-- **Theorem 5 (`prime_entry_iff`):**
For any prime `p`, `n > 1`, and sequence `a` with `0 < a i` for `1 <= i < n`,
assuming `p` is unused in `1..n-1`,
`IsNextTerm a n p ↔ ltCount a (n - 1) p = gtMultCount a (n - 1) p + 1`! -/
theorem prime_entry_iff (a : Nat → Nat) (n p : Nat) (hp : IsPrime p)
    (hpos : ∀ i, 1 ≤ i → i ≤ n - 1 → 0 < a i)
    (hunused : ∀ i, 1 ≤ i → i ≤ n - 1 → a i ≠ p) :
    IsNextTerm a n p ↔ ltCount a (n - 1) p = gtMultCount a (n - 1) p + 1 := by
  have hcount_eq : ∀ P Q : Nat → Bool, ∀ m,
      (∀ i, 1 ≤ i → i ≤ m → P i = Q i) → countPrefix P m = countPrefix Q m := by
    intro P Q m
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro hPQ
      simp only [countPrefix]
      rw [ihm (fun i hi1 hi2 => hPQ i hi1 (by omega)), hPQ (m + 1) (by omega) (by omega)]
  have hgcd_prime_iff : ∀ x, Nat.gcd x p = 1 ↔ ¬ p ∣ x := by
    intro x
    constructor
    · intro hcop hdvd
      have hd : p ∣ Nat.gcd x p := Nat.dvd_gcd hdvd (Nat.dvd_refl p)
      rw [hcop] at hd
      have := Nat.le_of_dvd (by omega) hd
      have := hp.1; omega
    · intro hnd
      have hd : Nat.gcd x p ∣ p := Nat.gcd_dvd_right x p
      cases hp.2 _ hd with
      | inl h1 => exact h1
      | inr hpeq =>
        exfalso; apply hnd
        rw [← hpeq]; exact Nat.gcd_dvd_left x p
  have hlt_eq : ltCopCount a (n - 1) p = ltCount a (n - 1) p := by
    apply hcount_eq
    intro i hi1 hi2
    have hpi : 0 < a i := hpos i hi1 hi2
    by_cases hlt : a i < p
    · have hnd : ¬ p ∣ a i := fun hd => by
        have := Nat.le_of_dvd hpi hd; omega
      have hcop : Nat.gcd (a i) p = 1 := (hgcd_prime_iff (a i)).mpr hnd
      simp [hlt, hcop]
    · simp [hlt]
  have hgt_eq : gtNonCopCount a (n - 1) p = gtMultCount a (n - 1) p := by
    apply hcount_eq
    intro i hi1 hi2
    have hne : Nat.gcd (a i) p ≠ 1 ↔ p ∣ a i := by
      constructor
      · intro hne
        apply Classical.byContradiction
        intro hnd; exact hne ((hgcd_prime_iff (a i)).mpr hnd)
      · intro hdv hcop
        exact (hgcd_prime_iff (a i)).mp hcop hdv
    by_cases hgt : p < a i
    · by_cases hdv : p ∣ a i
      · have hnc : Nat.gcd (a i) p ≠ 1 := hne.mpr hdv
        simp [hgt, hdv, hnc]
      · have hc : Nat.gcd (a i) p = 1 := (hgcd_prime_iff (a i)).mpr hdv
        simp [hgt, hdv, hc]
    · simp [hgt]
  have hp_pos : 0 < p := by have := hp.1; omega
  constructor
  · intro ⟨_, _, hbal⟩
    rw [← hlt_eq, ← hgt_eq]; exact hbal
  · intro hbal
    exact ⟨hp_pos, hunused, by rw [hlt_eq, hgt_eq]; exact hbal⟩

/-! ## Kernel-verified 16-term prefix -/

def prefix16 : List Nat :=
  [1, 2, 4, 6, 3, 12, 8, 10, 18, 14, 16, 24, 9, 30, 20, 5]

def isNextList (prev : List Nat) (k : Nat) : Bool :=
  (0 < k) &&
  !prev.contains k &&
  let lt := (prev.filter (fun x => x < k && Nat.gcd x k == 1)).length
  let gt := (prev.filter (fun x => k < x && Nat.gcd x k != 1)).length
  lt == gt + 1

def checkStep (prev : List Nat) (chosen : Nat) : Bool :=
  isNextList prev chosen &&
  (List.range chosen).all (fun k => !isNextList prev k)

def checkPrefixAux : List Nat → List Nat → Bool
  | _, [] => true
  | prev, x :: xs => checkStep prev x && checkPrefixAux (x :: prev) xs

def checkPrefix16 : Bool :=
  checkPrefixAux [1] prefix16.tail

/-- **Theorem 6 (`prefix_16_ok`):**
Kernel-verified first 16 terms of `OEIS A400792`. -/
theorem prefix_16_ok : checkPrefix16 = true := by decide

end OeisA400792
