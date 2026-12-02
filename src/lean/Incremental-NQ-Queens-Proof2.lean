import Mathlib

namespace IncrementalCyclic

open Function (Bijective)
open Nat (mod_lt)
open Finset (univ)

open scoped Finset

/-!
# Incremental Cyclic Latin Squares Representing `(n, q)`-Queens Solutions for `0 ≤ q ≤ n`

This self-contained Lean 4 file formalizes all definitions, lemmas, and theorems of the companion
paper (*Incremental cyclic Latin squares representing `(n,q)`-queens solutions for `0 ≤ q ≤ n`*).
Following Terence Tao's recommendations for AI-assisted formalizations, the code is structured and
documented in direct one-to-one correspondence with the paper so that every definition, reduction,
case split, and automated proof step (`omega` / `decide`) is transparent to a human reader:

1. **Notation & Definitions (Sections 1--2):**
   - Indices `I^n = [0, n-1]` have type `Fin n`; cells `M^n = [0, n-1]²` have type `Fin n × Fin n`;
     squares `S^n : M^n → I^n` have uncurried type `Fin n × Fin n → Fin n` (matching `M^n → I^n`).
   - Sublevel sets at threshold `k ∈ I^n`: `rowOk` (`R^{n,k}_i`), `colOk` (`C^{n,k}_j`),
     `sDiagOk` (`D^{n,k}_s`), and `dDiagOk` (`D^{n,k}_d`).
   - Five independent core definitions matching Definitions 2.1--2.5:
     `IsNQQueensSolution`, `IsCyclic`, `IsIncremental`, `IsLatin`, and `colPermSquare`
     (`L^{n,p}`).
   - Structural bridge lemmas:
     - `isIncremental_iff_diagsOk`: for a Latin square, `IsIncremental` reduces to the
       sum- and diff-diagonal bounds alone.
     - `colPermSquare_isCyclic`, `colPermSquare_isLatin`, and the converse
       `exists_perm_of_isCyclic_isLatin`: `L^{n,p}` (`Bijective p`) characterizes *all* cyclic
       Latin squares.
2. **Part 1 — `(n, q)`-Queens Representation (Section 3, Theorem 3.1):**
   - `incremental_represents_nq_queens`: every incremental Latin square `L` represents
     `(n, q)`-queens solutions `queensFromSquare n q L` (`M^n_q`) simultaneously for all
     `0 ≤ q ≤ n`, cleanly separating the role of `IsLatin` (exact total count `n * q`) from
     `IsIncremental` (all four line-capacity bounds `≤ q`).
3. **Part 2 — Injective Majorization & Infinite Cyclic Families (Sections 4--5):**
   - `split_mod`, `mod_eq_split_mod`, `split_mod_prop`: replace `(i + p(j)) % n` (variable modulus `n`) with a
     2-branch conditional subtraction so Lean's Presburger arithmetic solver `omega` applies.
   - `diag_le_of_inj_le` (Lemma 4.1) & `exists_incremental`: reduce proving `IsCyclic`,
     `IsLatin`, and `IsIncremental` for `L^{n,p}` to six pure `ℕ`-obligations.
   - `solve_family1` (`n ≡ 1, 5 mod 6, n ≥ 5`), `solve_family2` (`n ≡ 2, 4 mod 6, n ≥ 10`),
     `solve_family3` (`n ≡ 3 mod 6, n ≥ 27`), and `solve_family4` (`n ≡ 0 mod 6, n ≥ 12`),
     combined with `solve_8`, `solve_9`, `solve_15`, `solve_21` (Appendix A) in
     `exists_cyclic_incremental` (Theorem 5.5).
4. **Non-Cyclic Base Cases & Full Existence (Section 6 & Appendix B):**
   - `L4`, `L6` certified as non-cyclic incremental Latin squares via
     `isLatin_and_isIncremental_of_fin_decide` and `decide`, yielding `exists_incremental_ge_4`
     (Theorem 6.1) and `exists_incremental_representing_nq_queens` (Theorem 6.2).
-/

/-- `R^{n,k}_i`: cells `(i, j) ∈ R^n_i` in row `i` with value `s^n_{i,j} ≤ k`. -/
def rowOk
    (n : ℕ)
    (i : Fin n)
    (k : ℕ)
    (S : Fin n × Fin n → Fin n) :
  Finset (Fin n × Fin n) :=
    univ.filter fun ij : Fin n × Fin n =>
        ij.1 = i
      ∧ (S ij).val ≤ k

/-- `C^{n,k}_j`: cells `(i, j) ∈ C^n_j` in column `j` with value `s^n_{i,j} ≤ k`. -/
def colOk
    (n : ℕ)
    (j : Fin n)
    (k : ℕ)
    (S : Fin n × Fin n → Fin n) :
  Finset (Fin n × Fin n) :=
    univ.filter fun ij : Fin n × Fin n =>
        ij.2 = j
      ∧ (S ij).val ≤ k

/-- `D^{n,k}_s`: cells `(i, j) ∈ D^n_s` on sum-diagonal `i + j = s` with value `s^n_{i,j} ≤ k`. -/
def sDiagOk
    (n : ℕ)
    (s : ℕ)
    (k : ℕ)
    (S : Fin n × Fin n → Fin n) :
  Finset (Fin n × Fin n) :=
    univ.filter fun ij : Fin n × Fin n =>
        ij.1.val + ij.2.val = s
      ∧ (S ij).val ≤ k

/-- `D^{n,k}_d`: cells `(i, j) ∈ D^n_d` on diff-diagonal `i - j = d` with value `s^n_{i,j} ≤ k`. -/
def dDiagOk
    (n : ℕ)
    (d : ℤ)
    (k : ℕ)
    (S : Fin n × Fin n → Fin n) :
  Finset (Fin n × Fin n) :=
    univ.filter fun ij : Fin n × Fin n =>
        ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d
      ∧ (S ij).val ≤ k

/-- **Definition 2.1 (`IsNQQueensSolution`):**
    For `0 ≤ q ≤ n`, a subset `M_q ⊆ M^n` is an `(n, q)`-queens solution if it has `n * q` cells
    and at most `q` cells on every row `R^n_i`, column `C^n_j`, sum-diagonal `D^n_s`, and
    diff-diagonal `D^n_d`. -/
def IsNQQueensSolution
    (n q : ℕ)
    (M_q : Finset (Fin n × Fin n)) :
  Prop :=
        #M_q = n * q
      ∧ (∀ i : Fin n, #(M_q.filter fun ij => ij.1 = i) ≤ q)
      ∧ (∀ j : Fin n, #(M_q.filter fun ij => ij.2 = j) ≤ q)
      ∧ (∀ s : ℕ, #(M_q.filter fun ij => ij.1.val + ij.2.val = s) ≤ q)
      ∧ (∀ d : ℤ, #(M_q.filter fun ij => ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d) ≤ q)

/-- **Definition 2.2 (`IsCyclic`):**
    A square `S^n` is cyclic if `s^n_{(i+1) mod n, j} = (s^n_{i,j} + 1) mod n`
    for all `i, j ∈ I^n`. -/
def IsCyclic
    (n : ℕ)
    (S : Fin n × Fin n → Fin n) :
  Prop :=
    ∀ i j : Fin n,
      (S (⟨(i.val + 1) % n, mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩, j)).val
        = ((S (i, j)).val + 1) % n

/-- **Definition 2.3 (`IsIncremental`):**
    A square `S^n` is incremental if for every threshold `k < n`, every row, column,
    sum-diagonal, and diff-diagonal contains at most `k + 1` cells with value `≤ k`. -/
def IsIncremental
    (n : ℕ)
    (S : Fin n × Fin n → Fin n) :
  Prop :=
    ∀ k : ℕ,
      k < n →
          (∀ i : Fin n, #(rowOk n i k S) ≤ k + 1)
        ∧ (∀ j : Fin n, #(colOk n j k S) ≤ k + 1)
        ∧ (∀ s : ℕ, #(sDiagOk n s k S) ≤ k + 1)
        ∧ (∀ d : ℤ, #(dDiagOk n d k S) ≤ k + 1)

/-- **Definition 2.4 (`IsLatin`):**
    A square `S^n` is a Latin square if every row `j ↦ S (i, j)` and every column `i ↦ S (i, j)`
    is a permutation (`Bijective`) of `I^n`. -/
def IsLatin
    (n : ℕ)
    (S : Fin n × Fin n → Fin n) :
  Prop :=
        (∀ i : Fin n, Bijective (fun j => S (i, j)))
      ∧ (∀ j : Fin n, Bijective (fun i => S (i, j)))

/-- **Definition 2.5 (`colPermSquare`):**
    Given a column permutation `p : Fin n → Fin n`, `colPermSquare n p` encodes
    `L^{n,p} : (i, j) ↦ (i + p(j)) mod n`. -/
def colPermSquare
    (n : ℕ)
    (p : Fin n → Fin n) :
  Fin n × Fin n → Fin n :=
    fun (i, j) =>
      ⟨(i.val + (p j).val) % n, mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-!
### Structural Properties Connecting `IsLatin`, `IsIncremental`, `IsCyclic`, and `colPermSquare`
-/

/-- If `f : Fin n → Fin n` is bijective and `k < n`, exactly `k + 1` inputs have `(f x).val ≤ k`. -/
lemma bijectiveOk
    {n k : ℕ} (hk : k < n) (f : Fin n → Fin n) (hf : Bijective f) :
    #(univ.filter fun x : Fin n => (f x).val ≤ k) = k + 1 := by
  have hbij : #(univ.filter fun x : Fin n => (f x).val ≤ k) = #(Finset.range (k + 1)) := by
    apply Finset.card_bij (fun x _ => (f x).val)
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ _ x₂ _ heq
      exact hf.injective (Fin.ext heq)
    · intro y hy
      rw [Finset.mem_range] at hy
      obtain ⟨x, hx⟩ := hf.surjective ⟨y, by omega⟩
      refine ⟨x, ?_, congrArg Fin.val hx⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ x, by rw [hx]; dsimp only; omega⟩
  rw [hbij, Finset.card_range]

/-- In any Latin square `L`, `#(rowOk n i k L) = k + 1` for every row `i` and threshold `k < n`. -/
lemma isLatin_rowOk
    {n k : ℕ} (hk : k < n)
    (L : Fin n × Fin n → Fin n) (hL : IsLatin n L) (i : Fin n) :
    #(rowOk n i k L) = k + 1 := by
  have hcard : #(rowOk n i k L) = #(univ.filter fun j : Fin n => (L (i, j)).val ≤ k) := by
    apply Finset.card_bij (fun ij _ => ij.2)
    · intro ij hij
      rw [rowOk, Finset.mem_filter] at hij
      rcases hij with ⟨_, rfl, hle⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    · intro ij₁ hij₁ ij₂ hij₂ heq
      rw [rowOk, Finset.mem_filter] at hij₁ hij₂
      exact Prod.ext (hij₁.2.1.trans hij₂.2.1.symm) heq
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨(i, j), ?_, rfl⟩
      rw [rowOk, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl, hj.2⟩
  rw [hcard, bijectiveOk hk (fun j => L (i, j)) (hL.1 i)]

/-- In any Latin square `L`, `#(colOk n j k L) = k + 1` for every column `j` and threshold `k < n`. -/
lemma isLatin_colOk
    {n k : ℕ} (hk : k < n)
    (L : Fin n × Fin n → Fin n) (hL : IsLatin n L) (j : Fin n) :
    #(colOk n j k L) = k + 1 := by
  have hcard : #(colOk n j k L) = #(univ.filter fun i : Fin n => (L (i, j)).val ≤ k) := by
    apply Finset.card_bij (fun ij _ => ij.1)
    · intro ij hij
      rw [colOk, Finset.mem_filter] at hij
      rcases hij with ⟨_, rfl, hle⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    · intro ij₁ hij₁ ij₂ hij₂ heq
      rw [colOk, Finset.mem_filter] at hij₁ hij₂
      exact Prod.ext heq (hij₁.2.1.trans hij₂.2.1.symm)
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨(i, j), ?_, rfl⟩
      rw [colOk, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl, hi.2⟩
  rw [hcard, bijectiveOk hk (fun i => L (i, j)) (hL.2 j)]

/-- **Latin-to-Diagonal Reduction (Section 2):**
    Because every Latin square automatically satisfies `|R^{n,k}_i| = k + 1 ≤ k + 1` and
    `|C^{n,k}_j| = k + 1 ≤ k + 1`, a Latin square `L` is incremental (`IsIncremental n L`) iff
    its sum-diagonals and diff-diagonals satisfy `|D^{n,k}_s| ≤ k + 1` and `|D^{n,k}_d| ≤ k + 1`. -/
lemma isIncremental_iff_diagsOk
    (n : ℕ) (L : Fin n × Fin n → Fin n) (hL : IsLatin n L) :
    IsIncremental n L ↔
      ∀ k : ℕ, k < n →
          (∀ s : ℕ, #(sDiagOk n s k L) ≤ k + 1)
        ∧ (∀ d : ℤ, #(dDiagOk n d k L) ≤ k + 1) := by
  constructor
  · intro hInc k hk
    exact ⟨(hInc k hk).2.2.1, (hInc k hk).2.2.2⟩
  · intro hDiag k hk
    refine ⟨fun i => (isLatin_rowOk hk L hL i).le,
            fun j => (isLatin_colOk hk L hL j).le,
            (hDiag k hk).1,
            (hDiag k hk).2⟩

/-- Conditional-subtraction form `split_mod` of `l^{n,p}_{i,j} = (i + p_nat j) % n`
    for `i < n` and `p_nat j < n`. -/
def split_mod (n : ℕ) (p_nat : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i + p_nat j < n then i + p_nat j else i + p_nat j - n

/-- Rewriting `(i + p_nat j) % n` as `split_mod` eliminates `% n` in favor of pure Presburger
    arithmetic (linear integer inequalities), which Lean's `omega` tactic decides directly. -/
lemma mod_eq_split_mod (n : ℕ) (p_nat : ℕ → ℕ) (i j : ℕ) (hi : i < n) (hp : p_nat j < n) :
    (i + p_nat j) % n = split_mod n p_nat i j := by
  dsimp only [split_mod]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have h1 : n ≤ i + p_nat j := by omega
    have h2 : i + p_nat j - n < n := by omega
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]

/-- Two-branch linear disjunction for `split_mod n p_nat i j` (`i + p_nat j < n` vs. `≥ n`). -/
lemma split_mod_prop (n : ℕ) (p_nat : ℕ → ℕ) (i j : ℕ) :
    (i + p_nat j < n ∧ split_mod n p_nat i j = i + p_nat j) ∨
    (i + p_nat j ≥ n ∧ split_mod n p_nat i j = i + p_nat j - n) := by
  dsimp only [split_mod]; split_ifs <;> omega

/-- Every `colPermSquare n p` (`L^{n,p}`) satisfies `IsCyclic` (Section 2). -/
lemma colPermSquare_isCyclic (n : ℕ) (p : Fin n → Fin n) :
    IsCyclic n (colPermSquare n p) := by
  intro i j
  dsimp only [colPermSquare]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

/-- For any permutation `p : Fin n → Fin n` (`Bijective p`), `colPermSquare n p` (`L^{n,p}`)
    is a Latin square (`IsLatin`, Section 2). -/
lemma colPermSquare_isLatin (n : ℕ) (p : Fin n → Fin n) (hp : Bijective p) :
    IsLatin n (colPermSquare n p) := by
  let p_nat : ℕ → ℕ := fun j => if h : j < n then (p ⟨j, h⟩).val else 0
  have hp_val : ∀ j : Fin n, p_nat j.val = (p j).val := fun j => dif_pos j.isLt
  have hL_val : ∀ i j : Fin n, (colPermSquare n p (i, j)).val = split_mod n p_nat i.val j.val := by
    intro i j
    dsimp only [colPermSquare]
    rw [← hp_val j]
    exact mod_eq_split_mod n p_nat i.val j.val i.isLt (by rw [hp_val j]; exact (p j).isLt)
  constructor
  -- Row bijectivity: `j ↦ (i + p(j)) % n` is injective because `p` is injective
  · intro i
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq => ?_, rfl⟩
    have hval : split_mod n p_nat i.val j₁.val = split_mod n p_nat i.val j₂.val := by
      have h1 := congrArg Fin.val heq
      dsimp only at h1
      rw [hL_val i j₁, hL_val i j₂] at h1
      exact h1
    have hp1 : p_nat j₁.val < n := by rw [hp_val j₁]; exact (p j₁).isLt
    have hp2 : p_nat j₂.val < n := by rw [hp_val j₂]; exact (p j₂).isLt
    have hv1 := split_mod_prop n p_nat i.val j₁.val
    have hv2 := split_mod_prop n p_nat i.val j₂.val
    have hp_eq : p_nat j₁.val = p_nat j₂.val := by omega
    rw [hp_val j₁, hp_val j₂] at hp_eq
    exact hp.injective (Fin.ext hp_eq)
  -- Column bijectivity: `i ↦ (i + p(j)) % n` is a cyclic shift of `Fin n`
  · intro j
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ heq => ?_, rfl⟩
    have hval : split_mod n p_nat i₁.val j.val = split_mod n p_nat i₂.val j.val := by
      have h1 := congrArg Fin.val heq
      dsimp only at h1
      rw [hL_val i₁ j, hL_val i₂ j] at h1
      exact h1
    have hi1 := i₁.isLt
    have hi2 := i₂.isLt
    have hp1 : p_nat j.val < n := by rw [hp_val j]; exact (p j).isLt
    have hv1 := split_mod_prop n p_nat i₁.val j.val
    have hv2 := split_mod_prop n p_nat i₂.val j.val
    apply Fin.ext
    omega

/-- **Converse Characterization of Cyclic Latin Squares:**
    Every cyclic Latin square `L` (`IsCyclic n L ∧ IsLatin n L`, `n > 0`) is equal to
    `colPermSquare n p` (`L^{n,p}`) for the top-row permutation `p = fun j => L (0, j)` (`Bijective p`). -/
lemma exists_perm_of_isCyclic_isLatin
    (n : ℕ) (hn : n > 0) (L : Fin n × Fin n → Fin n)
    (hCyc : IsCyclic n L) (hLat : IsLatin n L) :
    ∃ p : Fin n → Fin n, Bijective p ∧ L = colPermSquare n p := by
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨fun j => L (i0, j), hLat.1 i0, ?_⟩
  funext ⟨i, j⟩
  apply Fin.ext
  dsimp only [colPermSquare]
  have hrow : ∀ r : ℕ, (hr : r < n) → (L (⟨r, hr⟩, j)).val = (r + (L (i0, j)).val) % n := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hi0 : (⟨0, hr⟩ : Fin n) = i0 := rfl
      rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (L (i0, j)).isLt]
    | succ r ih =>
      intro hr
      have hr_lt : r < n := by omega
      have hstep := hCyc ⟨r, hr_lt⟩ j
      have hmod : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt hr
      have hfin : (⟨(r + 1) % n, mod_lt _ (Nat.zero_lt_of_lt hr_lt)⟩ : Fin n) = ⟨r + 1, hr⟩ := by
        ext; exact hmod
      rw [hfin, ih hr_lt, Nat.mod_add_mod] at hstep
      rw [hstep]
      congr 1
      omega
  exact hrow i.val i.isLt

/-!
## Part 1: Every Incremental Latin Square Represents `(n, q)`-Queens Solutions (Section 3)

Notice how separating `IsIncremental` and `IsLatin` clarifies the exact role of each hypothesis
in Theorem 3.1 (`incremental_represents_nq_queens`):
- `IsIncremental n S` alone yields all four line-capacity upper bounds `≤ q` (rows, columns,
  sum-diagonals, and diff-diagonals);
- `IsLatin n L` alone yields the exact total queen count `#M^n_q = n * q`.
-/

/-- The `(n, q)`-queens subset `M^n_q` represented by a square `S` for `0 ≤ q ≤ n`:
    `∅` when `q = 0`, and all cells with value `≤ q - 1` when `1 ≤ q ≤ n`
    (equivalently, all cells with value `< q`). -/
def queensFromSquare
    (n q : ℕ)
    (S : Fin n × Fin n → Fin n) :
  Finset (Fin n × Fin n) :=
    if q = 0 then ∅
    else univ.filter fun ij : Fin n × Fin n => (S ij).val ≤ q - 1

/-- Equivalent characterization of `queensFromSquare n q S` (`M^n_q`) using strict inequality `< q`
    uniformly for all `0 ≤ q ≤ n`. -/
lemma queensFromSquare_eq_filter_lt
    (n q : ℕ)
    (S : Fin n × Fin n → Fin n) :
    queensFromSquare n q S = univ.filter fun ij : Fin n × Fin n => (S ij).val < q := by
  unfold queensFromSquare
  split_ifs with hq0
  · subst hq0
    ext ij
    simp
  · ext ij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Every row `R^n_i` of `queensFromSquare n q L` in a Latin square contains exactly `q` queens. -/
lemma queensFromSquare_row_card
    (n q : ℕ) (hq : q ≤ n)
    (L : Fin n × Fin n → Fin n)
    (hLatin : IsLatin n L)
    (i : Fin n) :
    #((queensFromSquare n q L).filter fun ij => ij.1 = i) = q := by
  unfold queensFromSquare
  split_ifs with hq0
  · subst hq0
    simp
  · have heq : ((univ.filter fun ij : Fin n × Fin n => (L ij).val ≤ q - 1).filter
        fun ij => ij.1 = i) = rowOk n i (q - 1) L := by
      ext ij
      simp only [Finset.mem_filter, rowOk, Finset.mem_univ, true_and, and_comm]
    rw [heq, isLatin_rowOk (by omega) L hLatin i]
    omega

/-- Total number of queens in `queensFromSquare n q L` (`M^n_q`) for a Latin square `L` is `n * q`. -/
lemma queensFromSquare_card
    (n q : ℕ) (hq : q ≤ n)
    (L : Fin n × Fin n → Fin n)
    (hLatin : IsLatin n L) :
    #(queensFromSquare n q L) = n * q := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => Finset.mem_univ _)]
  simp [queensFromSquare_row_card n q hq L hLatin]

/-- Every row `R^n_i` of `queensFromSquare n q S` in an incremental square has at most `q` queens. -/
lemma queensFromSquare_row_le
    (n q : ℕ) (hq : q ≤ n)
    (S : Fin n × Fin n → Fin n)
    (hInc : IsIncremental n S) :
    ∀ i : Fin n, #((queensFromSquare n q S).filter fun ij => ij.1 = i) ≤ q := by
  intro i
  unfold queensFromSquare
  split_ifs with hq0
  · subst hq0; simp
  · have heq : ((univ.filter fun ij : Fin n × Fin n => (S ij).val ≤ q - 1).filter
        fun ij => ij.1 = i) = rowOk n i (q - 1) S := by
      ext ij
      simp only [Finset.mem_filter, rowOk, Finset.mem_univ, true_and, and_comm]
    rw [heq]
    have hle := (hInc (q - 1) (by omega)).1 i
    omega

/-- Every column `C^n_j` of `queensFromSquare n q S` in an incremental square has at most `q` queens. -/
lemma queensFromSquare_col_le
    (n q : ℕ) (hq : q ≤ n)
    (S : Fin n × Fin n → Fin n)
    (hInc : IsIncremental n S) :
    ∀ j : Fin n, #((queensFromSquare n q S).filter fun ij => ij.2 = j) ≤ q := by
  intro j
  unfold queensFromSquare
  split_ifs with hq0
  · subst hq0; simp
  · have heq : ((univ.filter fun ij : Fin n × Fin n => (S ij).val ≤ q - 1).filter
        fun ij => ij.2 = j) = colOk n j (q - 1) S := by
      ext ij
      simp only [Finset.mem_filter, colOk, Finset.mem_univ, true_and, and_comm]
    rw [heq]
    have hle := (hInc (q - 1) (by omega)).2.1 j
    omega

/-- Every sum-diagonal `D^n_s` of `queensFromSquare n q S` in an incremental square has at most `q` queens. -/
lemma queensFromSquare_sDiag_le
    (n q : ℕ) (hq : q ≤ n)
    (S : Fin n × Fin n → Fin n)
    (hInc : IsIncremental n S) :
    ∀ s : ℕ, #((queensFromSquare n q S).filter fun ij => ij.1.val + ij.2.val = s) ≤ q := by
  intro s
  unfold queensFromSquare
  split_ifs with hq0
  · subst hq0; simp
  · have heq : ((univ.filter fun ij : Fin n × Fin n => (S ij).val ≤ q - 1).filter
        fun ij => ij.1.val + ij.2.val = s) = sDiagOk n s (q - 1) S := by
      ext ij
      simp only [Finset.mem_filter, sDiagOk, Finset.mem_univ, true_and, and_comm]
    rw [heq]
    have hle := (hInc (q - 1) (by omega)).2.2.1 s
    omega

/-- Every diff-diagonal `D^n_d` of `queensFromSquare n q S` in an incremental square has at most `q` queens. -/
lemma queensFromSquare_dDiag_le
    (n q : ℕ) (hq : q ≤ n)
    (S : Fin n × Fin n → Fin n)
    (hInc : IsIncremental n S) :
    ∀ d : ℤ, #((queensFromSquare n q S).filter fun ij =>
      ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d) ≤ q := by
  intro d
  unfold queensFromSquare
  split_ifs with hq0
  · subst hq0; simp
  · have heq : ((univ.filter fun ij : Fin n × Fin n => (S ij).val ≤ q - 1).filter
        fun ij => ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d) = dDiagOk n d (q - 1) S := by
      ext ij
      simp only [Finset.mem_filter, dDiagOk, Finset.mem_univ, true_and, and_comm]
    rw [heq]
    have hle := (hInc (q - 1) (by omega)).2.2.2 d
    omega

/-- **Theorem 3.1 (`incremental_represents_nq_queens`):**
    For every `n ≥ 4`, every incremental Latin square `L` (`IsLatin n L` and `IsIncremental n L`)
    represents a valid `(n, q)`-queens solution `queensFromSquare n q L` (`M^n_q`)
    for every `0 ≤ q ≤ n`. -/
theorem incremental_represents_nq_queens
    (n q : ℕ) (_h : n ≥ 4) (hq : q ≤ n)
    (L : Fin n × Fin n → Fin n) (hLatin : IsLatin n L) (hInc : IsIncremental n L) :
    IsNQQueensSolution n q (queensFromSquare n q L) :=
  ⟨queensFromSquare_card n q hq L hLatin,
   queensFromSquare_row_le n q hq L hInc,
   queensFromSquare_col_le n q hq L hInc,
   queensFromSquare_sDiag_le n q hq L hInc,
   queensFromSquare_dDiag_le n q hq L hInc⟩

/-!
## Part 2: Injective Majorization (Section 4) and Incremental Cyclic Latin Squares (Section 5)
-/

/-- **Lemma 4.1 (`diag_le_of_inj_le`, Injective Majorization on Diagonals):**
    If `mf_s, mf_d : ℕ → ℕ → ℕ` satisfy `(1)` `mf(i, j) ≤ (S (i, j)).val` and `(2)` `mf` is
    injective along `D^n_s` and `D^n_d`, then `#(sDiagOk n s k S) ≤ k + 1` and
    `#(dDiagOk n d k S) ≤ k + 1` for every threshold `k < n`. -/
lemma diag_le_of_inj_le
    (n : ℕ)
    (S : Fin n × Fin n → Fin n)
    (mf_s mf_d : ℕ → ℕ → ℕ)
    (h_sum_le : ∀ ij : Fin n × Fin n, mf_s ij.1.val ij.2.val ≤ (S ij).val)
    (h_diff_le : ∀ ij : Fin n × Fin n, mf_d ij.1.val ij.2.val ≤ (S ij).val)
    (h_sum_inj : ∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
      i₁ + j₁ = i₂ + j₂ → mf_s i₁ j₁ = mf_s i₂ j₂ → j₁ = j₂)
    (h_diff_inj : ∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
      (i₁ : ℤ) - j₁ = (i₂ : ℤ) - j₂ → mf_d i₁ j₁ = mf_d i₂ j₂ → j₁ = j₂) :
    ∀ k : ℕ, k < n →
        (∀ s : ℕ, #(sDiagOk n s k S) ≤ k + 1)
      ∧ (∀ d : ℤ, #(dDiagOk n d k S) ≤ k + 1) := by
  intro k _hk
  refine ⟨fun s => ?_, fun d => ?_⟩
  -- Sum-diagonal `i + j = s`: `mf_s` maps `sDiagOk` injectively into `range (k + 1)`
  · calc #(sDiagOk n s k S)
      _ ≤ #(Finset.range (k + 1)) := by
        apply Finset.card_le_card_of_injOn (fun ij : Fin n × Fin n => mf_s ij.1.val ij.2.val)
        · intro ij hij
          rw [Finset.mem_coe, sDiagOk, Finset.mem_filter] at hij
          rw [Finset.mem_coe, Finset.mem_range]
          dsimp only
          have hle := h_sum_le ij
          omega
        · intro ij₁ hij₁ ij₂ hij₂ hfeq
          rw [Finset.mem_coe, sDiagOk, Finset.mem_filter] at hij₁ hij₂
          have hj : ij₁.2.val = ij₂.2.val :=
            h_sum_inj ij₁.1.val ij₁.1.isLt ij₁.2.val ij₁.2.isLt
              ij₂.1.val ij₂.1.isLt ij₂.2.val ij₂.2.isLt
              (by omega) hfeq
          have hi : ij₁.1.val = ij₂.1.val := by omega
          exact Prod.ext (Fin.ext hi) (Fin.ext hj)
      _ = k + 1 := Finset.card_range (k + 1)
  -- Diff-diagonal `i - j = d`: `mf_d` maps `dDiagOk` injectively into `range (k + 1)`
  · calc #(dDiagOk n d k S)
      _ ≤ #(Finset.range (k + 1)) := by
        apply Finset.card_le_card_of_injOn (fun ij : Fin n × Fin n => mf_d ij.1.val ij.2.val)
        · intro ij hij
          rw [Finset.mem_coe, dDiagOk, Finset.mem_filter] at hij
          rw [Finset.mem_coe, Finset.mem_range]
          dsimp only
          have hle := h_diff_le ij
          omega
        · intro ij₁ hij₁ ij₂ hij₂ hfeq
          rw [Finset.mem_coe, dDiagOk, Finset.mem_filter] at hij₁ hij₂
          have hj : ij₁.2.val = ij₂.2.val :=
            h_diff_inj ij₁.1.val ij₁.1.isLt ij₁.2.val ij₁.2.isLt
              ij₂.1.val ij₂.1.isLt ij₂.2.val ij₂.2.isLt
              (by omega) hfeq
          have hi : ij₁.1.val = ij₂.1.val := by omega
          exact Prod.ext (Fin.ext hi) (Fin.ext hj)
      _ = k + 1 := Finset.card_range (k + 1)

/-- **The Injective-Majorization Reduction for `colPermSquare` (`L^{n,p}`):**
    Combines `colPermSquare_isCyclic`, `colPermSquare_isLatin`, `isIncremental_iff_diagsOk`,
    and `diag_le_of_inj_le` into six pure `ℕ`-obligations. -/
lemma exists_incremental
    (n : ℕ)
    (p_nat : ℕ → ℕ)
    (mf_s mf_d : ℕ → ℕ → ℕ)
    (hp_lt : ∀ j < n, p_nat j < n)
    (hp_inj : ∀ j₁ < n, ∀ j₂ < n, p_nat j₁ = p_nat j₂ → j₁ = j₂)
    (h_sum_le : ∀ i < n, ∀ j < n, mf_s i j ≤ split_mod n p_nat i j)
    (h_diff_le : ∀ i < n, ∀ j < n, mf_d i j ≤ split_mod n p_nat i j)
    (h_sum_inj : ∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
      i₁ + j₁ = i₂ + j₂ → mf_s i₁ j₁ = mf_s i₂ j₂ → j₁ = j₂)
    (h_diff_inj : ∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
      (i₁ : ℤ) - j₁ = (i₂ : ℤ) - j₂ → mf_d i₁ j₁ = mf_d i₂ j₂ → j₁ = j₂) :
    ∃ p : Fin n → Fin n,
      Bijective p ∧
      IsCyclic n (colPermSquare n p) ∧
      IsLatin n (colPermSquare n p) ∧
      IsIncremental n (colPermSquare n p) := by
  let p : Fin n → Fin n := fun j => ⟨p_nat j.val, hp_lt j.val j.isLt⟩
  have hp_bij : Bijective p := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq => ?_, rfl⟩
    apply Fin.ext
    exact hp_inj j₁.val j₁.isLt j₂.val j₂.isLt (congrArg Fin.val heq)
  have hL_val : ∀ ij : Fin n × Fin n,
      (colPermSquare n p ij).val = split_mod n p_nat ij.1.val ij.2.val := by
    intro ⟨i, j⟩
    exact mod_eq_split_mod n p_nat i.val j.val i.isLt (hp_lt j.val j.isLt)
  have hLat : IsLatin n (colPermSquare n p) := colPermSquare_isLatin n p hp_bij
  have hInc : IsIncremental n (colPermSquare n p) := by
    rw [isIncremental_iff_diagsOk n (colPermSquare n p) hLat]
    exact diag_le_of_inj_le n (colPermSquare n p) mf_s mf_d
      (fun ij => by rw [hL_val ij]; exact h_sum_le ij.1.val ij.1.isLt ij.2.val ij.2.isLt)
      (fun ij => by rw [hL_val ij]; exact h_diff_le ij.1.val ij.1.isLt ij.2.val ij.2.isLt)
      h_sum_inj h_diff_inj
  exact ⟨p, hp_bij, colPermSquare_isCyclic n p, hLat, hInc⟩

/-!
### Family 1 (`F_1`): `n ≡ 1, 5 (mod 6)` (`n ≥ 5`, Lemma 5.1)

When `gcd(n, 6) = 1`, the pure linear permutation `p₁(j) = (-2j) mod n` has:
- Column step `-2 mod n`, which is bijective since `gcd(2, n) = 1`.
- Sum-diagonal step (`i + j = s ⇒ i = s - j`): `(s - j) - 2j = s - 3j mod n`, which is
  already injective on every sum-diagonal since `gcd(3, n) = 1`.
- Diff-diagonal step (`i - j = d ⇒ i = d + j`): `(d + j) - 2j = d - j mod n`, which has
  step `-1 mod n` and is trivially injective on every diff-diagonal.

Because there are no diagonal collisions at all, no downward shifts are needed:
we take `mf_s = split_mod` and `mf_d = split_mod`.
-/

/-- `p₁(j) = (-2j) mod n`, written without `% n` as three linear branches so `omega` applies. -/
def p1_nat (n j : ℕ) : ℕ :=
  if j = 0 then 0
  else if 2 * j < n then n - 2 * j
  else 2 * n - 2 * j

lemma p1_nat_prop (n j : ℕ) :
    (j = 0 ∧ p1_nat n j = 0) ∨
    (j > 0 ∧ 2 * j < n ∧ p1_nat n j = n - 2 * j) ∨
    (j > 0 ∧ 2 * j ≥ n ∧ p1_nat n j = 2 * n - 2 * j) := by
  dsimp only [p1_nat]; split_ifs <;> omega

lemma solve_family1 (n : ℕ) (_h : n ≥ 4)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    ∃ p : Fin n → Fin n,
      Bijective p ∧
      IsCyclic n (colPermSquare n p) ∧
      IsLatin n (colPermSquare n p) ∧
      IsIncremental n (colPermSquare n p) := by
  apply exists_incremental n
    -- with unshifted majorants `mf_s = mf_d = split_mod`
    (p1_nat n) (split_mod n (p1_nat n)) (split_mod n (p1_nat n))
  -- 1. `p₁(j) < n` across all three branches of `p1_nat_prop`
  · intro j hj; have := p1_nat_prop n j; omega
  -- 2. `p₁` is injective: equating branches gives `2(j₂ - j₁) = b * n` with `|j₂ - j₁| < n`;
  --    `omega` uses `hmod : n % 6 = 1 ∨ n % 6 = 5` (`2 ∤ n`) to force `b = 0` and `j₁ = j₂`.
  · intro j₁ hj₁ j₂ hj₂ heq
    have := p1_nat_prop n j₁; have := p1_nat_prop n j₂; omega
  -- 3. `mf_s ≤ split_mod` (trivial since `mf_s = split_mod`)
  · intro i _ j _; exact le_rfl
  -- 4. `mf_d ≤ split_mod` (trivial since `mf_d = split_mod`)
  · intro i _ j _; exact le_rfl
  -- 5. Sum-diagonal injectivity: along `i₁ + j₁ = i₂ + j₂`, `l(i₁, j₁) = l(i₂, j₂)` gives
  --    `3(j₂ - j₁) = b * n`; `omega` uses `hmod` (`3 ∤ n`) to deduce `b = 0`, hence `j₁ = j₂`.
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    have := p1_nat_prop n j₁; have := p1_nat_prop n j₂
    have := split_mod_prop n (p1_nat n) i₁ j₁; have := split_mod_prop n (p1_nat n) i₂ j₂
    omega
  -- 6. Diff-diagonal injectivity: along `i₁ - j₁ = i₂ - j₂`, `l(i₁, j₁) = l(i₂, j₂)` gives
  --    `j₂ - j₁ = b * n` with `|j₂ - j₁| < n`, immediately forcing `j₁ = j₂`.
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    have := p1_nat_prop n j₁; have := p1_nat_prop n j₂
    have := split_mod_prop n (p1_nat n) i₁ j₁; have := split_mod_prop n (p1_nat n) i₂ j₂
    omega

/-!
### Family 2 (`F_2`): `n ≡ 2, 4 (mod 6)`, `n ≥ 10` (Lemma 5.2)

For even `n` not divisible by `3`, let `m = n / 2`. We split the columns into two halves of
length `m` with step `+2` inside each half and a parity-switching jump of `+3` at `j = m`:
- For `0 ≤ j < m`: `p₂(j) = (2j + m + 1) mod n` (covers all residues of parity `(m + 1) mod 2`).
- For `m ≤ j < n`: `p₂(j) = (2(j - m) + m + 4) mod n ≡ (2j + m + 4) mod n`
  (covers all residues of the opposite parity `(m + 4) mod 2`).
(In the 3×3 top-right corner `j = n - 3 + l`, `p₂(j) = m - 2 + 2l`, so the largest unreduced sum
`i + p₂(j)` occurs at `(2, n - 1)` where `2 + p₂(n - 1) = m + 4`. The threshold `n ≥ 10`, i.e.
`m ≥ 5`, ensures `m + 4 < 2m = n`, so `l(i, j) = i + m - 2 + 2l` never wraps modulo `n` in the
corner and satisfies `mf2_s(i, j) = l ≤ l(i, j)`.)

**Where collisions occur and how `mf2_s` and `mf2_d` resolve them:**
- **Sum-diagonals (`i + j = s`):** Inside each half, `i + p₂(j)` has step `+1`. Because the second
  half is shifted by `+3 mod n`, a collision between `j₁ < m ≤ j₂` satisfies `(j₂ - j₁) + 3 = n`,
  i.e. `j₂ - j₁ = n - 3`. This happens ONLY when `j₁ ∈ {0, 1, 2}` and `j₂ ∈ {n - 3, n - 2, n - 1}`
  with `i₂ < 3` (the **3×3 top-right corner**). `mf2_s` shifts those 9 corner cells down to
  `j - (n - 3) ∈ {0, 1, 2}`, which are vacant on those sum-diagonals.
- **Diff-diagonals (`i - j = d`):** Inside each half, `i + p₂(j)` has step `+3`. Since `gcd(3, n) = 1`,
  a cross-half collision satisfies `3(j₂ - j₁ + 1) ≡ 0 (mod n) ⇔ j₂ - j₁ = n - 1`. This happens
  ONLY at `(0, 0)` and `(n - 1, n - 1)` on the main diagonal `d = 0`. `mf2_d` shifts the single
  bottom-right cell `(n - 1, n - 1)` down from `m + 1` to `1`, which is vacant on `d = 0`.
-/

def p2_nat (n j : ℕ) : ℕ :=
  let m := n / 2
  if j < m then
    if 2 * j + m + 1 < n then
      2 * j + m + 1 else
      2 * j + m + 1 - n
  else
    if 2 * (j - m) + m + 4 < n then
      2 * (j - m) + m + 4 else
      2 * (j - m) + m + 4 - n

lemma p2_nat_lt (n j : ℕ) (hj : j < n / 2) :
    (2 * j + n / 2 + 1 < n ∧ p2_nat n j = 2 * j + n / 2 + 1) ∨
    (2 * j + n / 2 + 1 ≥ n ∧ p2_nat n j = 2 * j + n / 2 + 1 - n) := by
  dsimp only [p2_nat]; split_ifs <;> omega

lemma p2_nat_ge (n j : ℕ) (hj : ¬ j < n / 2) :
    (2 * (j - n / 2) + n / 2 + 4 < n ∧ p2_nat n j = 2 * (j - n / 2) + n / 2 + 4) ∨
    (2 * (j - n / 2) + n / 2 + 4 ≥ n ∧ p2_nat n j = 2 * (j - n / 2) + n / 2 + 4 - n) := by
  dsimp only [p2_nat]; split_ifs <;> omega

/-- Sum-diagonal majorant `mf^+_2` for Family 2: shifts the 3×3 top-right corner `i < 3 ∧ j ≥ n - 3`
    down to `j - (n - 3) ∈ {0, 1, 2}`. -/
def mf2_s (n i j : ℕ) : ℕ :=
  if i < 3 ∧ j ≥ n - 3 then j - (n - 3) else split_mod n (p2_nat n) i j

/-- Diff-diagonal majorant `mf^-_2` for Family 2: shifts the single bottom-right corner cell
    `(n - 1, n - 1)` down from `n / 2 + 1` to `1`. -/
def mf2_d (n i j : ℕ) : ℕ :=
  if i = n - 1 ∧ j = n - 1 then 1 else split_mod n (p2_nat n) i j

/-- Flat linear property of `mf2_s` on the first half `j < n / 2`. -/
lemma mf2_sum_lt_prop (n i j : ℕ) (hge : n ≥ 10) (heven : n % 2 = 0) (hi : i < n) (hj : j < n / 2) :
    mf2_s n i j ≤ split_mod n (p2_nat n) i j ∧ mf2_s n i j < n ∧
    (mf2_s n i j = i + 2 * j + n / 2 + 1 ∨
     mf2_s n i j + n = i + 2 * j + n / 2 + 1 ∨
     mf2_s n i j + 2 * n = i + 2 * j + n / 2 + 1) := by
  have hp := p2_nat_lt n j hj
  have hv := split_mod_prop n (p2_nat n) i j
  have hf : mf2_s n i j = split_mod n (p2_nat n) i j := by
    dsimp only [mf2_s]; split_ifs <;> omega
  omega

/-- Flat linear property of `mf2_s` on the second half `j ≥ n / 2`. -/
lemma mf2_sum_ge_prop (n i j : ℕ) (hge : n ≥ 10) (heven : n % 2 = 0) (hi : i < n) (hj : j < n) (hjge : ¬ j < n / 2) :
    mf2_s n i j ≤ split_mod n (p2_nat n) i j ∧ mf2_s n i j < n ∧
    ((i < 3 ∧ j ≥ n - 3 ∧ mf2_s n i j = j - (n - 3)) ∨
     ((i ≥ 3 ∨ j < n - 3) ∧
      (mf2_s n i j + n = i + 2 * j + n / 2 + 4 ∨
       mf2_s n i j + 2 * n = i + 2 * j + n / 2 + 4 ∨
       mf2_s n i j + 3 * n = i + 2 * j + n / 2 + 4))) := by
  have hp := p2_nat_ge n j hjge
  have hv := split_mod_prop n (p2_nat n) i j
  dsimp only [mf2_s]; split_ifs <;> omega

/-- Flat linear property of `mf2_d` on the first half `j < n / 2`. -/
lemma mf2_diff_lt_prop (n i j : ℕ) (hge : n ≥ 10) (heven : n % 2 = 0) (hi : i < n) (hj : j < n / 2) :
    mf2_d n i j ≤ split_mod n (p2_nat n) i j ∧ mf2_d n i j < n ∧
    (mf2_d n i j = i + 2 * j + n / 2 + 1 ∨
     mf2_d n i j + n = i + 2 * j + n / 2 + 1 ∨
     mf2_d n i j + 2 * n = i + 2 * j + n / 2 + 1) := by
  have hp := p2_nat_lt n j hj
  have hv := split_mod_prop n (p2_nat n) i j
  have hf : mf2_d n i j = split_mod n (p2_nat n) i j := by
    dsimp only [mf2_d]; split_ifs <;> omega
  omega

/-- Flat linear property of `mf2_d` on the second half `j ≥ n / 2`. -/
lemma mf2_diff_ge_prop (n i j : ℕ) (hge : n ≥ 10) (heven : n % 2 = 0) (hi : i < n) (hj : j < n) (hjge : ¬ j < n / 2) :
    mf2_d n i j ≤ split_mod n (p2_nat n) i j ∧ mf2_d n i j < n ∧
    ((i = n - 1 ∧ j = n - 1 ∧ mf2_d n i j = 1) ∨
     (i + j < 2 * n - 2 ∧
      (mf2_d n i j + n = i + 2 * j + n / 2 + 4 ∨
       mf2_d n i j + 2 * n = i + 2 * j + n / 2 + 4 ∨
       mf2_d n i j + 3 * n = i + 2 * j + n / 2 + 4))) := by
  have hp := p2_nat_ge n j hjge
  have hv := split_mod_prop n (p2_nat n) i j
  dsimp only [mf2_d]; split_ifs <;> omega

lemma solve_family2 (n : ℕ)
    (hmod : n % 6 = 2 ∨ n % 6 = 4) (hge : n ≥ 10) :
    ∃ p : Fin n → Fin n,
      Bijective p ∧
      IsCyclic n (colPermSquare n p) ∧
      IsLatin n (colPermSquare n p) ∧
      IsIncremental n (colPermSquare n p) := by
  have heven : n % 2 = 0 := by omega
  apply exists_incremental n
  -- with
    (p2_nat n) (mf2_s n) (mf2_d n)
  -- 1. `p₂(j) < n`
  · intro j hj
    by_cases h1 : j < n / 2
    · have := p2_nat_lt n j h1; omega
    · have := p2_nat_ge n j h1; omega
  -- 2. `p₂` is injective: the two halves have opposite parities `(n/2 + 1)` vs `(n/2 + 4)`
  · intro j₁ hj₁ j₂ hj₂ heq
    by_cases h1 : j₁ < n / 2 <;> by_cases h2 : j₂ < n / 2
    · have := p2_nat_lt n j₁ h1; have := p2_nat_lt n j₂ h2; omega
    · have := p2_nat_lt n j₁ h1; have := p2_nat_ge n j₂ h2; omega
    · have := p2_nat_ge n j₁ h1; have := p2_nat_lt n j₂ h2; omega
    · have := p2_nat_ge n j₁ h1; have := p2_nat_ge n j₂ h2; omega
  -- 3. `mf2_s ≤ split_mod`
  · intro i hi j hj
    by_cases h1 : j < n / 2
    · exact (mf2_sum_lt_prop n i j hge heven hi h1).1
    · exact (mf2_sum_ge_prop n i j hge heven hi hj h1).1
  -- 4. `mf2_d ≤ split_mod`
  · intro i hi j hj
    by_cases h1 : j < n / 2
    · exact (mf2_diff_lt_prop n i j hge heven hi h1).1
    · exact (mf2_diff_ge_prop n i j hge heven hi hj h1).1
  -- 5. Sum-diagonal injectivity of `mf2_s` across the 2×2 half-square combinations
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    by_cases h1 : j₁ < n / 2 <;> by_cases h2 : j₂ < n / 2
    · have := mf2_sum_lt_prop n i₁ j₁ hge heven hi₁ h1
      have := mf2_sum_lt_prop n i₂ j₂ hge heven hi₂ h2; omega
    · have := mf2_sum_lt_prop n i₁ j₁ hge heven hi₁ h1
      have := mf2_sum_ge_prop n i₂ j₂ hge heven hi₂ hj₂ h2; omega
    · have := mf2_sum_ge_prop n i₁ j₁ hge heven hi₁ hj₁ h1
      have := mf2_sum_lt_prop n i₂ j₂ hge heven hi₂ h2; omega
    · have := mf2_sum_ge_prop n i₁ j₁ hge heven hi₁ hj₁ h1
      have := mf2_sum_ge_prop n i₂ j₂ hge heven hi₂ hj₂ h2; omega
  -- 6. Diff-diagonal injectivity of `mf2_d` (uses `hmod : n % 6 = 2 ∨ n % 6 = 4` so `3 ∤ n`)
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    by_cases h1 : j₁ < n / 2 <;> by_cases h2 : j₂ < n / 2
    · have := mf2_diff_lt_prop n i₁ j₁ hge heven hi₁ h1
      have := mf2_diff_lt_prop n i₂ j₂ hge heven hi₂ h2; omega
    · have := mf2_diff_lt_prop n i₁ j₁ hge heven hi₁ h1
      have := mf2_diff_ge_prop n i₂ j₂ hge heven hi₂ hj₂ h2; omega
    · have := mf2_diff_ge_prop n i₁ j₁ hge heven hi₁ hj₁ h1
      have := mf2_diff_lt_prop n i₂ j₂ hge heven hi₂ h2; omega
    · have := mf2_diff_ge_prop n i₁ j₁ hge heven hi₁ hj₁ h1
      have := mf2_diff_ge_prop n i₂ j₂ hge heven hi₂ hj₂ h2; omega

/-!
### Family 3 (`F_3`): `n ≡ 3 (mod 6)`, `n ≥ 27` (Lemma 5.3)

When `n ≡ 3 (mod 6)`, `n` is odd and divisible by `3`. Let `k = n / 3`.
Because `n` is odd, a column step of `+3` gives sum-diagonal step `3 - 1 = +2` (`gcd(2, n) = 1`)
and diff-diagonal step `3 + 1 = +4` (`gcd(4, n) = 1`).

We partition `I^n = [0, n - 1]` into three blocks `I_u` of length `k` (`u = j / k ∈ {0, 1, 2}`),
with a `+4` jump between consecutive blocks so that all three residue classes `(2k + 4u) mod 3`
are covered: `p₃(j) = (3j + 2k + 4u) mod n`.
(In the 4×4 top-right corner, the largest unreduced sum `i + p₃(j)` occurs at `(3, n - 1)` where
`p₃(n - 1) = 2k + 5` and `3 + p₃(n - 1) = 2k + 8`. The threshold `n ≥ 27`, i.e. `k ≥ 9`, ensures
`2k + 8 < 3k = n`, so `l(3, n - 1) = 2k + 8` does not wrap modulo `n` to a value `< 2k` before
subtracting `2k` in `mf3_s`.)

**Where collisions occur and how `mf3_s` and `mf3_d` resolve them:**
- **Sum-diagonals (`i + j = s`):** Inside each block, `i + p₃(j)` has step `+2`, and each `+4`
  block jump skips two `+2` residues. Collisions satisfy `2(j₂ - j₁) + 4(u₂ - u₁) ≡ 0 (mod n)`,
  forcing `u₁ = 0, u₂ = 2` and `j₂ - j₁ = n - 4` (the **4×4 top-right corner** `i < 4 ∧ j ≥ n - 4`).
  `mf3_s` shifts those 16 cells down by `k` (`j ∈ {n-4, n-3}`) or `2k` (`j ∈ {n-2, n-1}`),
  landing in the 4 vacant step residues `{k, k + 2, 4, 6}`.
- **Diff-diagonals (`i - j = d`):** Inside each block, `i + p₃(j)` has step `+4`, and each `+4`
  jump skips one `+4` residue. Collisions satisfy `4(j₂ - j₁) + 4(u₂ - u₁) ≡ 0 (mod n)`, forcing
  `u₁ = 0, u₂ = 2` and `j₂ - j₁ = n - 2` (the **2×2 bottom-right corner** `i ≥ n - 2 ∧ j ≥ n - 2`).
  `mf3_d` shifts those 4 cells down by `2k` (`j = n - 2`) or `k` (`j = n - 1`), landing in the
  2 vacant step residues `{0, k + 4}`.
-/

def p3_nat (n j : ℕ) : ℕ :=
  let k := n / 3
  if j < k then
    if 3 * j + 2 * k < n then 3 * j + 2 * k else 3 * j + 2 * k - n
  else if j < 2 * k then
    if 3 * (j - k) + 2 * k + 4 < n then 3 * (j - k) + 2 * k + 4 else 3 * (j - k) + 2 * k + 4 - n
  else
    if 3 * (j - 2 * k) + 2 * k + 8 < n then 3 * (j - 2 * k) + 2 * k + 8
    else 3 * (j - 2 * k) + 2 * k + 8 - n

lemma p3_nat_0 (n j : ℕ) (hj : j < n / 3) :
    (3 * j + 2 * (n / 3) < n ∧ p3_nat n j = 3 * j + 2 * (n / 3)) ∨
    (3 * j + 2 * (n / 3) ≥ n ∧ p3_nat n j = 3 * j + 2 * (n / 3) - n) := by
  dsimp only [p3_nat]; split_ifs <;> omega

lemma p3_nat_1 (n j : ℕ) (hj1 : ¬ j < n / 3) (hj2 : j < 2 * (n / 3)) :
    (3 * (j - n / 3) + 2 * (n / 3) + 4 < n ∧ p3_nat n j = 3 * (j - n / 3) + 2 * (n / 3) + 4) ∨
    (3 * (j - n / 3) + 2 * (n / 3) + 4 ≥ n ∧ p3_nat n j = 3 * (j - n / 3) + 2 * (n / 3) + 4 - n) := by
  dsimp only [p3_nat]; split_ifs <;> omega

lemma p3_nat_2 (n j : ℕ) (hj1 : ¬ j < n / 3) (hj2 : ¬ j < 2 * (n / 3)) :
    (3 * (j - 2 * (n / 3)) + 2 * (n / 3) + 8 < n ∧ p3_nat n j = 3 * (j - 2 * (n / 3)) + 2 * (n / 3) + 8) ∨
    (3 * (j - 2 * (n / 3)) + 2 * (n / 3) + 8 ≥ n ∧ p3_nat n j = 3 * (j - 2 * (n / 3)) + 2 * (n / 3) + 8 - n) := by
  dsimp only [p3_nat]; split_ifs <;> omega

/-- Sum-diagonal majorant `mf^+_3` for Family 3: shifts the 4×4 top-right corner `i < 4 ∧ j ≥ n - 4`
    by `-k` (for `j ∈ {n-4, n-3}`) or `-2k` (for `j ∈ {n-2, n-1}`). -/
def mf3_s (n i j : ℕ) : ℕ :=
  let l := split_mod n (p3_nat n) i j
  let k := n / 3
  if i < 4 ∧ (j = n - 4 ∨ j = n - 3) then l - k
  else if i < 4 ∧ (j = n - 2 ∨ j = n - 1) then l - 2 * k
  else l

/-- Diff-diagonal majorant `mf^-_3` for Family 3: shifts the 2×2 bottom-right corner
    `i ≥ n - 2 ∧ j ≥ n - 2` by `-2k` (at `j = n - 2`) or `-k` (at `j = n - 1`). -/
def mf3_d (n i j : ℕ) : ℕ :=
  let l := split_mod n (p3_nat n) i j
  let k := n / 3
  if i ≥ n - 2 ∧ j = n - 2 then l - 2 * k
  else if i ≥ n - 2 ∧ j = n - 1 then l - k
  else l

lemma mf3_sum_0_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n) (hj : j < n / 3) :
    mf3_s n i j < n ∧
    (mf3_s n i j = i + 3 * j + 2 * (n / 3) ∨
     mf3_s n i j + n = i + 3 * j + 2 * (n / 3) ∨
     mf3_s n i j + 2 * n = i + 3 * j + 2 * (n / 3)) := by
  have hp := p3_nat_0 n j hj
  have hv := split_mod_prop n (p3_nat n) i j
  have hf : mf3_s n i j = split_mod n (p3_nat n) i j := by
    dsimp only [mf3_s]; split_ifs <;> omega
  omega

lemma mf3_sum_1_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n)
    (hj1 : ¬ j < n / 3) (hj2 : j < 2 * (n / 3)) :
    mf3_s n i j < n ∧
    (mf3_s n i j + n = i + 3 * j + 2 * (n / 3) + 4 ∨
     mf3_s n i j + 2 * n = i + 3 * j + 2 * (n / 3) + 4 ∨
     mf3_s n i j + 3 * n = i + 3 * j + 2 * (n / 3) + 4) := by
  have hp := p3_nat_1 n j hj1 hj2
  have hv := split_mod_prop n (p3_nat n) i j
  have hf : mf3_s n i j = split_mod n (p3_nat n) i j := by
    dsimp only [mf3_s]; split_ifs <;> omega
  omega

lemma mf3_sum_2_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n) (hj : j < n)
    (hj1 : ¬ j < n / 3) (hj2 : ¬ j < 2 * (n / 3)) :
    mf3_s n i j < n ∧
    ((i < 4 ∧ (j = n - 4 ∨ j = n - 3) ∧ mf3_s n i j + 3 * n = i + 3 * j + n / 3 + 8) ∨
     (i < 4 ∧ (j = n - 2 ∨ j = n - 1) ∧ mf3_s n i j + 3 * n = i + 3 * j + 8) ∨
     ((i ≥ 4 ∨ j < n - 4) ∧
      (mf3_s n i j + 2 * n = i + 3 * j + 2 * (n / 3) + 8 ∨
       mf3_s n i j + 3 * n = i + 3 * j + 2 * (n / 3) + 8 ∨
       mf3_s n i j + 4 * n = i + 3 * j + 2 * (n / 3) + 8))) := by
  have hp := p3_nat_2 n j hj1 hj2
  have hv := split_mod_prop n (p3_nat n) i j
  dsimp only [mf3_s]
  split_ifs with h1 h2
  · refine ⟨by omega, Or.inl ⟨h1.1, h1.2, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h2.1, h2.2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

lemma mf3_diff_0_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n) (hj : j < n / 3) :
    mf3_d n i j < n ∧
    (mf3_d n i j = i + 3 * j + 2 * (n / 3) ∨
     mf3_d n i j + n = i + 3 * j + 2 * (n / 3) ∨
     mf3_d n i j + 2 * n = i + 3 * j + 2 * (n / 3)) := by
  have hp := p3_nat_0 n j hj
  have hv := split_mod_prop n (p3_nat n) i j
  have hf : mf3_d n i j = split_mod n (p3_nat n) i j := by
    dsimp only [mf3_d]; split_ifs <;> omega
  omega

lemma mf3_diff_1_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n)
    (hj1 : ¬ j < n / 3) (hj2 : j < 2 * (n / 3)) :
    mf3_d n i j < n ∧
    (mf3_d n i j + n = i + 3 * j + 2 * (n / 3) + 4 ∨
     mf3_d n i j + 2 * n = i + 3 * j + 2 * (n / 3) + 4 ∨
     mf3_d n i j + 3 * n = i + 3 * j + 2 * (n / 3) + 4) := by
  have hp := p3_nat_1 n j hj1 hj2
  have hv := split_mod_prop n (p3_nat n) i j
  have hf : mf3_d n i j = split_mod n (p3_nat n) i j := by
    dsimp only [mf3_d]; split_ifs <;> omega
  omega

lemma mf3_diff_2_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n) (hj : j < n)
    (hj1 : ¬ j < n / 3) (hj2 : ¬ j < 2 * (n / 3)) :
    mf3_d n i j < n ∧
    ((i ≥ n - 2 ∧ j = n - 2 ∧ mf3_d n i j + n = i + 2) ∨
     (i ≥ n - 2 ∧ j = n - 1 ∧ mf3_d n i j + 2 * (n / 3) = i + 5) ∨
     ((i < n - 2 ∨ j < n - 2) ∧
      (mf3_d n i j + 2 * n = i + 3 * j + 2 * (n / 3) + 8 ∨
       mf3_d n i j + 3 * n = i + 3 * j + 2 * (n / 3) + 8 ∨
       mf3_d n i j + 4 * n = i + 3 * j + 2 * (n / 3) + 8))) := by
  have hp := p3_nat_2 n j hj1 hj2
  have hv := split_mod_prop n (p3_nat n) i j
  dsimp only [mf3_d]
  split_ifs with h1 h2
  · refine ⟨by omega, Or.inl ⟨h1.1, h1.2, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h2.1, h2.2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

lemma solve_family3 (n : ℕ)
    (hmod : n % 6 = 3) (hge : n ≥ 27) :
    ∃ p : Fin n → Fin n,
      Bijective p ∧
      IsCyclic n (colPermSquare n p) ∧
      IsLatin n (colPermSquare n p) ∧
      IsIncremental n (colPermSquare n p) := by
  apply exists_incremental n
  -- with
    (p3_nat n) (mf3_s n) (mf3_d n)
  -- 1. `p₃(j) < n` across the 3 blocks
  · intro j hj
    by_cases h1 : j < n / 3
    · have := p3_nat_0 n j h1; omega
    · by_cases h2 : j < 2 * (n / 3)
      · have := p3_nat_1 n j h1 h2; omega
      · have := p3_nat_2 n j h1 h2; omega
  -- 2. `p₃` is injective: the 3 blocks have distinct residues mod 3 (`2k`, `2k+4`, `2k+8`)
  · intro j₁ hj₁ j₂ hj₂ heq
    by_cases h1a : j₁ < n / 3 <;> by_cases h2a : j₂ < n / 3
    · have := p3_nat_0 n j₁ h1a; have := p3_nat_0 n j₂ h2a; omega
    · by_cases h2b : j₂ < 2 * (n / 3)
      · have := p3_nat_0 n j₁ h1a; have := p3_nat_1 n j₂ h2a h2b; omega
      · have := p3_nat_0 n j₁ h1a; have := p3_nat_2 n j₂ h2a h2b; omega
    · by_cases h1b : j₁ < 2 * (n / 3)
      · have := p3_nat_1 n j₁ h1a h1b; have := p3_nat_0 n j₂ h2a; omega
      · have := p3_nat_2 n j₁ h1a h1b; have := p3_nat_0 n j₂ h2a; omega
    · by_cases h1b : j₁ < 2 * (n / 3) <;> by_cases h2b : j₂ < 2 * (n / 3)
      · have := p3_nat_1 n j₁ h1a h1b; have := p3_nat_1 n j₂ h2a h2b; omega
      · have := p3_nat_1 n j₁ h1a h1b; have := p3_nat_2 n j₂ h2a h2b; omega
      · have := p3_nat_2 n j₁ h1a h1b; have := p3_nat_1 n j₂ h2a h2b; omega
      · have := p3_nat_2 n j₁ h1a h1b; have := p3_nat_2 n j₂ h2a h2b; omega
  -- 3. `mf3_s ≤ split_mod`
  · intro i _ j _; dsimp only [mf3_s]; split_ifs <;> omega
  -- 4. `mf3_d ≤ split_mod`
  · intro i _ j _; dsimp only [mf3_d]; split_ifs <;> omega
  -- 5. Sum-diagonal injectivity of `mf3_s` across all 3×3 block pairs
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    by_cases h1a : j₁ < n / 3 <;> by_cases h2a : j₂ < n / 3
    · have := mf3_sum_0_prop n i₁ j₁ hmod hge hi₁ h1a
      have := mf3_sum_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h2b : j₂ < 2 * (n / 3)
      · have := mf3_sum_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf3_sum_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_sum_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf3_sum_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
    · by_cases h1b : j₁ < 2 * (n / 3)
      · have := mf3_sum_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_sum_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
      · have := mf3_sum_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_sum_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h1b : j₁ < 2 * (n / 3) <;> by_cases h2b : j₂ < 2 * (n / 3)
      · have := mf3_sum_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_sum_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_sum_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_sum_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
      · have := mf3_sum_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_sum_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_sum_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_sum_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
  -- 6. Diff-diagonal injectivity of `mf3_d` across all 3×3 block pairs
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    by_cases h1a : j₁ < n / 3 <;> by_cases h2a : j₂ < n / 3
    · have := mf3_diff_0_prop n i₁ j₁ hmod hge hi₁ h1a
      have := mf3_diff_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h2b : j₂ < 2 * (n / 3)
      · have := mf3_diff_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf3_diff_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_diff_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf3_diff_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
    · by_cases h1b : j₁ < 2 * (n / 3)
      · have := mf3_diff_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_diff_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
      · have := mf3_diff_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_diff_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h1b : j₁ < 2 * (n / 3) <;> by_cases h2b : j₂ < 2 * (n / 3)
      · have := mf3_diff_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_diff_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_diff_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_diff_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
      · have := mf3_diff_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_diff_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_diff_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_diff_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega

/-!
### Family 4 (`F_4`): `n ≡ 0 (mod 6)`, `n ≥ 12` (Lemma 5.4)

When `6 ∣ n`, both `2 ∣ n` and `3 ∣ n`. Let `m = n / 2` and `k = n / 3`.
We define a 5-piece column permutation `p₄`:
- Three boundary pins `j = 0 ↦ n - 2`, `j = m - 2 ↦ 0`, `j = n - 1 ↦ 2` covering `{0, 2, n - 2}`.
- First main block `1 ≤ j ≤ m - 3`: `p₄(j) = 2j + 2` (covers `{4, 6, ..., n - 4}`).
- Second main block `m - 1 ≤ j ≤ n - 2`: `p₄(j) = 2(j - (m - 1)) + 1` (covers `{1, 3, ..., n - 1}`).
(The threshold `n ≥ 12`, i.e. `m ≥ 6, k ≥ 4`, covers all multiples of `6` above `n = 6`, ensuring
the first main block `1 ≤ j ≤ m - 3` is non-empty and the seam `j = n - 5` lies in `[m - 1, n - 2]`.)

**Where collisions occur and how `mf4_s` and `mf4_d` resolve them:**
- **Sum-diagonals (`i + j = s`):** Inside both main blocks, `i + p₄(j)` has step `+1`, leaving step
  residues `{2, m, m + 1}` vacant. Collisions occur only with the three pins at seams `j = m - 1`
  (`i < n - 1`, shifted by `-1` into `m + 1`), `j = n - 5` (`i + j < n`, shifted by `-(m - 2)` into
  `m`), and `j = n - 1` (`i < 2`, shifted by `-1` into `2`).
- **Diff-diagonals (`i - j = d`):** Inside both main blocks, `i + p₄(j)` has step `+3`. Since
  `3 ∣ n`, Block 1 stays in residue class `d + 2 (mod 3)` and Block 2 stays in `d (mod 3)`, leaving
  `d + 1 (mod 3)` vacant across both blocks! Whenever either block wraps modulo `n` (`j₂ - j₁ = k`),
  `mf4_d` lowers the wrapped tail (`j ≥ 1 + k` in Block 1, `j ≥ m - 1 + k` in Block 2, `i ≥ k`)
  by `-1` or `-2` (with boundary tweaks `-4` for `n = 12` and `-5` for `n ≥ 18` at `j = m - 1 + k,
  i ≥ 2k`), placing all wrapped cells injectively into the vacant residue class `d + 1 (mod 3)`.
-/

def p4_nat (n j : ℕ) : ℕ :=
  let m := n / 2
  if j = 0 then n - 2
  else if j < m - 2 then 2 * j + 2
  else if j = m - 2 then 0
  else if j < n - 1 then 2 * (j - (m - 1)) + 1
  else 2

lemma p4_nat_lt (n j : ℕ) (hj : j < n / 2 - 1) :
    (j = 0 ∧ p4_nat n j = n - 2) ∨
    (1 ≤ j ∧ j < n / 2 - 2 ∧ p4_nat n j = 2 * j + 2) ∨
    (j = n / 2 - 2 ∧ p4_nat n j = 0) := by
  dsimp only [p4_nat]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h3, rfl⟩)
  · omega
  · omega

lemma p4_nat_ge (n j : ℕ) (hge : n ≥ 12) (hj : ¬ j < n / 2 - 1) (hjlt : j < n) :
    (n / 2 - 1 ≤ j ∧ j < n - 1 ∧ p4_nat n j = 2 * (j - (n / 2 - 1)) + 1) ∨
    (j = n - 1 ∧ p4_nat n j = 2) := by
  dsimp only [p4_nat]
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · omega
  · exact Or.inl ⟨by omega, h4, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-- Sum-diagonal majorant `mf^+_4` for Family 4: shifts only at the three seam columns
    `j = m - 1`, `j = n - 5` (for `i + j < n`), and `j = n - 1` (for `i < 2`). -/
def mf4_s (n i j : ℕ) : ℕ :=
  let l := split_mod n (p4_nat n) i j
  let m := n / 2
  if j = m - 1 ∧ i < n - 1 then l - 1
  else if j = n - 5 ∧ i + j < n then l - (m - 2)
  else if j = n - 1 ∧ i < 2 then l - 1
  else l

/-- Diff-diagonal majorant `mf^-_4` for Family 4: shifts the wrapped portions (`j ≥ 1 + k` in block 1
    and `j ≥ m - 1 + k` in block 2, for `i ≥ k`) into the vacant residue class `d + 1 (mod 3)`. -/
def mf4_d (n i j : ℕ) : ℕ :=
  let l := split_mod n (p4_nat n) i j
  let m := n / 2
  let k := n / 3
  if 1 + k ≤ j ∧ j ≤ m - 3 ∧ i ≥ k then l - 1
  else if j = m - 1 + k ∧ i ≥ k ∧ i < 2 * k then l - 1
  else if j = m - 1 + k ∧ i ≥ 2 * k ∧ n = 12 then l - 4
  else if j = m - 1 + k ∧ i ≥ 2 * k ∧ n ≠ 12 then l - 5
  else if m + k ≤ j ∧ j ≤ n - 2 ∧ i ≥ k then l - 2
  else l

lemma mf4_sum_0_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n) (hj : j < n / 2 - 1) :
    mf4_s n i j < n ∧
    ((j = 0 ∧ (mf4_s n i j = i + n - 2 ∨ mf4_s n i j + 2 = i)) ∨
     (1 ≤ j ∧ j < n / 2 - 2 ∧ (mf4_s n i j = i + 2 * j + 2 ∨ mf4_s n i j + n = i + 2 * j + 2)) ∨
     (j = n / 2 - 2 ∧ mf4_s n i j = i)) := by
  have hp := p4_nat_lt n j hj
  have hv := split_mod_prop n (p4_nat n) i j
  have hf : mf4_s n i j = split_mod n (p4_nat n) i j := by
    dsimp only [mf4_s]; split_ifs <;> omega
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h1, h2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨h1, by omega⟩)⟩

lemma mf4_sum_1_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n)
    (hj1 : ¬ j < n / 2 - 1) (hj2 : j < n - 5) :
    mf4_s n i j < n ∧
    ((j = n / 2 - 1 ∧ i < n - 1 ∧ mf4_s n i j = i) ∨
     (j = n / 2 - 1 ∧ i = n - 1 ∧ mf4_s n i j = 0) ∨
     (n / 2 ≤ j ∧ j < n - 5 ∧
      (mf4_s n i j + n = i + 2 * j + 3 ∨ mf4_s n i j + 2 * n = i + 2 * j + 3))) := by
  have hp := p4_nat_ge n j hge hj1 (by omega)
  have hv := split_mod_prop n (p4_nat n) i j
  dsimp only [mf4_s]
  split_ifs with hs1 hs2 hs3
  · refine ⟨by omega, Or.inl ⟨hs1.1, hs1.2, by omega⟩⟩
  · omega
  · omega
  · by_cases hjm : j = n / 2 - 1
    · refine ⟨by omega, Or.inr (Or.inl ⟨hjm, by omega, by omega⟩)⟩
    · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, hj2, by omega⟩)⟩

lemma mf4_sum_2_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n) (hjlt : j < n)
    (hj2 : ¬ j < n - 5) :
    mf4_s n i j < n ∧
    ((j = n - 5 ∧ i < 5 ∧ mf4_s n i j = i + n / 2 - 5) ∨
     (j = n - 1 ∧ i < 2 ∧ mf4_s n i j = i + 1) ∨
     (j = n - 1 ∧ i ≥ 2 ∧ (mf4_s n i j = i + 2 ∨ mf4_s n i j + n = i + 2)) ∨
     (j < n - 1 ∧ (j ≠ n - 5 ∨ i ≥ 5) ∧
      (mf4_s n i j + n = i + 2 * j + 3 ∨ mf4_s n i j + 2 * n = i + 2 * j + 3))) := by
  have hp := p4_nat_ge n j hge (by omega) hjlt
  have hv := split_mod_prop n (p4_nat n) i j
  by_cases hjn1 : j = n - 1
  · have hp1 : p4_nat n j = 2 := by rcases hp with ⟨_, hlt, _⟩ | ⟨_, hp1⟩ <;> omega
    by_cases hi2 : i < 2
    · have hf : mf4_s n i j = split_mod n (p4_nat n) i j - 1 := by
        dsimp only [mf4_s]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inl ⟨hjn1, hi2, by omega⟩)⟩
    · have hf : mf4_s n i j = split_mod n (p4_nat n) i j := by
        dsimp only [mf4_s]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hjn1, by omega, by omega⟩))⟩
  · have hp1 : p4_nat n j = 2 * (j - (n / 2 - 1)) + 1 := by
      rcases hp with ⟨_, _, hp1⟩ | ⟨hjn, _⟩ <;> omega
    by_cases hj5 : j = n - 5 ∧ i < 5
    · have hf : mf4_s n i j = split_mod n (p4_nat n) i j - (n / 2 - 2) := by
        dsimp only [mf4_s]; split_ifs <;> omega
      refine ⟨by omega, Or.inl ⟨hj5.1, hj5.2, by omega⟩⟩
    · have hf : mf4_s n i j = split_mod n (p4_nat n) i j := by
        dsimp only [mf4_s]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

lemma mf4_diff_0_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n) (hj : j < n / 2 - 1) :
    mf4_d n i j < n ∧
    ((j = 0 ∧ (mf4_d n i j = i + n - 2 ∨ mf4_d n i j + 2 = i)) ∨
     (j = n / 2 - 2 ∧ mf4_d n i j = i) ∨
     (1 + n / 3 ≤ j ∧ j ≤ n / 2 - 3 ∧ i ≥ n / 3 ∧ mf4_d n i j + n = i + 2 * j + 1) ∨
     (1 ≤ j ∧ j ≤ n / 2 - 3 ∧ (j < 1 + n / 3 ∨ i < n / 3) ∧
      (mf4_d n i j = i + 2 * j + 2 ∨ mf4_d n i j + n = i + 2 * j + 2))) := by
  have hp := p4_nat_lt n j hj
  have hv := split_mod_prop n (p4_nat n) i j
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hf : mf4_d n i j = split_mod n (p4_nat n) i j := by
      dsimp only [mf4_d]; split_ifs <;> omega
    refine ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · by_cases hw : 1 + n / 3 ≤ j ∧ i ≥ n / 3
    · have hf : mf4_d n i j = split_mod n (p4_nat n) i j - 1 := by
        dsimp only [mf4_d]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hw.1, by omega, hw.2, by omega⟩))⟩
    · have hf : mf4_d n i j = split_mod n (p4_nat n) i j := by
        dsimp only [mf4_d]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨h1, by omega, by omega, by omega⟩))⟩
  · have hf : mf4_d n i j = split_mod n (p4_nat n) i j := by
      dsimp only [mf4_d]; split_ifs <;> omega
    refine ⟨by omega, Or.inr (Or.inl ⟨h1, by omega⟩)⟩

lemma mf4_diff_1_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n)
    (hj1 : ¬ j < n / 2 - 1) (hj2 : j < n / 2 - 1 + n / 3) :
    mf4_d n i j < n ∧
    (mf4_d n i j + n = i + 2 * j + 3 ∨ mf4_d n i j + 2 * n = i + 2 * j + 3) := by
  have hp := p4_nat_ge n j hge hj1 (by omega)
  have hv := split_mod_prop n (p4_nat n) i j
  have hf : mf4_d n i j = split_mod n (p4_nat n) i j := by
    dsimp only [mf4_d]; split_ifs <;> omega
  rcases hp with ⟨_, _, hp1⟩ | ⟨hjn, _⟩ <;> omega

lemma mf4_diff_2_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n) (hjlt : j < n)
    (hj2 : ¬ j < n / 2 - 1 + n / 3) :
    mf4_d n i j < n ∧
    ((j = n / 2 - 1 + n / 3 ∧ n / 3 ≤ i ∧ i < 2 * (n / 3) ∧ mf4_d n i j + n / 3 = i) ∨
     (j = n / 2 - 1 + n / 3 ∧ i ≥ 2 * (n / 3) ∧ n = 12 ∧ mf4_d n i j + 7 = i) ∨
     (j = n / 2 - 1 + n / 3 ∧ i ≥ 2 * (n / 3) ∧ n ≥ 18 ∧ mf4_d n i j + n / 3 + 4 = i) ∨
     (n / 2 + n / 3 ≤ j ∧ j ≤ n - 2 ∧ i ≥ n / 3 ∧ mf4_d n i j + 2 * n = i + 2 * j + 1) ∨
     (j ≤ n - 2 ∧ i < n / 3 ∧
      (mf4_d n i j + n = i + 2 * j + 3 ∨ mf4_d n i j + 2 * n = i + 2 * j + 3)) ∨
     (j = n - 1 ∧ (mf4_d n i j = i + 2 ∨ mf4_d n i j + n = i + 2))) := by
  have hp := p4_nat_ge n j hge (by omega) hjlt
  have hv := split_mod_prop n (p4_nat n) i j
  by_cases hjn1 : j = n - 1
  · have hp1 : p4_nat n j = 2 := by rcases hp with ⟨_, hlt, _⟩ | ⟨_, hp1⟩ <;> omega
    have hf : mf4_d n i j = split_mod n (p4_nat n) i j := by
      dsimp only [mf4_d]; split_ifs <;> omega
    refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hjn1, by omega⟩))))⟩
  · have hp1 : p4_nat n j = 2 * (j - (n / 2 - 1)) + 1 := by
      rcases hp with ⟨_, _, hp1⟩ | ⟨hjn, _⟩ <;> omega
    by_cases hik : i < n / 3
    · have hf : mf4_d n i j = split_mod n (p4_nat n) i j := by
        dsimp only [mf4_d]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hik, by omega⟩))))⟩
    · by_cases hjm : j = n / 2 - 1 + n / 3
      · by_cases hi2k : i < 2 * (n / 3)
        · have hf : mf4_d n i j = split_mod n (p4_nat n) i j - 1 := by
            dsimp only [mf4_d]; split_ifs <;> omega
          refine ⟨by omega, Or.inl ⟨hjm, by omega, hi2k, by omega⟩⟩
        · by_cases hn12 : n = 12
          · have hf : mf4_d n i j = split_mod n (p4_nat n) i j - 4 := by
              dsimp only [mf4_d]; split_ifs <;> omega
            refine ⟨by omega, Or.inr (Or.inl ⟨hjm, by omega, hn12, by omega⟩)⟩
          · have hf : mf4_d n i j = split_mod n (p4_nat n) i j - 5 := by
              dsimp only [mf4_d]; split_ifs <;> omega
            refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hjm, by omega, by omega, by omega⟩))⟩
      · have hf : mf4_d n i j = split_mod n (p4_nat n) i j - 2 := by
          dsimp only [mf4_d]; split_ifs <;> omega
        refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))⟩

lemma solve_family4 (n : ℕ)
    (hmod : n % 6 = 0) (hge : n ≥ 12) :
    ∃ p : Fin n → Fin n,
      Bijective p ∧
      IsCyclic n (colPermSquare n p) ∧
      IsLatin n (colPermSquare n p) ∧
      IsIncremental n (colPermSquare n p) := by
  apply exists_incremental n
  -- with
    (p4_nat n) (mf4_s n) (mf4_d n)
  -- 1. `p₄(j) < n`
  · intro j hj
    by_cases h1 : j < n / 2 - 1
    · have := p4_nat_lt n j h1; omega
    · have := p4_nat_ge n j hge h1 hj; omega
  -- 2. `p₄` is injective
  · intro j₁ hj₁ j₂ hj₂ heq
    by_cases h1 : j₁ < n / 2 - 1 <;> by_cases h2 : j₂ < n / 2 - 1
    · have := p4_nat_lt n j₁ h1; have := p4_nat_lt n j₂ h2; omega
    · have := p4_nat_lt n j₁ h1; have := p4_nat_ge n j₂ hge h2 hj₂; omega
    · have := p4_nat_ge n j₁ hge h1 hj₁; have := p4_nat_lt n j₂ h2; omega
    · have := p4_nat_ge n j₁ hge h1 hj₁; have := p4_nat_ge n j₂ hge h2 hj₂; omega
  -- 3. `mf4_s ≤ split_mod`
  · intro i _ j _; dsimp only [mf4_s]; split_ifs <;> omega
  -- 4. `mf4_d ≤ split_mod`
  · intro i _ j _; dsimp only [mf4_d]; split_ifs <;> omega
  -- 5. Sum-diagonal injectivity of `mf4_s` across the 3×3 column regions
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    by_cases h1a : j₁ < n / 2 - 1 <;> by_cases h2a : j₂ < n / 2 - 1
    · have := mf4_sum_0_prop n i₁ j₁ hmod hge hi₁ h1a
      have := mf4_sum_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h2b : j₂ < n - 5
      · have := mf4_sum_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf4_sum_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_sum_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf4_sum_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
    · by_cases h1b : j₁ < n - 5
      · have := mf4_sum_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_sum_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
      · have := mf4_sum_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_sum_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h1b : j₁ < n - 5 <;> by_cases h2b : j₂ < n - 5
      · have := mf4_sum_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_sum_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_sum_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_sum_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
      · have := mf4_sum_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_sum_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_sum_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_sum_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
  -- 6. Diff-diagonal injectivity of `mf4_d` across the 3×3 column regions
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    by_cases h1a : j₁ < n / 2 - 1 <;> by_cases h2a : j₂ < n / 2 - 1
    · have := mf4_diff_0_prop n i₁ j₁ hmod hge hi₁ h1a
      have := mf4_diff_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h2b : j₂ < n / 2 - 1 + n / 3
      · have := mf4_diff_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf4_diff_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_diff_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf4_diff_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
    · by_cases h1b : j₁ < n / 2 - 1 + n / 3
      · have := mf4_diff_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_diff_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
      · have := mf4_diff_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_diff_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h1b : j₁ < n / 2 - 1 + n / 3 <;> by_cases h2b : j₂ < n / 2 - 1 + n / 3
      · have := mf4_diff_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_diff_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_diff_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_diff_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
      · have := mf4_diff_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_diff_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_diff_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_diff_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega

/-!
### Small Cyclic Cases (Appendix A, Lemma A.1): `n ∈ {8, 9, 15, 21}`

The four infinite families `F_1`--`F_4` cover all `n ≥ 4, n ∉ {4, 6}` except `n = 8` (below the
`n ≥ 10` threshold of `F_2`) and `n ∈ {9, 15, 21}` (below the `n ≥ 27` threshold of `F_3`).
For these four concrete dimensions, `exists_incremental_of_fin_decide` restricts all quantifiers
of `exists_incremental` to `Fin n` and eliminates `i₂` using `omega` via `i₂ = i₁ + j₁ - j₂`
(on sum-diagonals) and `i₂ = i₁ + j₂ - j₁` (on diff-diagonals), reducing diagonal injectivity to
at most `n³` finite triples checked by Lean's kernel `decide` tactic.
-/

lemma exists_incremental_of_fin_decide
    (n : ℕ)
    (p_nat : ℕ → ℕ)
    (mf_s mf_d : ℕ → ℕ → ℕ)
    (h_all :
      (∀ j : Fin n, p_nat j.val < n) ∧
      (∀ j₁ j₂ : Fin n, p_nat j₁.val = p_nat j₂.val → j₁ = j₂) ∧
      (∀ i j : Fin n, mf_s i.val j.val ≤ split_mod n p_nat i.val j.val) ∧
      (∀ i j : Fin n, mf_d i.val j.val ≤ split_mod n p_nat i.val j.val) ∧
      (∀ i₁ j₁ j₂ : Fin n, j₂.val ≤ i₁.val + j₁.val → i₁.val + j₁.val - j₂.val < n →
        mf_s i₁.val j₁.val = mf_s (i₁.val + j₁.val - j₂.val) j₂.val → j₁ = j₂) ∧
      (∀ i₁ j₁ j₂ : Fin n, j₁.val ≤ i₁.val + j₂.val → i₁.val + j₂.val - j₁.val < n →
        mf_d i₁.val j₁.val = mf_d (i₁.val + j₂.val - j₁.val) j₂.val → j₁ = j₂)) :
    ∃ p : Fin n → Fin n,
      Bijective p ∧
      IsCyclic n (colPermSquare n p) ∧
      IsLatin n (colPermSquare n p) ∧
      IsIncremental n (colPermSquare n p) := by
  rcases h_all with ⟨h1, h2, h3, h4, h5, h6⟩
  apply exists_incremental n p_nat mf_s mf_d
  · intro j hj; exact h1 ⟨j, hj⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    exact congrArg Fin.val (h2 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq)
  · intro i hi j hj; exact h3 ⟨i, hi⟩ ⟨j, hj⟩
  · intro i hi j hj; exact h4 ⟨i, hi⟩ ⟨j, hj⟩
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    have hi2_eq : i₁ + j₁ - j₂ = i₂ := by omega
    rw [← hi2_eq] at hfeq
    exact congrArg Fin.val (h5 ⟨i₁, hi₁⟩ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ (by dsimp only; omega) (by dsimp only; omega) hfeq)
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    have hi2_eq : i₁ + j₂ - j₁ = i₂ := by omega
    rw [← hi2_eq] at hfeq
    exact congrArg Fin.val (h6 ⟨i₁, hi₁⟩ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ (by dsimp only; omega) (by dsimp only; omega) hfeq)

def p8_nat : ℕ → ℕ
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 2 | 6 => 7 | _ => 5

def mf8_sum (i j : ℕ) : ℕ :=
  if j = 3 ∧ i < 4 then i + 1
  else if j = 3 ∧ i = 4 then 3
  else split_mod 8 p8_nat i j

def mf8_diff (i j : ℕ) : ℕ :=
  if j = 6 ∧ (i = 5 ∨ i = 6) then i - 5
  else if j = 6 ∧ i = 7 then 5
  else split_mod 8 p8_nat i j

lemma solve_8 :
    ∃ p : Fin 8 → Fin 8,
      Bijective p ∧
      IsCyclic 8 (colPermSquare 8 p) ∧
      IsLatin 8 (colPermSquare 8 p) ∧
      IsIncremental 8 (colPermSquare 8 p) :=
  exists_incremental_of_fin_decide 8 p8_nat mf8_sum mf8_diff (by decide)

def p9_nat : ℕ → ℕ
  | 0 => 0 | 1 => 6 | 2 => 3 | 3 => 1 | 4 => 8 | 5 => 5 | 6 => 2 | 7 => 4 | _ => 7

def mf9_sum (i j : ℕ) : ℕ :=
  if j = 5 ∧ i < 3 then i + 4
  else if j = 5 ∧ i = 3 then 2
  else if j = 6 ∧ i < 2 then i
  else if j = 6 ∧ (i = 2 ∨ i = 3) then 2 * i - 3
  else split_mod 9 p9_nat i j

def mf9_diff (i j : ℕ) : ℕ := split_mod 9 p9_nat i j

lemma solve_9 :
    ∃ p : Fin 9 → Fin 9,
      Bijective p ∧
      IsCyclic 9 (colPermSquare 9 p) ∧
      IsLatin 9 (colPermSquare 9 p) ∧
      IsIncremental 9 (colPermSquare 9 p) :=
  exists_incremental_of_fin_decide 9 p9_nat mf9_sum mf9_diff (by decide)

def p15_nat : ℕ → ℕ
  | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 9 | 4 => 12
  | 5 => 8 | 6 => 5 | 7 => 2 | 8 => 13 | 9 => 1
  | 10 => 4 | 11 => 7 | 12 => 10 | 13 => 14 | _ => 11

def mf15_sum (i j : ℕ) : ℕ := split_mod 15 p15_nat i j

def mf15_diff (i j : ℕ) : ℕ :=
  if j = 13 ∧ i = 10 then 5
  else if j = 13 ∧ 11 ≤ i ∧ i ≤ 14 then i - 8
  else if j = 14 ∧ (i = 5 ∨ i = 6) then i - 5
  else if j = 14 ∧ 7 ≤ i ∧ i ≤ 10 then i - 6
  else if j = 14 ∧ (i = 11 ∨ i = 12 ∨ i = 14) then 2
  else if j = 14 ∧ i = 13 then 1
  else split_mod 15 p15_nat i j

lemma solve_15 :
    ∃ p : Fin 15 → Fin 15,
      Bijective p ∧
      IsCyclic 15 (colPermSquare 15 p) ∧
      IsLatin 15 (colPermSquare 15 p) ∧
      IsIncremental 15 (colPermSquare 15 p) :=
  exists_incremental_of_fin_decide 15 p15_nat mf15_sum mf15_diff (by decide)

def p21_nat : ℕ → ℕ
  | 0 => 0 | 1 => 18 | 2 => 15 | 3 => 12 | 4 => 9 | 5 => 6 | 6 => 3
  | 7 => 7 | 8 => 4 | 9 => 1 | 10 => 14 | 11 => 17 | 12 => 10 | 13 => 16
  | 14 => 2 | 15 => 5 | 16 => 11 | 17 => 8 | 18 => 20 | 19 => 13 | _ => 19

def mf21_sum (i j : ℕ) : ℕ :=
  if j = 7 ∧ i ≤ 12 then i + 6
  else if j = 7 ∧ i = 13 then 13
  else if j = 8 ∧ i ≤ 7 then i + 3
  else if j = 8 ∧ 8 ≤ i ∧ i ≤ 10 then i + 2
  else if j = 8 ∧ (i = 11 ∨ i = 13) then i + 1
  else if j = 8 ∧ i = 12 then 9
  else if j = 9 ∧ i ≤ 7 then i
  else if j = 9 ∧ (i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 12 ∨ i = 13) then i - 2
  else if j = 9 ∧ i = 11 then 7
  else if j = 14 ∧ i ≤ 5 then i + 1
  else if j = 14 ∧ i = 6 then 6
  else if j = 14 ∧ 7 ≤ i ∧ i ≤ 9 then i + 1
  else split_mod 21 p21_nat i j

def mf21_diff (i j : ℕ) : ℕ :=
  if j = 18 ∧ 16 ≤ i ∧ i ≤ 20 then i - 13
  else if j = 19 ∧ 14 ≤ i ∧ i ≤ 16 then i - 14
  else if j = 19 ∧ 17 ≤ i ∧ i ≤ 20 then i - 17
  else split_mod 21 p21_nat i j

lemma solve_21 :
    ∃ p : Fin 21 → Fin 21,
      Bijective p ∧
      IsCyclic 21 (colPermSquare 21 p) ∧
      IsLatin 21 (colPermSquare 21 p) ∧
      IsIncremental 21 (colPermSquare 21 p) :=
  exists_incremental_of_fin_decide 21 p21_nat mf21_sum mf21_diff (by decide)

/-- **Theorem 5.5 (`exists_cyclic_incremental`):**
    For every `n ≥ 4` with `n ∉ {4, 6}`, there exists a permutation `p : Fin n → Fin n`
    such that `colPermSquare n p` (`L^{n,p}`) is an incremental cyclic Latin square
    (`IsCyclic`, `IsLatin`, and `IsIncremental`). -/
theorem exists_cyclic_incremental
    (n : ℕ) (h : n ≥ 4) (hn : n ≠ 4 ∧ n ≠ 6) :
    ∃ p : Fin n → Fin n,
          Bijective p
        ∧ IsCyclic n (colPermSquare n p)
        ∧ IsLatin n (colPermSquare n p)
        ∧ IsIncremental n (colPermSquare n p) := by
  have hmod :
      (n % 6 = 1 ∨ n % 6 = 5) ∨
      ((n % 6 = 2 ∨ n % 6 = 4) ∧ (n = 8 ∨ n ≥ 10)) ∨
      (n % 6 = 3 ∧ (n = 9 ∨ n = 15 ∨ n = 21 ∨ n ≥ 27)) ∨
      (n % 6 = 0 ∧ n ≥ 12) := by omega
  rcases hmod with h1 | ⟨h2, rfl | hge⟩ | ⟨h3, rfl | rfl | rfl | hge⟩ | ⟨h4, hge⟩
  · exact solve_family1 n h h1
  · exact solve_8
  · exact solve_family2 n h2 hge
  · exact solve_9
  · exact solve_15
  · exact solve_21
  · exact solve_family3 n h3 hge
  · exact solve_family4 n h4 hge

/-!
## Non-Cyclic Incremental Latin Squares for `n ∈ {4, 6}` (Appendix B) and Full Existence (Section 6)
-/

/-- Explicit (non-cyclic) `4 × 4` incremental Latin square `L^4`:
    `2 0 1 3`
    `1 3 2 0`
    `0 2 3 1`
    `3 1 0 2` -/
def L4_nat : ℕ → ℕ → ℕ
  | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 1 | 0, _ => 3
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 2 | 1, _ => 0
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, _ => 1
  | _, 0 => 3 | _, 1 => 1 | _, 2 => 0 | _, _ => 2

def L4 : Fin 4 × Fin 4 → Fin 4
  | (i, j) => ⟨L4_nat i.val j.val % 4, mod_lt _ (by decide)⟩

/-- Explicit (non-cyclic) `6 × 6` incremental Latin square `L^6`:
    `1 0 2 3 5 4`
    `3 1 4 0 2 5`
    `4 3 5 2 1 0`
    `0 2 1 5 4 3`
    `2 5 0 4 3 1`
    `5 4 3 1 0 2` -/
def L6_nat : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 5 | 0, _ => 4
  | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 4 | 1, 3 => 0 | 1, 4 => 2 | 1, _ => 5
  | 2, 0 => 4 | 2, 1 => 3 | 2, 2 => 5 | 2, 3 => 2 | 2, 4 => 1 | 2, _ => 0
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 5 | 3, 4 => 4 | 3, _ => 3
  | 4, 0 => 2 | 4, 1 => 5 | 4, 2 => 0 | 4, 3 => 4 | 4, 4 => 3 | 4, _ => 1
  | _, 0 => 5 | _, 1 => 4 | _, 2 => 3 | _, 3 => 1 | _, 4 => 0 | _, _ => 2

def L6 : Fin 6 × Fin 6 → Fin 6
  | (i, j) => ⟨L6_nat i.val j.val % 6, mod_lt _ (by decide)⟩

/-- Helper lemma to verify `IsLatin n L ∧ IsIncremental n L` on a finite square using `decide`,
    relying on `isIncremental_iff_diagsOk` to discharge row and column sublevel bounds. -/
lemma isLatin_and_isIncremental_of_fin_decide (n : ℕ) (L : Fin n × Fin n → Fin n)
    (h_decide :
      (∀ i j₁ j₂ : Fin n, L (i, j₁) = L (i, j₂) → j₁ = j₂) ∧
      (∀ j i₁ i₂ : Fin n, L (i₁, j) = L (i₂, j) → i₁ = i₂) ∧
      (∀ k : Fin n, ∀ s : Fin (2 * n - 1),
        #(sDiagOk n s.val k.val L) ≤ k.val + 1) ∧
      (∀ k : Fin n, ∀ d : Fin (2 * n - 1),
        #(dDiagOk n ((d.val : ℤ) - ((n : ℤ) - 1)) k.val L) ≤ k.val + 1)) :
    IsLatin n L ∧ IsIncremental n L := by
  rcases h_decide with ⟨hrow, hcol, hsum, hdiff⟩
  have hLat : IsLatin n L := by
    constructor
    · intro i; rw [Fintype.bijective_iff_injective_and_card]; exact ⟨hrow i, rfl⟩
    · intro j; rw [Fintype.bijective_iff_injective_and_card]; exact ⟨hcol j, rfl⟩
  refine ⟨hLat, (isIncremental_iff_diagsOk n L hLat).mpr ?_⟩
  intro k hk
  refine ⟨?_, ?_⟩
  · intro s
    by_cases hs : s < 2 * n - 1
    · exact hsum ⟨k, hk⟩ ⟨s, hs⟩
    · have hemp : sDiagOk n s k L = ∅ := by
        ext ⟨i, j⟩
        simp only [sDiagOk, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        have := i.isLt; have := j.isLt; omega
      rw [hemp, Finset.card_empty]; omega
  · intro d
    by_cases hd : -(n : ℤ) + 1 ≤ d ∧ d ≤ (n : ℤ) - 1
    · let d_nat : ℕ := (d + ((n : ℤ) - 1)).toNat
      have hd_lt : d_nat < 2 * n - 1 := by omega
      have hd_eq : ((d_nat : ℤ) - ((n : ℤ) - 1)) = d := by omega
      rw [← hd_eq]
      exact hdiff ⟨k, hk⟩ ⟨d_nat, hd_lt⟩
    · have hemp : dDiagOk n d k L = ∅ := by
        ext ⟨i, j⟩
        simp only [dDiagOk, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        have := i.isLt; have := j.isLt; omega
      rw [hemp, Finset.card_empty]; omega

lemma isLatin_and_isIncremental_L4 : IsLatin 4 L4 ∧ IsIncremental 4 L4 :=
  isLatin_and_isIncremental_of_fin_decide 4 L4 (by decide)

/-- `L^4` is non-cyclic: at `(i, j) = (0, 0)`, `L^4(1, 0) = 1 ≠ (L^4(0, 0) + 1) mod 4 = 3`. -/
lemma not_isCyclic_L4 : ¬ IsCyclic 4 L4 := by
  intro h; have := h 0 0; revert this; decide

lemma isLatin_and_isIncremental_L6 : IsLatin 6 L6 ∧ IsIncremental 6 L6 :=
  isLatin_and_isIncremental_of_fin_decide 6 L6 (by decide)

/-- `L^6` is non-cyclic: at `(i, j) = (0, 0)`, `L^6(1, 0) = 3 ≠ (L^6(0, 0) + 1) mod 6 = 2`. -/
lemma not_isCyclic_L6 : ¬ IsCyclic 6 L6 := by
  intro h; have := h 0 0; revert this; decide

/-- **Theorem 6.1 (`exists_incremental_ge_4`):**
    For every `n ≥ 4`, there exists an incremental `n × n` Latin square `L`
    (`IsLatin n L ∧ IsIncremental n L`: cyclic `colPermSquare n p` for `n ∉ {4, 6}`,
    and non-cyclic `L4`, `L6` for `n ∈ {4, 6}`). -/
theorem exists_incremental_ge_4
    (n : ℕ) (hge : n ≥ 4) :
    ∃ L : Fin n × Fin n → Fin n, IsLatin n L ∧ IsIncremental n L := by
  by_cases h4 : n = 4
  · subst h4
    exact ⟨L4, isLatin_and_isIncremental_L4⟩
  · by_cases h6 : n = 6
    · subst h6
      exact ⟨L6, isLatin_and_isIncremental_L6⟩
    · obtain ⟨p, _hp_bij, _hCyc, hLat, hInc⟩ := exists_cyclic_incremental n hge ⟨h4, h6⟩
      exact ⟨colPermSquare n p, hLat, hInc⟩

/-- **Theorem 6.2 (`exists_incremental_representing_nq_queens`):**
    For every `n ≥ 4`, there exists an incremental `n × n` Latin square `L`
    (`IsLatin n L ∧ IsIncremental n L`) simultaneously representing `(n, q)`-queens solutions
    `queensFromSquare n q L` (`M^n_q`) for all `0 ≤ q ≤ n`. -/
theorem exists_incremental_representing_nq_queens
    (n : ℕ) (hge : n ≥ 4) :
    ∃ L : Fin n × Fin n → Fin n,
          IsLatin n L
        ∧ IsIncremental n L
        ∧ ∀ q : ℕ, q ≤ n → IsNQQueensSolution n q (queensFromSquare n q L) := by
  obtain ⟨L, hLat, hInc⟩ := exists_incremental_ge_4 n hge
  exact ⟨L, hLat, hInc, fun q hq => incremental_represents_nq_queens n q hge hq L hLat hInc⟩

end IncrementalCyclic
