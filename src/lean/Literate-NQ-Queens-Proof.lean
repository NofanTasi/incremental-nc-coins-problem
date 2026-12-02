import Mathlib

namespace IncrementalCyclic

open Function (Bijective)
open Nat (mod_lt)
open Finset (univ)

open scoped Finset

/-!
@title: Incremental cyclic Latin squares representing \\ $(n,q)$-queens solutions for $0 \le q \le n$
@author: Marc Duponcheel and Luc Duponcheel

\begin{abstract}
\noindent The \emph{$n$-queens problem} allows \emph{at most $1$ queen} on any row, column,
sum-diagonal, or diff-diagonal. Case $n = 1$ has a trivial unique solution and cases $n = 2$ and
$n = 3$ have no solution. Therefore \emph{we limit ourselves to $n \ge 4$}.

\vspace{4pt}
\noindent The \emph{$(n,q)$-queens problem} extends the $n$-queens problem to any $q$ with
$0 \le q \le n$~\cite{LLW1990}.

\vspace{4pt}
\noindent
An \emph{incremental Latin square} `L : Square n` represents, for all `0 ≤ q ≤ n`,
$(n,q)$-queens solutions `queensFromSquare n q L` (Section~\ref{sec:ils}, Theorem~\ref{thm:main1}).

\vspace{4pt}
\noindent Using the \emph{injective-majorization principle} (Section~\ref{sec:im},
Lemma~\ref{lem:inj-maj}), we construct and verify:
\begin{itemize}[nosep,topsep=2pt]
  \item general incremental \emph{cyclic} Latin squares, `colPermSquare n cp`, for every `n ≥ 4` with
  `n ≠ 4 ∧ n ≠ 6` (Section~\ref{sec:icls}, Theorem~\ref{thm:main2}), via four families
  \begin{itemize}[nosep,topsep=2pt]
  \item `n % 6 = 1 ∨ n % 6 = 5` for `n ≥ 5`,
  \item `n % 6 = 2 ∨ n % 6 = 4` for `n ≥ 10`,
  \item `n % 6 = 3` for `n ≥ 27`,
  \item `n % 6 = 0` for `n ≥ 12`,
  \end{itemize}
  (proofs in Appendix~\ref{app:families}), together with general incremental \emph{cyclic} Latin
  squares for natural numbers that are not covered by the above families,
  `n ∈ {8, 9, 15, 21}` (Appendix~\ref{app:small}, Lemma~\ref{lem:small}),
  \item specific incremental \emph{non-cyclic} Latin squares `L4` and `L6` for `n ∈ {4, 6}`,
  where no cyclic solution exists (Appendix~\ref{app:noncyclic}, Lemma~\ref{lem:L4L6}), yielding
  full existence for all `n ≥ 4` (Section~\ref{sec:combined}, Theorems~\ref{thm:main3}
  and~\ref{thm:main4}).
\end{itemize}

\vspace{4pt}
\noindent \textbf{Literate Lean~4 format.} This document is generated directly from a valid,
machine-checked Lean~4 source file. Because the paper prose lives inside Lean module documentation
blocks (`/-! ... -/`) interleaved with the actual Lean~4 code, a \emph{single unified notation} is
used throughout: the Lean types, definitions, lemmas, and theorems \emph{are} the mathematical
statements of the paper.

\vspace{6pt}
\noindent Repositories:
\begin{itemize}[nosep,topsep=2pt]
  \item Companion repo~\cite{CompanionRepo}:
  {\scriptsize\url{https://github.com/NofanTasi/incremental-nc-coins-problem}},
  \item Palomar Lean~4 repo~\cite{PalomarLean}:
  {\scriptsize\url{https://github.com/LucDuponcheelAtGitHub/incremental-nc-coins}}.
\end{itemize}

\noindent MathOverflow and Puzzling SE (using \emph{coins} instead of \emph{queens} terminology):
\begin{itemize}[nosep,topsep=2pt]
  \item \href{https://mathoverflow.net/questions/510135}{MO \#510135}~\cite{MO510135},
  \item \href{https://puzzling.stackexchange.com/questions/138939}{PSE \#138939}~\cite{PSE138939},
  \item \href{https://mathoverflow.net/questions/516225}{MO \#516225}~\cite{MO516225}.
\end{itemize}

\end{abstract}

### Related Work, Improvements, and Innovation {#sec:related}

*Bell and Stevens*~\cite{BS2009} survey $n$-queens and Latin-square results.

*Le, Li, and Wang*~\cite{LLW1990} introduced the $(n,q)$-queens problem, constructing solutions
*separately* for each $q \in \{0, \dots, n\}$ through an intricate case analysis; generating *one*
solution takes $O(n^2)$ time, while naive diagonal verification across all thresholds takes $O(n^3)$
time.

*Incremental* Latin squares `L : Square n` construct $(n,q)$-queens solutions
*simultaneously* for all `0 ≤ q ≤ n` as sublevel sets `queensFromSquare n q L`. Generating *all*
`n + 1` solutions takes $O(n^2)$ time, and the *injective-majorization principle*
(Lemma~\ref{lem:inj-maj}, `sliceOk_le_of_inj_le` and `diag_le_of_inj_le`) replaces $O(n^3)$ diagonal
counting with a single majorized injection in each diagonal direction.

*Cavenagh and Wanless*~\cite{CW2010} study *unpermuted* Cayley squares `(i, j) ↦ (i + j) % n` of
$\mathbb{Z}_n$ without diagonal constraints, whereas our *cyclic incremental Latin squares* are
*column-permuted* ones, `colPermSquare n cp`, mapping `(i, j) ↦ (i + cp j) % n`, which exist
for *all* `n ≥ 4` except `n ∈ {4, 6}`.

*Mirzavaziri and Yaqubi*~\cite{MY2026} study cyclic Latin Eulerian numbers, unrelated to diagonal
constraints.

## Board Cells, Squares, and Threshold Slices {#sec:notation}

We begin with the Lean~4 module header importing `Mathlib` and opening standard namespaces for
bijections (`Function.Bijective`), modular bounds (`Nat.mod_lt`), and finite sets (`Finset`,
where `univ` is the full finite domain and `#A` denotes the cardinality of `A : Finset α`):

@lean-header

We continue with some abbreviations.
-/

abbrev Index n := Fin n

abbrev Cell n := Index n × Index n

abbrev CellSet n := Finset (Cell n)

abbrev Square n := Cell n → Fin n

abbrev CellPred n := Cell n → Prop

/-!
Throughout this file:
- A zero-based board *index* in `{0, ..., n - 1}` has type `Index n`, carrying both
  - a natural-number value `i.val : ℕ`,
  - the evidence `i.isLt : i.val < n`.
- A board *cell* has type `Cell n`. Along the board:
  - *row* `i : Index n` consists of cells `ij` with `ij.1 = i`;
  - *column* `j : Index n` consists of cells `ij` with `ij.2 = j`;
  - *sum-diagonal* `s : ℕ` consists of cells `ij` with `ij.1.val + ij.2.val = s` \\
    (non-empty for `0 ≤ s ≤ 2 * (n - 1)`);
  - *diff-diagonal* `d : ℤ` consists of cells `ij` with `(ij.1.val : ℤ) - (ij.2.val : ℤ) = d` \\
    (non-empty for `-(n - 1) ≤ d ≤ n - 1`).
- A *square* is a function `S` of type `Square n`, assigning to each cell
  `ij` a value `(S ij).val < n` \\
  (`S` is written `L` when it is a Latin square).

Any `i : Index n` witnesses `i.pos : 0 < n`, allowing `shiftIndex i k` to shift `i` by `k : ℕ`
modulo `n`:
-/

def shiftIndex {n : ℕ} (i : Index n) (k : ℕ) : Index n :=
  ⟨(i.val + k) % n, mod_lt _ i.pos⟩

/-!
Given a threshold `k : ℕ` and any decidable cell predicate
`CP` of type `CellPred n`, the general *sublevel slice* `sliceOk n CP k S` collects all cells
satisfying `CP ij` and `(S ij).val ≤ k`.
-/

def sliceOk (n : ℕ) (CP : CellPred n) [DecidablePred CP] (k : ℕ) (S : Square n) :
    CellSet n :=
  univ.filter fun ij : Cell n => CP ij ∧ (S ij).val ≤ k

/-!
Specializing `CP` to a row, column, sum-diagonal, or
diff-diagonal yields `rowOk`, `colOk`, `sDiagOk`, and `dDiagOk`:
-/

def rowOk (n : ℕ) (i : Index n) (k : ℕ) (S : Square n) :
    CellSet n :=
  sliceOk n (fun ij => ij.1 = i) k S

def colOk (n : ℕ) (j : Index n) (k : ℕ) (S : Square n) :
    CellSet n :=
  sliceOk n (fun ij => ij.2 = j) k S

def sDiagOk (n : ℕ) (s : ℕ) (k : ℕ) (S : Square n) :
    CellSet n :=
  sliceOk n (fun ij => ij.1.val + ij.2.val = s) k S

def dDiagOk (n : ℕ) (d : ℤ) (k : ℕ) (S : Square n) :
    CellSet n :=
  sliceOk n (fun ij => ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d) k S

/-!
## Core Definitions and Structural Lemmas {#sec:defs}

We state the five core concepts directly as independent Lean~4 definitions so that no proof target
is baked into the definitions in advance.

\begin{definition}\label{def:qc}
For `0 ≤ q ≤ n`, a cell set `CS : CellSet n` is an \emph{$(n,q)$-queens solution}
if `#CS = n * q` and every row, column, sum-diagonal, and diff-diagonal contains at most `q` cells
of `CS`.
\end{definition}
-/

def IsNQQueensSolution (n q : ℕ) (CS : CellSet n) : Prop :=
      #CS = n * q
    ∧ (∀ i : Index n, #(CS.filter fun ij => ij.1 = i) ≤ q)
    ∧ (∀ j : Index n, #(CS.filter fun ij => ij.2 = j) ≤ q)
    ∧ (∀ s : ℕ, #(CS.filter fun ij => ij.1.val + ij.2.val = s) ≤ q)
    ∧ (∀ d : ℤ, #(CS.filter fun ij => ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d) ≤ q)

/-!
\begin{definition}\label{def:cs}
A square `S : Square n` is \emph{cyclic} if stepping down `1` row
modulo `n` increments every entry by `1` modulo `n`:
\end{definition}
-/

def IsCyclic (n : ℕ) (S : Square n) : Prop :=
  ∀ i j : Index n,
    (S (shiftIndex i 1, j)).val = ((S (i, j)).val + 1) % n

/-!
\begin{definition}\label{def:is}
A square `S : Square n` is \emph{incremental} if for every
threshold `k < n`, each sublevel slice `rowOk`, `colOk`, `sDiagOk`, and `dDiagOk` has cardinality
at most `k + 1`.
\end{definition}
-/

def IsIncremental (n : ℕ) (S : Square n) : Prop :=
  ∀ k : ℕ, k < n →
      (∀ i : Index n, #(rowOk n i k S) ≤ k + 1)
    ∧ (∀ j : Index n, #(colOk n j k S) ≤ k + 1)
    ∧ (∀ s : ℕ, #(sDiagOk n s k S) ≤ k + 1)
    ∧ (∀ d : ℤ, #(dDiagOk n d k S) ≤ k + 1)

/-!
\begin{definition}\label{def:ls}
A square `S : Square n` is a \emph{Latin square} if every row slice
`fun j => S (i, j)` and every column slice `fun i => S (i, j)` is a bijection of `Fin n`.
\end{definition}
-/

def IsLatin (n : ℕ) (S : Square n) : Prop :=
      (∀ i : Index n, Bijective (fun j => S (i, j)))
    ∧ (∀ j : Index n, Bijective (fun i => S (i, j)))

/-!
\begin{definition}\label{def:pils}
Given a column perumutation `cp : Index n → Index n`, `colPermSquare n cp` is
the shifted Cayley square mapping `fun (i, j) => (i.val + (cp j).val) % n`.
\end{definition}
-/

def colPermSquare (n : ℕ) (cp : Index n → Index n) : Square n :=
  fun (i, j) => shiftIndex i (cp j).val

/-!
### Latin-to-Diagonal Reduction (`isIncremental_iff_diagsOk`)

In any Latin square `L`, every row and column is a bijection `b : Index n → Index n`. Therefore,
for any threshold `k < n`, `bijectiveOk` matches `{i : Index n | (b i).val ≤ k}` bijectively with
`Finset.range (k + 1)` via `Finset.card_bij` and `omega`.
-/

lemma bijectiveOk
    {n k : ℕ} (hk : k < n) (b : Index n → Index n) (hb : Bijective b) :
    #(univ.filter fun i : Index n => (b i).val ≤ k) = k + 1 := by
  have hbij : #(univ.filter fun i : Index n => (b i).val ≤ k) = #(Finset.range (k + 1)) := by
    apply Finset.card_bij (fun i _ => (b i).val)
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ _ x₂ _ heq
      exact hb.injective (Fin.ext heq)
    · intro y hy
      rw [Finset.mem_range] at hy
      obtain ⟨i, hi⟩ := hb.surjective ⟨y, by omega⟩
      refine ⟨i, ?_, congrArg Fin.val hi⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ i, by rw [hi]; dsimp only; omega⟩
  rw [hbij, Finset.card_range]

/-!
Lifting `bijectiveOk` along any coordinate parameterization
`(emb, proj)` of a slice `CP` in `sliceOk_card_of_bijective` immediately yields both
`#(rowOk n i k L) = k + 1` (`isLatin_rowOk`) and `#(colOk n j k L) = k + 1` (`isLatin_colOk`).
-/

lemma sliceOk_card_of_bijective
    {n k : ℕ} (hk : k < n) (S : Square n)
    (CP : CellPred n) [DecidablePred CP]
    (emb : Index n → Cell n) (proj : Square n)
    (hleft : ∀ i, proj (emb i) = i)
    (hiff : ∀ ij, CP ij ↔ emb (proj ij) = ij)
    (hbij : Bijective (fun i => S (emb i))) :
    #(sliceOk n CP k S) = k + 1 := by
  have hcard : #(sliceOk n CP k S) = #(univ.filter fun i : Index n => (S (emb i)).val ≤ k) := by
    apply Finset.card_bij (fun ij _ => proj ij)
    · intro ij hij
      rw [sliceOk, Finset.mem_filter] at hij
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [(hiff ij).mp hij.2.1]
      exact hij.2.2
    · intro ij₁ hij₁ ij₂ hij₂ heq
      rw [sliceOk, Finset.mem_filter] at hij₁ hij₂
      rw [← (hiff ij₁).mp hij₁.2.1, ← (hiff ij₂).mp hij₂.2.1, heq]
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨emb i, ?_, hleft i⟩
      rw [sliceOk, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hiff (emb i)).mpr (congrArg emb (hleft i)), hi.2⟩
  rw [hcard, bijectiveOk hk (fun i => S (emb i)) hbij]

lemma isLatin_rowOk
    {n k : ℕ} (hk : k < n)
    (L : Square n) (hL : IsLatin n L) (i : Index n) :
    #(rowOk n i k L) = k + 1 :=
  sliceOk_card_of_bijective hk L (fun ij => ij.1 = i) (fun j => (i, j)) Prod.snd
    (fun _ => rfl)
    (fun ⟨_, _⟩ => ⟨fun h => Prod.ext h.symm rfl, fun h => (congrArg Prod.fst h).symm⟩)
    (hL.1 i)

lemma isLatin_colOk
    {n k : ℕ} (hk : k < n)
    (L : Square n) (hL : IsLatin n L) (j : Index n) :
    #(colOk n j k L) = k + 1 :=
  sliceOk_card_of_bijective hk L (fun ij => ij.2 = j) (fun i => (i, j)) Prod.fst
    (fun _ => rfl)
    (fun ⟨_, _⟩ => ⟨fun h => Prod.ext rfl h.symm, fun h => (congrArg Prod.snd h).symm⟩)
    (hL.2 j)

/-!
Consequently, `isIncremental_iff_diagsOk` shows that a Latin square is incremental *if and only if*
its sum- and diff-diagonals satisfy the `k + 1` bound:
-/

lemma isIncremental_iff_diagsOk
    (n : ℕ) (L : Square n) (hL : IsLatin n L) :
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

/-!
### Characterizing Cyclic Latin Squares

Lean's `omega` tactic is a complete decision procedure for quantifier-free *Presburger arithmetic*
(linear equations and inequalities over `ℕ` and `ℤ`, truncated `ℕ`-subtraction, and modulo by
*constant* numerals), so, given `f : ℕ → ℕ` it cannot directly reason about `(i + f j) % n` when `n`
is a variable. Because `i < n` and `f j < n` imply `i + f j < 2 * n`, `split_mod` replaces `% n` by
a conditional subtraction, proved equivalent via `split_ifs` and `omega` in `mod_eq_split_mod` and
packaged as a flat two-branch linear disjunction in `split_mod_prop`:
-/

def split_mod (n : ℕ) (f : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i + f j < n then i + f j else i + f j - n

lemma mod_eq_split_mod (n : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i < n) (hf : f j < n) :
    (i + f j) % n = split_mod n f i j := by
  dsimp only [split_mod]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have h1 : n ≤ i + f j := by omega
    have h2 : i + f j - n < n := by omega
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]

lemma split_mod_prop (n : ℕ) (f : ℕ → ℕ) (i j : ℕ) :
    (i + f j < n ∧ split_mod n f i j = i + f j) ∨
    (i + f j ≥ n ∧ split_mod n f i j = i + f j - n) := by
  dsimp only [split_mod]; split_ifs <;> omega

/-!
Using `Nat.mod_add_mod` and `split_mod_prop`, we establish the exact equivalence between cyclic
Latin squares and `colPermSquare n cp`:

`colPermSquare_isCyclic` proves `IsCyclic n (colPermSquare n cp)` by modular associativity and `omega`.
-/

lemma colPermSquare_isCyclic (n : ℕ) (cp : Index n → Index n) :
    IsCyclic n (colPermSquare n cp) := by
  intro i j
  dsimp only [colPermSquare, shiftIndex]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

/-!

`colPermSquare_isLatin` proves `IsLatin n (colPermSquare n cp)` whenever `Bijective cp`, upgrading
   row and column injectivity on `Index n` to bijectivity via `Fintype.bijective_iff_injective_and_card`.
-/

lemma colPermSquare_isLatin (n : ℕ) (cp : Index n → Index n) (hp : Bijective cp) :
    IsLatin n (colPermSquare n cp) := by
  let p : ℕ → ℕ := fun j => if h : j < n then (cp ⟨j, h⟩).val else 0
  have hp_val : ∀ j : Index n, p j.val = (cp j).val := fun j => dif_pos j.isLt
  have hL_val : ∀ i j : Index n, (colPermSquare n cp (i, j)).val = split_mod n p i.val j.val := by
    intro i j
    dsimp only [colPermSquare, shiftIndex]
    rw [← hp_val j]
    exact mod_eq_split_mod n p i.val j.val i.isLt (by rw [hp_val j]; exact (cp j).isLt)
  constructor
  -- Row bijectivity: `j ↦ (i + cp j) % n` is injective because `cp` is injective
  · intro i
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq => ?_, rfl⟩
    have hval : split_mod n p i.val j₁.val = split_mod n p i.val j₂.val := by
      simpa only [hL_val] using congrArg Fin.val heq
    have hp1 : p j₁.val < n := by rw [hp_val j₁]; exact (cp j₁).isLt
    have hp2 : p j₂.val < n := by rw [hp_val j₂]; exact (cp j₂).isLt
    have hv1 := split_mod_prop n p i.val j₁.val
    have hv2 := split_mod_prop n p i.val j₂.val
    have hp_eq : p j₁.val = p j₂.val := by omega
    rw [hp_val j₁, hp_val j₂] at hp_eq
    exact hp.injective (Fin.ext hp_eq)
  -- Column bijectivity: `i ↦ (i + cp j) % n` is a cyclic shift of `Index n`
  · intro j
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ heq => ?_, rfl⟩
    have hval : split_mod n p i₁.val j.val = split_mod n p i₂.val j.val := by
      simpa only [hL_val] using congrArg Fin.val heq
    have hi1 := i₁.isLt
    have hi2 := i₂.isLt
    have hp1 : p j.val < n := by rw [hp_val j]; exact (cp j).isLt
    have hv1 := split_mod_prop n p i₁.val j.val
    have hv2 := split_mod_prop n p i₂.val j.val
    apply Fin.ext
    omega

/-!

Conversely, `exists_perm_of_isCyclic_isLatin` proves by induction on the row index `r < n` that
   *every* cyclic Latin square `L` equals `colPermSquare n cp` for its top-row permutation
   `cp = fun j => L (⟨0, hn⟩, j)`, showing that Definition~\ref{def:pils} parameterizes all cyclic
   Latin squares without loss of generality.
-/

lemma exists_perm_of_isCyclic_isLatin
    (n : ℕ) (hn : n > 0) (L : Square n)
    (hCyc : IsCyclic n L) (hLat : IsLatin n L) :
    ∃ cp : Index n → Index n, Bijective cp ∧ L = colPermSquare n cp := by
  let i0 : Index n := ⟨0, hn⟩
  refine ⟨fun j => L (i0, j), hLat.1 i0, ?_⟩
  funext ⟨i, j⟩
  apply Fin.ext
  dsimp only [colPermSquare, shiftIndex]
  have hrow : ∀ r : ℕ, (hr : r < n) → (L (⟨r, hr⟩, j)).val = (r + (L (i0, j)).val) % n := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hi0 : (⟨0, hr⟩ : Index n) = i0 := rfl
      rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (L (i0, j)).isLt]
    | succ r ih =>
      intro hr
      have hr_lt : r < n := by omega
      have hstep := hCyc ⟨r, hr_lt⟩ j
      have hmod : (r + 1) % n = r + 1 := Nat.mod_eq_of_lt hr
      have hfin : shiftIndex ⟨r, hr_lt⟩ 1 = ⟨r + 1, hr⟩ := by
        ext; dsimp only [shiftIndex]; exact hmod
      rw [hfin, ih hr_lt, Nat.mod_add_mod] at hstep
      rw [hstep]
      congr 1
      omega
  exact hrow i.val i.isLt

/-!
## Incremental Latin Squares and $(n,q)$-Queens Problems {#sec:ils}

For any square `S` and queen count `q` (`0 ≤ q ≤ n`), `queensFromSquare n q S` selects `∅` when
`q = 0` and the sublevel set `{ij | (S ij).val ≤ q - 1}` when `q > 0`. Lemma
`queensFromSquare_eq_filter_lt` confirms via `split_ifs` and `omega` that this coincides uniformly
with the strict sublevel set `{ij | (S ij).val < q}`:
-/

def queensFromSquare (n q : ℕ) (S : Square n) :
    CellSet n :=
  if q = 0 then ∅
  else univ.filter fun ij : Cell n => (S ij).val ≤ q - 1

lemma queensFromSquare_eq_filter_lt
    (n q : ℕ) (S : Square n) :
    queensFromSquare n q S = univ.filter fun ij : Cell n => (S ij).val < q := by
  unfold queensFromSquare
  split_ifs with hq0
  · subst hq0; ext ij; simp
  · ext ij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-!
\begin{theorem}\label{thm:main1}
For every `n ≥ 4`, every incremental Latin square `L : Square n`
represents valid $(n,q)$-queens solutions fol all `0 ≤ q ≤ n`.
\end{theorem}

Separating `IsLatin n L` (Definition~\ref{def:ls}) from `IsIncremental n L` (Definition~\ref{def:is})
cleanly isolates the role of each hypothesis, with `queensFromSquare_filter_eq_sliceOk` providing
the shared bridge:
- *Exact total queen count from `IsLatin n L` alone:* `queensFromSquare_row_card` splits on `q = 0`
  and applies `queensFromSquare_filter_eq_sliceOk` with `isLatin_rowOk` to obtain `q` queens per row;
  `queensFromSquare_card` sums fiberwise over rows (`Finset.card_eq_sum_card_fiberwise`) to obtain
  `#(queensFromSquare n q L) = n * q`.
- *All four line-capacity bounds from `IsIncremental n S` alone:* lemma
  `queensFromSquare_slice_le` proves `#((queensFromSquare n q S).filter CP) ≤ q` whenever
  `#(sliceOk n CP k S) ≤ k + 1` holds for every
  threshold `k < n` (using `omega` to deduce `≤ q` at `k = q - 1 < n`).
-/

lemma queensFromSquare_filter_eq_sliceOk
    (n q : ℕ) (hq0 : q ≠ 0) (S : Square n)
    (CP : CellPred n) [DecidablePred CP] :
    (queensFromSquare n q S).filter CP = sliceOk n CP (q - 1) S := by
  unfold queensFromSquare
  rw [if_neg hq0]
  ext ij
  simp only [Finset.mem_filter, sliceOk, Finset.mem_univ, true_and, and_comm]

lemma queensFromSquare_row_card
    (n q : ℕ) (hq : q ≤ n)
    (L : Square n) (hLatin : IsLatin n L) (i : Index n) :
    #((queensFromSquare n q L).filter fun ij => ij.1 = i) = q := by
  by_cases hq0 : q = 0
  · subst hq0; simp [queensFromSquare]
  · rw [queensFromSquare_filter_eq_sliceOk n q hq0 L,
        show sliceOk n (fun ij => ij.1 = i) (q - 1) L = rowOk n i (q - 1) L from rfl,
        isLatin_rowOk (by omega) L hLatin i]
    omega

lemma queensFromSquare_card
    (n q : ℕ) (hq : q ≤ n)
    (L : Square n) (hLatin : IsLatin n L) :
    #(queensFromSquare n q L) = n * q := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => Finset.mem_univ _)]
  simp [queensFromSquare_row_card n q hq L hLatin]

lemma queensFromSquare_slice_le
    (n q : ℕ) (hq : q ≤ n) (S : Square n)
    (CP : CellPred n) [DecidablePred CP]
    (hP : ∀ k : ℕ, k < n → #(sliceOk n CP k S) ≤ k + 1) :
    #((queensFromSquare n q S).filter CP) ≤ q := by
  by_cases hq0 : q = 0
  · subst hq0; simp [queensFromSquare]
  · rw [queensFromSquare_filter_eq_sliceOk n q hq0 S]
    have hle := hP (q - 1) (by omega)
    omega

/-!

Specializing `CP` yields the one-line corollaries `queensFromSquare_row_le`,
`queensFromSquare_col_le`, `queensFromSquare_sDiag_le`, and `queensFromSquare_dDiag_le`:

-/

lemma queensFromSquare_row_le (n q : ℕ) (hq : q ≤ n)
    (S : Square n) (hInc : IsIncremental n S) (i : Index n) :
    #((queensFromSquare n q S).filter fun ij => ij.1 = i) ≤ q :=
  queensFromSquare_slice_le n q hq S (fun ij => ij.1 = i) (fun k hk => (hInc k hk).1 i)

lemma queensFromSquare_col_le (n q : ℕ) (hq : q ≤ n)
    (S : Square n) (hInc : IsIncremental n S) (j : Index n) :
    #((queensFromSquare n q S).filter fun ij => ij.2 = j) ≤ q :=
  queensFromSquare_slice_le n q hq S (fun ij => ij.2 = j) (fun k hk => (hInc k hk).2.1 j)

lemma queensFromSquare_sDiag_le (n q : ℕ) (hq : q ≤ n)
    (S : Square n) (hInc : IsIncremental n S) (s : ℕ) :
    #((queensFromSquare n q S).filter fun ij => ij.1.val + ij.2.val = s) ≤ q :=
  queensFromSquare_slice_le n q hq S (fun ij => ij.1.val + ij.2.val = s)
    (fun k hk => (hInc k hk).2.2.1 s)

lemma queensFromSquare_dDiag_le (n q : ℕ) (hq : q ≤ n)
    (S : Square n) (hInc : IsIncremental n S) (d : ℤ) :
    #((queensFromSquare n q S).filter fun ij =>
      ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d) ≤ q :=
  queensFromSquare_slice_le n q hq S
    (fun ij => ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d)
    (fun k hk => (hInc k hk).2.2.2 d)

/-!

All together resulting in:

-/

theorem incremental_represents_nq_queens
    (n q : ℕ) (_h : n ≥ 4) (hq : q ≤ n)
    (L : Square n) (hLatin : IsLatin n L) (hInc : IsIncremental n L) :
    IsNQQueensSolution n q (queensFromSquare n q L) :=
  ⟨queensFromSquare_card n q hq L hLatin,
   queensFromSquare_row_le n q hq L hInc,
   queensFromSquare_col_le n q hq L hInc,
   queensFromSquare_sDiag_le n q hq L hInc,
   queensFromSquare_dDiag_le n q hq L hInc⟩

/-!
## Injective Majorization {#sec:im}

To avoid $O(n^3)$ cardinality checks across all `n` thresholds and `4 * n - 2` diagonals, the
*injective-majorization principle* reduces diagonal sublevel bounds for any square `S` to finding
pointwise lower bounds `mf_s, mf_d : ℕ → ℕ → ℕ` that are injective along sum- and diff-diagonals.

\begin{lemma}\label{lem:inj-maj}
For any cell predicate `CP : CellPred n`, if `mf : Cell n → ℕ` satisfies
`mf ij ≤ (S ij).val` everywhere and is injective on `{ij | CP ij}`, then
`#(sliceOk n CP k S) ≤ k + 1` for every threshold `k`. In particular,
pointwise lower bounds `mf_s, mf_d : ℕ → ℕ → ℕ` injective along sum- and diff-diagonals yield
`#(sDiagOk n s k S) ≤ k + 1` and `#(dDiagOk n d k S) ≤ k + 1` for all `k < n`.
\end{lemma}

`sliceOk_le_of_inj_le` proves the Pigeonhole bound for an arbitrary property `CP` by mapping
`sliceOk n CP k S` injectively into `Finset.range (k + 1)` via `Finset.card_le_card_of_injOn`.
-/

lemma sliceOk_le_of_inj_le
    (n k : ℕ) (S : Square n) (CP : CellPred n) [DecidablePred CP]
    (mf : Cell n → ℕ)
    (h_le : ∀ ij : Cell n, mf ij ≤ (S ij).val)
    (h_inj : ∀ ij₁ ij₂ : Cell n, CP ij₁ → CP ij₂ → mf ij₁ = mf ij₂ → ij₁ = ij₂) :
    #(sliceOk n CP k S) ≤ k + 1 := by
  calc #(sliceOk n CP k S)
    _ ≤ #(Finset.range (k + 1)) := by
      apply Finset.card_le_card_of_injOn mf
      · intro ij hij
        rw [Finset.mem_coe, sliceOk, Finset.mem_filter] at hij
        rw [Finset.mem_coe, Finset.mem_range]
        have := h_le ij
        omega
      · intro ij₁ hij₁ ij₂ hij₂ hfeq
        rw [Finset.mem_coe, sliceOk, Finset.mem_filter] at hij₁ hij₂
        exact h_inj ij₁ ij₂ hij₁.2.1 hij₂.2.1 hfeq
    _ = k + 1 := Finset.card_range (k + 1)

/-!
`diag_le_of_inj_le` instantiates
`sliceOk_le_of_inj_le` on `sDiagOk` and `dDiagOk` (using `omega` to recover `i₁ = i₂` from
`j₁ = j₂` along each diagonal).
-/

lemma diag_le_of_inj_le
    (n : ℕ)
    (S : Square n)
    (mf_s mf_d : ℕ → ℕ → ℕ)
    (h_s_le : ∀ ij : Cell n, mf_s ij.1.val ij.2.val ≤ (S ij).val)
    (h_d_le : ∀ ij : Cell n, mf_d ij.1.val ij.2.val ≤ (S ij).val)
    (h_s_inj : ∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
      i₁ + j₁ = i₂ + j₂ → mf_s i₁ j₁ = mf_s i₂ j₂ → j₁ = j₂)
    (h_d_inj : ∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
      (i₁ : ℤ) - j₁ = (i₂ : ℤ) - j₂ → mf_d i₁ j₁ = mf_d i₂ j₂ → j₁ = j₂) :
    ∀ k : ℕ, k < n →
        (∀ s : ℕ, #(sDiagOk n s k S) ≤ k + 1)
      ∧ (∀ d : ℤ, #(dDiagOk n d k S) ≤ k + 1) := by
  intro k _hk
  refine ⟨fun s => ?_, fun d => ?_⟩
  · apply sliceOk_le_of_inj_le n k S (fun ij => ij.1.val + ij.2.val = s)
      (fun ij => mf_s ij.1.val ij.2.val) h_s_le
    intro ij₁ ij₂ hs₁ hs₂ hfeq
    have hj := h_s_inj ij₁.1.val ij₁.1.isLt ij₁.2.val ij₁.2.isLt
      ij₂.1.val ij₂.1.isLt ij₂.2.val ij₂.2.isLt (by omega) hfeq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext hj)
  · apply sliceOk_le_of_inj_le n k S
      (fun ij => ((ij.1.val : ℤ) - (ij.2.val : ℤ)) = d)
      (fun ij => mf_d ij.1.val ij.2.val) h_d_le
    intro ij₁ ij₂ hd₁ hd₂ hfeq
    have hj := h_d_inj ij₁.1.val ij₁.1.isLt ij₁.2.val ij₁.2.isLt
      ij₂.1.val ij₂.1.isLt ij₂.2.val ij₂.2.isLt (by omega) hfeq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext hj)

/-!
`exists_incremental` combines it with
`colPermSquare_isCyclic`, `colPermSquare_isLatin`, and `isIncremental_iff_diagsOk` into *six pure
`ℕ`-obligations* (`hp_lt`, `hp_inj`, `h_s_le`, `h_d_le`, `h_s_inj`, `h_d_inj`):
-/

lemma exists_incremental
    (n : ℕ)
    (p : ℕ → ℕ)
    (mf_s mf_d : ℕ → ℕ → ℕ)
    (hp_lt : ∀ j < n, p j < n)
    (hp_inj : ∀ j₁ < n, ∀ j₂ < n, p j₁ = p j₂ → j₁ = j₂)
    (h_s_le : ∀ i < n, ∀ j < n, mf_s i j ≤ split_mod n p i j)
    (h_d_le : ∀ i < n, ∀ j < n, mf_d i j ≤ split_mod n p i j)
    (h_s_inj : ∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
      i₁ + j₁ = i₂ + j₂ → mf_s i₁ j₁ = mf_s i₂ j₂ → j₁ = j₂)
    (h_d_inj : ∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
      (i₁ : ℤ) - j₁ = (i₂ : ℤ) - j₂ → mf_d i₁ j₁ = mf_d i₂ j₂ → j₁ = j₂) :
    ∃ cp : Index n → Index n,
      Bijective cp ∧
      IsCyclic n (colPermSquare n cp) ∧
      IsLatin n (colPermSquare n cp) ∧
      IsIncremental n (colPermSquare n cp) := by
  let cp : Index n → Index n := fun j => ⟨p j.val, hp_lt j.val j.isLt⟩
  have hp_bij : Bijective cp := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq => ?_, rfl⟩
    apply Fin.ext
    exact hp_inj j₁.val j₁.isLt j₂.val j₂.isLt (congrArg Fin.val heq)
  have hL_val : ∀ ij : Cell n,
      (colPermSquare n cp ij).val = split_mod n p ij.1.val ij.2.val := by
    intro ⟨i, j⟩
    exact mod_eq_split_mod n p i.val j.val i.isLt (hp_lt j.val j.isLt)
  have hLat : IsLatin n (colPermSquare n cp) := colPermSquare_isLatin n cp hp_bij
  have hInc : IsIncremental n (colPermSquare n cp) := by
    rw [isIncremental_iff_diagsOk n (colPermSquare n cp) hLat]
    exact diag_le_of_inj_le n (colPermSquare n cp) mf_s mf_d
      (fun ij => by rw [hL_val ij]; exact h_s_le ij.1.val ij.1.isLt ij.2.val ij.2.isLt)
      (fun ij => by rw [hL_val ij]; exact h_d_le ij.1.val ij.1.isLt ij.2.val ij.2.isLt)
      h_s_inj h_d_inj
  exact ⟨cp, hp_bij, colPermSquare_isCyclic n cp, hLat, hInc⟩

/-!
## Incremental Cyclic Latin Squares {#sec:icls}

We construct an incremental cyclic Latin square `colPermSquare n cp` for every `n ≥ 4` with
`n ≠ 4 ∧ n ≠ 6` via four infinite families ($F_1$--$F_4$) and four small cases
`n ∈ {8, 9, 15, 21}` (Appendix~\ref{app:small}). Throughout this section we write
`m := n / 2` when `n % 2 = 0`, `k := n / 3` when `n % 3 = 0`, and
`l := split_mod n p i j` for the unshifted square entry `(i + p j) % n`.

Along a sum-diagonal `i + j = s` (`i = s - j`) and a diff-diagonal `i - j = d` (`i = d + j`),
substituting for `i` in `(i + p j) % n` gives
\[
  \text{`l`} \equiv \text{`s + p j - j`} \pmod{\text{`n`}} \; (\text{on `i + j = s`})
  \quad\text{and}\quad
  \text{`l`} \equiv \text{`d + p j + j`} \pmod{\text{`n`}} \; (\text{on `i - j = d`}).
\]
Thus two cells `(i₁, j₁)` and `(i₂, j₂)` collide along a sum-diagonal iff
`(p j₂ - p j₁) - (j₂ - j₁) ≡ 0 (mod n)`, and along a diff-diagonal iff
`(p j₂ - p j₁) + (j₂ - j₁) ≡ 0 (mod n)`. When $\gcd(n, 6) > 1$, such collisions are
unavoidable; in Families $F_2$--$F_4$, our majorants lower one colliding region into values omitted
along that diagonal so Lemma~\ref{lem:inj-maj} (`exists_incremental`) applies.

*Two-tier case-splitting and `omega` architecture (Appendix~\ref{app:families}).* \\ Unfolding
nested `if ... then ... else ...` definitions directly inside $4$-variable pairwise injectivity
goals would cause an exponential blowup. Instead, each family proof in Appendix~\ref{app:families}
uses:
1. *Block-level flat linear lemmas:* On each column block, helper lemmas
   resolve wrap-around conditions and truncated `ℕ`-subtractions once into flat disjuncts
   `mf + b * n = linear(i, j, n / 2, n / 3)` for `b ∈ {0, 1, 2, 3, 4}`.
2. *Pairwise block splitting and Presburger coprimality:* `solve_family1`--`solve_family4` split
   pairwise goals over column-block pairs of `(j₁, j₂)` and invoke `omega`. Because each family
   fixes `n % 6`, `omega` represents `n = 6 * t + r` and decides coprimality
   conditions ($\gcd(2, n) = 1$, $\gcd(3, n) = 1$, $\gcd(4, n) = 1$) automatically.

### Family $F_1$: `n % 6 = 1 ∨ n % 6 = 5`, `n ≥ 5` {#sec:fam1}

Define `p1 n j` piecewise as `(-2 * j) % n`. Along `i + j = s`, `l ≡ s - 3 * j (mod n)`,
and along `i - j = d`, `l ≡ d - j (mod n)`. Since $\gcd(2, n) = \gcd(3, n) = 1$,
`p1 n` is bijective on `Index n` and `split_mod n (p1 n)` is already injective along every
sum- and diff-diagonal without any downward shifts:
-/

def p1 (n j : ℕ) : ℕ :=
  if j = 0 then 0
  else if 2 * j < n then n - 2 * j
  else 2 * n - 2 * j

/-!
\begin{lemma}\label{lem:fam1}
For every `n ≥ 4` with `n % 6 = 1 ∨ n % 6 = 5`, `p1 n` defines an incremental cyclic Latin
square (`solve_family1`, proved in Appendix~\ref{app:families}).
\end{lemma}

@divert: app_families
### Family $F_1$ Proofs (`p1_prop`, `solve_family1`)

`p1_prop` flattens `p1` into $3$ linear column branches via `split_ifs <;> omega`. Together
with the $2$ branches of `split_mod_prop`, each cell has $3 \times 2 = 6$ linear cases, small enough
that `solve_family1` needs no manual `by_cases`: under `hmod : n % 6 = 1 ∨ n % 6 = 5`, `omega`
uses `2 ∤ n` for `p1` injectivity (`2 * (j₂ - j₁) = b * n` forces `b = 0`) and `3 ∤ n`
for sum-diagonal injectivity (`3 * (j₂ - j₁) = b * n` forces `b = 0`):
-/

lemma p1_prop (n j : ℕ) :
    (j = 0 ∧ p1 n j = 0) ∨
    (j > 0 ∧ 2 * j < n ∧ p1 n j = n - 2 * j) ∨
    (j > 0 ∧ 2 * j ≥ n ∧ p1 n j = 2 * n - 2 * j) := by
  dsimp only [p1]; split_ifs <;> omega

lemma solve_family1 (n : ℕ) (_h : n ≥ 4)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    ∃ cp : Index n → Index n,
      Bijective cp ∧
      IsCyclic n (colPermSquare n cp) ∧
      IsLatin n (colPermSquare n cp) ∧
      IsIncremental n (colPermSquare n cp) := by
  apply exists_incremental n
    (p1 n) (split_mod n (p1 n)) (split_mod n (p1 n))
  -- 1. `p1 n j < n` across all three branches
  · intro j hj; have := p1_prop n j; omega
  -- 2. `p1` injectivity (`2 ∤ n` forces `2(j₂ - j₁) = b * n` to `b = 0`)
  · intro j₁ hj₁ j₂ hj₂ heq
    have := p1_prop n j₁; have := p1_prop n j₂; omega
  -- 3 & 4. Unshifted majorants (`mf_s = mf_d = split_mod`)
  · intro i _ j _; exact le_rfl
  · intro i _ j _; exact le_rfl
  -- 5. Sum-diagonal injectivity (`3 ∤ n` forces `3(j₂ - j₁) = b * n` to `b = 0`)
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    have := p1_prop n j₁; have := p1_prop n j₂
    have := split_mod_prop n (p1 n) i₁ j₁; have := split_mod_prop n (p1 n) i₂ j₂
    omega
  -- 6. Diff-diagonal injectivity (`|j₂ - j₁| < n` forces `j₂ - j₁ = b * n` to `b = 0`)
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    have := p1_prop n j₁; have := p1_prop n j₂
    have := split_mod_prop n (p1 n) i₁ j₁; have := split_mod_prop n (p1 n) i₂ j₂
    omega

/-!
@divert: main
### Family $F_2$: `n % 6 = 2 ∨ n % 6 = 4`, `n ≥ 10` {#sec:fam2}

Here `n = 2 * m` (`m ≥ 5`, $\gcd(3, n) = 1$). On `j < m`, `p2 n j` computes `(2 * j + m + 1) % n`,
and on `j ≥ m` it computes `(2 * (j - m) + m + 4) % n`. Because `2 * m = n`, the two halves step by
`+2` through opposite parities `(m + 1) % 2` and `(m + 4) % 2`, covering `Index n`. Within
each half, `l` has sum-diagonal step `+1` and diff-diagonal step `+3` (injective since
$\gcd(3, n) = 1$). Cross-half collisions (`j₁ < m ≤ j₂`) occur only in two small corner regions
(Table~\ref{tab:fam2}), resolved by `mf2_s` and `mf2_d`:
- *Sum (`i₁ + j₁ = i₂ + j₂`):* `(j₂ - j₁ + 3) % n = 0` iff `j₂ - j₁ = n - 3` (`n ≥ 10`),
  forcing `i < 3 ∧ j ≥ n - 3` (the top-right $3 \times 3$ corner), which `mf2_s` shifts to
  ` - (n - 3) ∈ {0, 1, 2}`.
- *Diff (`i₁ - j₁ = i₂ - j₂`):* `3 * (j₂ - j₁ + 1) % n = 0` iff `j₂ - j₁ = n - 1`, forcing
  `(0, 0)` vs.\ `(n - 1, n - 1)` on `d = 0`; `mf2_d` shifts `(n - 1, n - 1)` from `m + 1 ≥ 6` to `1`.

\begin{table}[htbp]
\centering
\footnotesize
\setlength{\tabcolsep}{4.5pt}
\begin{tabular}{@{}lllll@{}}
\toprule
Dir. & Shifted region & Unshifted `l` & Majorant `mf2_s` / `mf2_d` & Disjointness along diagonal \\
\midrule
Sum & `i < 3, j = n - 3 + r` (`r ∈ {0,1,2}`) & `i + m - 2 + 2 * r ≥ 3` & `r ∈ {0, 1, 2}` & `r` omitted outside corner \\
Diff & `(i, j) = (n - 1, n - 1)` (`d = 0`) & `m + 1 ≥ 6` & `1` & `1` omitted for `j < n - 1` \\
\bottomrule
\end{tabular}
\caption{Collision regions and majorant shifts for Family~$F_2$ (`n = 2 * m ≥ 10`).}
\label{tab:fam2}
\end{table}
-/

def p2 (n j : ℕ) : ℕ :=
  let m := n / 2
  if j < m then
    if 2 * j + m + 1 < n then 2 * j + m + 1 else 2 * j + m + 1 - n
  else
    if 2 * (j - m) + m + 4 < n then 2 * (j - m) + m + 4 else 2 * (j - m) + m + 4 - n

def mf2_s (n i j : ℕ) : ℕ :=
  if i < 3 ∧ j ≥ n - 3 then j - (n - 3) else split_mod n (p2 n) i j

def mf2_d (n i j : ℕ) : ℕ :=
  if i = n - 1 ∧ j = n - 1 then 1 else split_mod n (p2 n) i j

/-!
\begin{lemma}\label{lem:fam2}
For every `n ≥ 10` with `n % 6 = 2 ∨ n % 6 = 4`, `p2 n` defines an incremental cyclic Latin
square (`solve_family2`, proved in Appendix~\ref{app:families}).
\end{lemma}
\FloatBarrier

@divert: app_families
### Family $F_2$ Proofs (`p2_*`, `mf2_*_prop`, `solve_family2`)

Columns split at `n / 2` into `p2_lt` and `p2_ge`. On the unshifted left half `j < n / 2`,
a single shared lemma `mf2_lt_prop` uses `n ≥ 10` to confirm `mf2_s = mf2_d = split_mod` and
flatten the wrap-around cases; on `j ≥ n / 2`, `mf2_s_ge_prop` and `mf2_d_ge_prop` isolate the
shifted corner cells and verify `mf ≤ l`. `solve_family2` derives `heven : n % 2 = 0` and
splits pairwise injectivity goals into $2 \times 2 = 4$ half-board cases discharged by `omega`:
-/

lemma p2_lt (n j : ℕ) (hj : j < n / 2) :
    (2 * j + n / 2 + 1 < n ∧ p2 n j = 2 * j + n / 2 + 1) ∨
    (2 * j + n / 2 + 1 ≥ n ∧ p2 n j = 2 * j + n / 2 + 1 - n) := by
  dsimp only [p2]; split_ifs <;> omega

lemma p2_ge (n j : ℕ) (hj : ¬ j < n / 2) :
    (2 * (j - n / 2) + n / 2 + 4 < n ∧ p2 n j = 2 * (j - n / 2) + n / 2 + 4) ∨
    (2 * (j - n / 2) + n / 2 + 4 ≥ n ∧ p2 n j = 2 * (j - n / 2) + n / 2 + 4 - n) := by
  dsimp only [p2]; split_ifs <;> omega

lemma mf2_lt_prop (n i j : ℕ) (hge : n ≥ 10) (heven : n % 2 = 0) (hi : i < n) (hj : j < n / 2) :
    mf2_s n i j = split_mod n (p2 n) i j ∧
    mf2_d n i j = split_mod n (p2 n) i j ∧
    split_mod n (p2 n) i j < n ∧
    (split_mod n (p2 n) i j = i + 2 * j + n / 2 + 1 ∨
     split_mod n (p2 n) i j + n = i + 2 * j + n / 2 + 1 ∨
     split_mod n (p2 n) i j + 2 * n = i + 2 * j + n / 2 + 1) := by
  have hp := p2_lt n j hj
  have hv := split_mod_prop n (p2 n) i j
  have hfs : mf2_s n i j = split_mod n (p2 n) i j := by
    dsimp only [mf2_s]; split_ifs <;> omega
  have hfd : mf2_d n i j = split_mod n (p2 n) i j := by
    dsimp only [mf2_d]; split_ifs <;> omega
  omega

lemma mf2_s_ge_prop (n i j : ℕ) (hge : n ≥ 10) (heven : n % 2 = 0) (hi : i < n) (hj : j < n) (hjge : ¬ j < n / 2) :
    mf2_s n i j ≤ split_mod n (p2 n) i j ∧ mf2_s n i j < n ∧
    ((i < 3 ∧ j ≥ n - 3 ∧ mf2_s n i j = j - (n - 3)) ∨
     ((i ≥ 3 ∨ j < n - 3) ∧
      (mf2_s n i j + n = i + 2 * j + n / 2 + 4 ∨
       mf2_s n i j + 2 * n = i + 2 * j + n / 2 + 4 ∨
       mf2_s n i j + 3 * n = i + 2 * j + n / 2 + 4))) := by
  have hp := p2_ge n j hjge
  have hv := split_mod_prop n (p2 n) i j
  dsimp only [mf2_s]; split_ifs <;> omega

lemma mf2_d_ge_prop (n i j : ℕ) (hge : n ≥ 10) (heven : n % 2 = 0) (hi : i < n) (hj : j < n) (hjge : ¬ j < n / 2) :
    mf2_d n i j ≤ split_mod n (p2 n) i j ∧ mf2_d n i j < n ∧
    ((i = n - 1 ∧ j = n - 1 ∧ mf2_d n i j = 1) ∨
     (i + j < 2 * n - 2 ∧
      (mf2_d n i j + n = i + 2 * j + n / 2 + 4 ∨
       mf2_d n i j + 2 * n = i + 2 * j + n / 2 + 4 ∨
       mf2_d n i j + 3 * n = i + 2 * j + n / 2 + 4))) := by
  have hp := p2_ge n j hjge
  have hv := split_mod_prop n (p2 n) i j
  dsimp only [mf2_d]; split_ifs <;> omega

lemma solve_family2 (n : ℕ)
    (hmod : n % 6 = 2 ∨ n % 6 = 4) (hge : n ≥ 10) :
    ∃ cp : Index n → Index n,
      Bijective cp ∧
      IsCyclic n (colPermSquare n cp) ∧
      IsLatin n (colPermSquare n cp) ∧
      IsIncremental n (colPermSquare n cp) := by
  have heven : n % 2 = 0 := by omega
  apply exists_incremental n (p2 n) (mf2_s n) (mf2_d n)
  · intro j hj
    by_cases h1 : j < n / 2
    · have := p2_lt n j h1; omega
    · have := p2_ge n j h1; omega
  · intro j₁ hj₁ j₂ hj₂ heq
    by_cases h1 : j₁ < n / 2 <;> by_cases h2 : j₂ < n / 2
    · have := p2_lt n j₁ h1; have := p2_lt n j₂ h2; omega
    · have := p2_lt n j₁ h1; have := p2_ge n j₂ h2; omega
    · have := p2_ge n j₁ h1; have := p2_lt n j₂ h2; omega
    · have := p2_ge n j₁ h1; have := p2_ge n j₂ h2; omega
  · intro i hi j hj
    by_cases h1 : j < n / 2
    · exact (mf2_lt_prop n i j hge heven hi h1).1.le
    · exact (mf2_s_ge_prop n i j hge heven hi hj h1).1
  · intro i hi j hj
    by_cases h1 : j < n / 2
    · exact (mf2_lt_prop n i j hge heven hi h1).2.1.le
    · exact (mf2_d_ge_prop n i j hge heven hi hj h1).1
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    by_cases h1 : j₁ < n / 2 <;> by_cases h2 : j₂ < n / 2
    · have := mf2_lt_prop n i₁ j₁ hge heven hi₁ h1
      have := mf2_lt_prop n i₂ j₂ hge heven hi₂ h2; omega
    · have := mf2_lt_prop n i₁ j₁ hge heven hi₁ h1
      have := mf2_s_ge_prop n i₂ j₂ hge heven hi₂ hj₂ h2; omega
    · have := mf2_s_ge_prop n i₁ j₁ hge heven hi₁ hj₁ h1
      have := mf2_lt_prop n i₂ j₂ hge heven hi₂ h2; omega
    · have := mf2_s_ge_prop n i₁ j₁ hge heven hi₁ hj₁ h1
      have := mf2_s_ge_prop n i₂ j₂ hge heven hi₂ hj₂ h2; omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    by_cases h1 : j₁ < n / 2 <;> by_cases h2 : j₂ < n / 2
    · have := mf2_lt_prop n i₁ j₁ hge heven hi₁ h1
      have := mf2_lt_prop n i₂ j₂ hge heven hi₂ h2; omega
    · have := mf2_lt_prop n i₁ j₁ hge heven hi₁ h1
      have := mf2_d_ge_prop n i₂ j₂ hge heven hi₂ hj₂ h2; omega
    · have := mf2_d_ge_prop n i₁ j₁ hge heven hi₁ hj₁ h1
      have := mf2_lt_prop n i₂ j₂ hge heven hi₂ h2; omega
    · have := mf2_d_ge_prop n i₁ j₁ hge heven hi₁ hj₁ h1
      have := mf2_d_ge_prop n i₂ j₂ hge heven hi₂ hj₂ h2; omega

/-!
@divert: main
### Family $F_3$: `n % 6 = 3`, `n ≥ 27` {#sec:fam3}

Here `n = 3 * k` (`k ≥ 9`, $\gcd(2, n) = \gcd(4, n) = 1$). Partitioning columns into three blocks
`u * k ≤ j < (u + 1) * k` (`u ∈ {0, 1, 2}`), `p3 n j` computes `(3 * j + 2 * k + 4 * u) % n`,
covering all three residue classes `(2 * k + 4 * u) % 3`. Within each block, `l` has
sum-diagonal step `+2` and diff-diagonal step `+4` (both coprime to `n`). Cross-block collisions
occur only between `u₁ = 0` and `u₂ = 2` at the corners summarized in Table~\ref{tab:fam3}
(where `n ≥ 27`, i.e.\ `k ≥ 9`, ensures `3 + p3 n (n - 1) = 2 * k + 8 < n` does not wrap before
subtracting `2 * k`):
- *Sum (`i < 4 ∧ j ≥ n - 4`):* `mf3_s` subtracts `k` on `j ∈ {n - 4, n - 3}` and `2 * k` on
  `j ∈ {n - 2, n - 1}`.
- *Diff (`i ≥ n - 2 ∧ j ≥ n - 2`):* `mf3_d` subtracts `2 * k` at `j = n - 2` and `k` at
  `j = n - 1`.

\begin{table}[htbp]
\centering
\footnotesize
\setlength{\tabcolsep}{4pt}
\begin{tabular}{@{}lllll@{}}
\toprule
Dir. & Shifted corner column & Unshifted `l` & Majorant `mf3_s` / `mf3_d` & Value on diagonal \\
\midrule
Sum & `i < 4, j = n - 4 + r, r ∈ {0, 1}` & `i + 2*k - 4 + 3*r ≥ 2*k - 4` & `l - k` & `(s + k + 2*r) % n` \\
Sum & `i < 4, j = n - 4 + r, r ∈ {2, 3}` & `i + 2*k - 4 + 3*r ≥ 2*k + 2` & `l - 2 * k` & `(s + 2*r) % n` \\
Diff & `i ≥ n - 2, j = n - 2` (`r = i - n + 2`) & `r + 2*k ≥ 2*k` & `l - 2 * k = r` & `d % n` \\
Diff & `i ≥ n - 2, j = n - 1` (`r = i - n + 2`) & `r + 2*k + 3 > k` & `l - k = r + k + 3` & `(d + k + 4) % n` \\
\bottomrule
\end{tabular}
\caption{Corner collision regions and majorant shifts for Family~$F_3$ (`n = 3 * k ≥ 27`).}
\label{tab:fam3}
\end{table}
-/

def p3 (n j : ℕ) : ℕ :=
  let k := n / 3
  if j < k then
    if 3 * j + 2 * k < n then 3 * j + 2 * k else 3 * j + 2 * k - n
  else if j < 2 * k then
    if 3 * (j - k) + 2 * k + 4 < n then 3 * (j - k) + 2 * k + 4 else 3 * (j - k) + 2 * k + 4 - n
  else
    if 3 * (j - 2 * k) + 2 * k + 8 < n then 3 * (j - 2 * k) + 2 * k + 8
    else 3 * (j - 2 * k) + 2 * k + 8 - n

def mf3_s (n i j : ℕ) : ℕ :=
  let l := split_mod n (p3 n) i j
  let k := n / 3
  if i < 4 ∧ (j = n - 4 ∨ j = n - 3) then l - k
  else if i < 4 ∧ (j = n - 2 ∨ j = n - 1) then l - 2 * k
  else l

def mf3_d (n i j : ℕ) : ℕ :=
  let l := split_mod n (p3 n) i j
  let k := n / 3
  if i ≥ n - 2 ∧ j = n - 2 then l - 2 * k
  else if i ≥ n - 2 ∧ j = n - 1 then l - k
  else l

/-!
\begin{lemma}\label{lem:fam3}
For every `n ≥ 27` with `n % 6 = 3`, `p3 n` defines an incremental cyclic Latin square
(`solve_family3`, proved in Appendix~\ref{app:families}).
\end{lemma}
\FloatBarrier

@divert: app_families
### Family $F_3$ Proofs (`p3_*`, `mf3_*_prop`, `solve_family3`)

Columns partition at `n / 3` and `2 * (n / 3)` into three blocks (`p3_0`--`p3_2`). Since
neither corner shift meets the first two blocks (`n ≥ 27`), shared lemmas `mf3_0_prop` and
`mf3_1_prop` cover both `mf3_s` and `mf3_d` on `j < 2 * (n / 3)`, while `mf3_s_2_prop` and
`mf3_d_2_prop` split `j ≥ 2 * (n / 3)`. `solve_family3` splits pairwise goals into all $3 \times 3 = 9$
block-pair cases, where `omega` uses `n % 6 = 3` (`3 ∣ n`, `2 ∤ n`) to invert `+2` and `+4`
modulo `n`:
-/

lemma p3_0 (n j : ℕ) (hj : j < n / 3) :
    (3 * j + 2 * (n / 3) < n ∧ p3 n j = 3 * j + 2 * (n / 3)) ∨
    (3 * j + 2 * (n / 3) ≥ n ∧ p3 n j = 3 * j + 2 * (n / 3) - n) := by
  dsimp only [p3]; split_ifs <;> omega

lemma p3_1 (n j : ℕ) (hj1 : ¬ j < n / 3) (hj2 : j < 2 * (n / 3)) :
    (3 * (j - n / 3) + 2 * (n / 3) + 4 < n ∧ p3 n j = 3 * (j - n / 3) + 2 * (n / 3) + 4) ∨
    (3 * (j - n / 3) + 2 * (n / 3) + 4 ≥ n ∧ p3 n j = 3 * (j - n / 3) + 2 * (n / 3) + 4 - n) := by
  dsimp only [p3]; split_ifs <;> omega

lemma p3_2 (n j : ℕ) (hj1 : ¬ j < n / 3) (hj2 : ¬ j < 2 * (n / 3)) :
    (3 * (j - 2 * (n / 3)) + 2 * (n / 3) + 8 < n ∧ p3 n j = 3 * (j - 2 * (n / 3)) + 2 * (n / 3) + 8) ∨
    (3 * (j - 2 * (n / 3)) + 2 * (n / 3) + 8 ≥ n ∧ p3 n j = 3 * (j - 2 * (n / 3)) + 2 * (n / 3) + 8 - n) := by
  dsimp only [p3]; split_ifs <;> omega

lemma mf3_0_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n) (hj : j < n / 3) :
    mf3_s n i j = split_mod n (p3 n) i j ∧
    mf3_d n i j = split_mod n (p3 n) i j ∧
    split_mod n (p3 n) i j < n ∧
    (split_mod n (p3 n) i j = i + 3 * j + 2 * (n / 3) ∨
     split_mod n (p3 n) i j + n = i + 3 * j + 2 * (n / 3) ∨
     split_mod n (p3 n) i j + 2 * n = i + 3 * j + 2 * (n / 3)) := by
  have hp := p3_0 n j hj
  have hv := split_mod_prop n (p3 n) i j
  have hfs : mf3_s n i j = split_mod n (p3 n) i j := by
    dsimp only [mf3_s]; split_ifs <;> omega
  have hfd : mf3_d n i j = split_mod n (p3 n) i j := by
    dsimp only [mf3_d]; split_ifs <;> omega
  omega

lemma mf3_1_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n)
    (hj1 : ¬ j < n / 3) (hj2 : j < 2 * (n / 3)) :
    mf3_s n i j = split_mod n (p3 n) i j ∧
    mf3_d n i j = split_mod n (p3 n) i j ∧
    split_mod n (p3 n) i j < n ∧
    (split_mod n (p3 n) i j + n = i + 3 * j + 2 * (n / 3) + 4 ∨
     split_mod n (p3 n) i j + 2 * n = i + 3 * j + 2 * (n / 3) + 4 ∨
     split_mod n (p3 n) i j + 3 * n = i + 3 * j + 2 * (n / 3) + 4) := by
  have hp := p3_1 n j hj1 hj2
  have hv := split_mod_prop n (p3 n) i j
  have hfs : mf3_s n i j = split_mod n (p3 n) i j := by
    dsimp only [mf3_s]; split_ifs <;> omega
  have hfd : mf3_d n i j = split_mod n (p3 n) i j := by
    dsimp only [mf3_d]; split_ifs <;> omega
  omega

lemma mf3_s_2_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n) (hj : j < n)
    (hj1 : ¬ j < n / 3) (hj2 : ¬ j < 2 * (n / 3)) :
    mf3_s n i j < n ∧
    ((i < 4 ∧ (j = n - 4 ∨ j = n - 3) ∧ mf3_s n i j + 3 * n = i + 3 * j + n / 3 + 8) ∨
     (i < 4 ∧ (j = n - 2 ∨ j = n - 1) ∧ mf3_s n i j + 3 * n = i + 3 * j + 8) ∨
     ((i ≥ 4 ∨ j < n - 4) ∧
      (mf3_s n i j + 2 * n = i + 3 * j + 2 * (n / 3) + 8 ∨
       mf3_s n i j + 3 * n = i + 3 * j + 2 * (n / 3) + 8 ∨
       mf3_s n i j + 4 * n = i + 3 * j + 2 * (n / 3) + 8))) := by
  have hp := p3_2 n j hj1 hj2
  have hv := split_mod_prop n (p3 n) i j
  dsimp only [mf3_s]
  split_ifs with h1 h2
  · refine ⟨by omega, Or.inl ⟨h1.1, h1.2, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h2.1, h2.2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

lemma mf3_d_2_prop (n i j : ℕ) (hmod : n % 6 = 3) (hge : n ≥ 27) (hi : i < n) (hj : j < n)
    (hj1 : ¬ j < n / 3) (hj2 : ¬ j < 2 * (n / 3)) :
    mf3_d n i j < n ∧
    ((i ≥ n - 2 ∧ j = n - 2 ∧ mf3_d n i j + n = i + 2) ∨
     (i ≥ n - 2 ∧ j = n - 1 ∧ mf3_d n i j + 2 * (n / 3) = i + 5) ∨
     ((i < n - 2 ∨ j < n - 2) ∧
      (mf3_d n i j + 2 * n = i + 3 * j + 2 * (n / 3) + 8 ∨
       mf3_d n i j + 3 * n = i + 3 * j + 2 * (n / 3) + 8 ∨
       mf3_d n i j + 4 * n = i + 3 * j + 2 * (n / 3) + 8))) := by
  have hp := p3_2 n j hj1 hj2
  have hv := split_mod_prop n (p3 n) i j
  dsimp only [mf3_d]
  split_ifs with h1 h2
  · refine ⟨by omega, Or.inl ⟨h1.1, h1.2, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h2.1, h2.2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

lemma solve_family3 (n : ℕ)
    (hmod : n % 6 = 3) (hge : n ≥ 27) :
    ∃ cp : Index n → Index n,
      Bijective cp ∧
      IsCyclic n (colPermSquare n cp) ∧
      IsLatin n (colPermSquare n cp) ∧
      IsIncremental n (colPermSquare n cp) := by
  apply exists_incremental n (p3 n) (mf3_s n) (mf3_d n)
  · intro j hj
    by_cases h1 : j < n / 3
    · have := p3_0 n j h1; omega
    · by_cases h2 : j < 2 * (n / 3)
      · have := p3_1 n j h1 h2; omega
      · have := p3_2 n j h1 h2; omega
  · intro j₁ hj₁ j₂ hj₂ heq
    by_cases h1a : j₁ < n / 3 <;> by_cases h2a : j₂ < n / 3
    · have := p3_0 n j₁ h1a; have := p3_0 n j₂ h2a; omega
    · by_cases h2b : j₂ < 2 * (n / 3)
      · have := p3_0 n j₁ h1a; have := p3_1 n j₂ h2a h2b; omega
      · have := p3_0 n j₁ h1a; have := p3_2 n j₂ h2a h2b; omega
    · by_cases h1b : j₁ < 2 * (n / 3)
      · have := p3_1 n j₁ h1a h1b; have := p3_0 n j₂ h2a; omega
      · have := p3_2 n j₁ h1a h1b; have := p3_0 n j₂ h2a; omega
    · by_cases h1b : j₁ < 2 * (n / 3) <;> by_cases h2b : j₂ < 2 * (n / 3)
      · have := p3_1 n j₁ h1a h1b; have := p3_1 n j₂ h2a h2b; omega
      · have := p3_1 n j₁ h1a h1b; have := p3_2 n j₂ h2a h2b; omega
      · have := p3_2 n j₁ h1a h1b; have := p3_1 n j₂ h2a h2b; omega
      · have := p3_2 n j₁ h1a h1b; have := p3_2 n j₂ h2a h2b; omega
  · intro i _ j _; dsimp only [mf3_s]; split_ifs <;> omega
  · intro i _ j _; dsimp only [mf3_d]; split_ifs <;> omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    by_cases h1a : j₁ < n / 3 <;> by_cases h2a : j₂ < n / 3
    · have := mf3_0_prop n i₁ j₁ hmod hge hi₁ h1a
      have := mf3_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h2b : j₂ < 2 * (n / 3)
      · have := mf3_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf3_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf3_s_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
    · by_cases h1b : j₁ < 2 * (n / 3)
      · have := mf3_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
      · have := mf3_s_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h1b : j₁ < 2 * (n / 3) <;> by_cases h2b : j₂ < 2 * (n / 3)
      · have := mf3_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_s_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
      · have := mf3_s_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_s_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_s_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    by_cases h1a : j₁ < n / 3 <;> by_cases h2a : j₂ < n / 3
    · have := mf3_0_prop n i₁ j₁ hmod hge hi₁ h1a
      have := mf3_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h2b : j₂ < 2 * (n / 3)
      · have := mf3_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf3_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf3_d_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
    · by_cases h1b : j₁ < 2 * (n / 3)
      · have := mf3_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
      · have := mf3_d_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h1b : j₁ < 2 * (n / 3) <;> by_cases h2b : j₂ < 2 * (n / 3)
      · have := mf3_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf3_d_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega
      · have := mf3_d_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf3_d_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1a h1b
        have := mf3_d_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2a h2b; omega

/-!
@divert: main
### Family $F_4$: `n % 6 = 0`, `n ≥ 12` {#sec:fam4}

Here `n = 2 * m = 3 * k` (`m ≥ 6`, `k ≥ 4`). `p4 n j` places three boundary pins at
`j = 0 ↦ n - 2`, `j = m - 2 ↦ 0`, and `j = n - 1 ↦ 2` covering `{0, 2, n - 2}`, while
`1 ≤ j ≤ m - 3` steps through `{4, 6, ..., n - 4}` via `2 * j + 2` and `m - 1 ≤ j ≤ n - 2`
steps through `{1, 3, ..., n - 1}` via `2 * (j - (m - 1)) + 1`. Collisions and shifts
(Table~\ref{tab:fam4}) separate cleanly between the two diagonal directions:
- *Sum:* Both main blocks step by `+1`, omitting `{(s + 2) % n, (s + m) % n, (s + m + 1) % n}` and
  colliding only at the three seams `j = m - 1` (`i < n - 1`), `j = n - 5` (`i + j < n`), and
  `j = n - 1` (`i < 2`), which `mf4_s` shifts into those three omitted residues.
- *Diff:* Since `3 ∣ n`, Block~1 stays in `(d + 2) % 3` and Block~2 stays in `d % 3`,
  leaving `(d + 1) % 3` vacant across both blocks. Within either block, `j₁ < j₂` collide iff
  `j₂ - j₁ = k`; `mf4_d` lowers the wrapped block tails (`i ≥ k` with `j ≥ 1 + k` in Block~1 or
  `j ≥ m - 1 + k` in Block~2) injectively into `(d + 1) % 3`.

\begin{table}[htbp]
\centering
\scriptsize
\setlength{\tabcolsep}{3pt}
\begin{tabular}{@{}lllll@{}}
\toprule
Dir. & Shifted region / pin & Unshifted `l` & Majorant `mf4_s` / `mf4_d` & Offset from `s` / `d` \\
\midrule
Sum & Seams `j = m - 1, n - 5, n - 1` & `i+1, i+n-7, i+2` & `l - 1, l - (m - 2), l - 1` & `m+1, m, 2 (mod n)` \\
Diff & Region A (`1 + k ≤ j ≤ m - 3, i ≥ k`) & `i + 2*j + 2 - n ≥ 4` & `l - 1` & `[4, m - 8]` \\
Diff & Region B (`j = m - 1 + k, k ≤ i < 2 * k`) & `i - k + 1 ≥ 1` & `l - 1` & `m - 1` \\
Diff & Region C (`j = m - 1 + k, i ≥ 2 * k`) & `i - k + 1 ≥ k + 1` & `l - 4` (`n=12`), `l - 5` & `2` (`n=12`), `m - 5` \\
Diff & Region D (`m + k ≤ j ≤ n - 2, i ≥ k`) & `i + 2*j - 2*n + 3 ≥ 3` & `l - 2` & `[m + 1, n - 5]` \\
Diff & Pins `j = 0, m - 2, n - 1` & `(i + p4 n j) % n` & `l` & `-2, m - 2, n + 1` \\
\bottomrule
\end{tabular}
\caption{Seam and block collision regions and offsets for Family~$F_4$ (`n = 2 * m = 3 * k ≥ 12`).}
\label{tab:fam4}
\end{table}
-/

def p4 (n j : ℕ) : ℕ :=
  let m := n / 2
  if j = 0 then n - 2
  else if j < m - 2 then 2 * j + 2
  else if j = m - 2 then 0
  else if j < n - 1 then 2 * (j - (m - 1)) + 1
  else 2

def mf4_s (n i j : ℕ) : ℕ :=
  let l := split_mod n (p4 n) i j
  let m := n / 2
  if j = m - 1 ∧ i < n - 1 then l - 1
  else if j = n - 5 ∧ i + j < n then l - (m - 2)
  else if j = n - 1 ∧ i < 2 then l - 1
  else l

def mf4_d (n i j : ℕ) : ℕ :=
  let l := split_mod n (p4 n) i j
  let m := n / 2
  let k := n / 3
  if 1 + k ≤ j ∧ j ≤ m - 3 ∧ i ≥ k then l - 1
  else if j = m - 1 + k ∧ i ≥ k ∧ i < 2 * k then l - 1
  else if j = m - 1 + k ∧ i ≥ 2 * k ∧ n = 12 then l - 4
  else if j = m - 1 + k ∧ i ≥ 2 * k ∧ n ≠ 12 then l - 5
  else if m + k ≤ j ∧ j ≤ n - 2 ∧ i ≥ k then l - 2
  else l

/-!
\begin{lemma}\label{lem:fam4}
For every `n ≥ 12` with `n % 6 = 0`, `p4 n` defines an incremental cyclic Latin square
(`solve_family4`, proved in Appendix~\ref{app:families}).
\end{lemma}
\FloatBarrier

@divert: app_families
### Family $F_4$ Proofs (`p4_*`, `mf4_*_prop`, `solve_family4`)

`p4_lt` and `p4_ge` split columns at `n / 2 - 1`. Because `mf4_s` shifts seams while
`mf4_d` shifts wrapped block tails, `solve_family4` uses tailored $3$-way column partitions:
at `n / 2 - 1` and `n - 5` for sum-diagonals (`mf4_s_0_prop`--`mf4_s_2_prop`), and at
`n / 2 - 1` and `n / 2 - 1 + n / 3` for diff-diagonals (`mf4_d_0_prop`--`mf4_d_2_prop`),
discharging each of the $3 \times 3 = 9$ region-pair subgoals via `omega`:
-/

lemma p4_lt (n j : ℕ) (hj : j < n / 2 - 1) :
    (j = 0 ∧ p4 n j = n - 2) ∨
    (1 ≤ j ∧ j < n / 2 - 2 ∧ p4 n j = 2 * j + 2) ∨
    (j = n / 2 - 2 ∧ p4 n j = 0) := by
  dsimp only [p4]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h3, rfl⟩)
  · omega
  · omega

lemma p4_ge (n j : ℕ) (hge : n ≥ 12) (hj : ¬ j < n / 2 - 1) (hjlt : j < n) :
    (n / 2 - 1 ≤ j ∧ j < n - 1 ∧ p4 n j = 2 * (j - (n / 2 - 1)) + 1) ∨
    (j = n - 1 ∧ p4 n j = 2) := by
  dsimp only [p4]
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · omega
  · exact Or.inl ⟨by omega, h4, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

lemma mf4_s_0_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n) (hj : j < n / 2 - 1) :
    mf4_s n i j < n ∧
    ((j = 0 ∧ (mf4_s n i j = i + n - 2 ∨ mf4_s n i j + 2 = i)) ∨
     (1 ≤ j ∧ j < n / 2 - 2 ∧ (mf4_s n i j = i + 2 * j + 2 ∨ mf4_s n i j + n = i + 2 * j + 2)) ∨
     (j = n / 2 - 2 ∧ mf4_s n i j = i)) := by
  have hp := p4_lt n j hj
  have hv := split_mod_prop n (p4 n) i j
  have hf : mf4_s n i j = split_mod n (p4 n) i j := by
    dsimp only [mf4_s]; split_ifs <;> omega
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h1, h2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨h1, by omega⟩)⟩

lemma mf4_s_1_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n)
    (hj1 : ¬ j < n / 2 - 1) (hj2 : j < n - 5) :
    mf4_s n i j < n ∧
    ((j = n / 2 - 1 ∧ i < n - 1 ∧ mf4_s n i j = i) ∨
     (j = n / 2 - 1 ∧ i = n - 1 ∧ mf4_s n i j = 0) ∨
     (n / 2 ≤ j ∧ j < n - 5 ∧
      (mf4_s n i j + n = i + 2 * j + 3 ∨ mf4_s n i j + 2 * n = i + 2 * j + 3))) := by
  have hp := p4_ge n j hge hj1 (by omega)
  have hv := split_mod_prop n (p4 n) i j
  dsimp only [mf4_s]
  split_ifs with hs1 hs2 hs3
  · refine ⟨by omega, Or.inl ⟨hs1.1, hs1.2, by omega⟩⟩
  · omega
  · omega
  · by_cases hjm : j = n / 2 - 1
    · refine ⟨by omega, Or.inr (Or.inl ⟨hjm, by omega, by omega⟩)⟩
    · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, hj2, by omega⟩)⟩

lemma mf4_s_2_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n) (hjlt : j < n)
    (hj2 : ¬ j < n - 5) :
    mf4_s n i j < n ∧
    ((j = n - 5 ∧ i < 5 ∧ mf4_s n i j = i + n / 2 - 5) ∨
     (j = n - 1 ∧ i < 2 ∧ mf4_s n i j = i + 1) ∨
     (j = n - 1 ∧ i ≥ 2 ∧ (mf4_s n i j = i + 2 ∨ mf4_s n i j + n = i + 2)) ∨
     (j < n - 1 ∧ (j ≠ n - 5 ∨ i ≥ 5) ∧
      (mf4_s n i j + n = i + 2 * j + 3 ∨ mf4_s n i j + 2 * n = i + 2 * j + 3))) := by
  have hp := p4_ge n j hge (by omega) hjlt
  have hv := split_mod_prop n (p4 n) i j
  by_cases hjn1 : j = n - 1
  · have hp1 : p4 n j = 2 := by rcases hp with ⟨_, hlt, _⟩ | ⟨_, hp1⟩ <;> omega
    by_cases hi2 : i < 2
    · have hf : mf4_s n i j = split_mod n (p4 n) i j - 1 := by
        dsimp only [mf4_s]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inl ⟨hjn1, hi2, by omega⟩)⟩
    · have hf : mf4_s n i j = split_mod n (p4 n) i j := by
        dsimp only [mf4_s]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hjn1, by omega, by omega⟩))⟩
  · have hp1 : p4 n j = 2 * (j - (n / 2 - 1)) + 1 := by
      rcases hp with ⟨_, _, hp1⟩ | ⟨hjn, _⟩ <;> omega
    by_cases hj5 : j = n - 5 ∧ i < 5
    · have hf : mf4_s n i j = split_mod n (p4 n) i j - (n / 2 - 2) := by
        dsimp only [mf4_s]; split_ifs <;> omega
      refine ⟨by omega, Or.inl ⟨hj5.1, hj5.2, by omega⟩⟩
    · have hf : mf4_s n i j = split_mod n (p4 n) i j := by
        dsimp only [mf4_s]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

lemma mf4_d_0_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n) (hj : j < n / 2 - 1) :
    mf4_d n i j < n ∧
    ((j = 0 ∧ (mf4_d n i j = i + n - 2 ∨ mf4_d n i j + 2 = i)) ∨
     (j = n / 2 - 2 ∧ mf4_d n i j = i) ∨
     (1 + n / 3 ≤ j ∧ j ≤ n / 2 - 3 ∧ i ≥ n / 3 ∧ mf4_d n i j + n = i + 2 * j + 1) ∨
     (1 ≤ j ∧ j ≤ n / 2 - 3 ∧ (j < 1 + n / 3 ∨ i < n / 3) ∧
      (mf4_d n i j = i + 2 * j + 2 ∨ mf4_d n i j + n = i + 2 * j + 2))) := by
  have hp := p4_lt n j hj
  have hv := split_mod_prop n (p4 n) i j
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hf : mf4_d n i j = split_mod n (p4 n) i j := by
      dsimp only [mf4_d]; split_ifs <;> omega
    refine ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · by_cases hw : 1 + n / 3 ≤ j ∧ i ≥ n / 3
    · have hf : mf4_d n i j = split_mod n (p4 n) i j - 1 := by
        dsimp only [mf4_d]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hw.1, by omega, hw.2, by omega⟩))⟩
    · have hf : mf4_d n i j = split_mod n (p4 n) i j := by
        dsimp only [mf4_d]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨h1, by omega, by omega, by omega⟩))⟩
  · have hf : mf4_d n i j = split_mod n (p4 n) i j := by
      dsimp only [mf4_d]; split_ifs <;> omega
    refine ⟨by omega, Or.inr (Or.inl ⟨h1, by omega⟩)⟩

lemma mf4_d_1_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n)
    (hj1 : ¬ j < n / 2 - 1) (hj2 : j < n / 2 - 1 + n / 3) :
    mf4_d n i j < n ∧
    (mf4_d n i j + n = i + 2 * j + 3 ∨ mf4_d n i j + 2 * n = i + 2 * j + 3) := by
  have hp := p4_ge n j hge hj1 (by omega)
  have hv := split_mod_prop n (p4 n) i j
  have hf : mf4_d n i j = split_mod n (p4 n) i j := by
    dsimp only [mf4_d]; split_ifs <;> omega
  rcases hp with ⟨_, _, hp1⟩ | ⟨hjn, _⟩ <;> omega

lemma mf4_d_2_prop (n i j : ℕ) (hmod : n % 6 = 0) (hge : n ≥ 12) (hi : i < n) (hjlt : j < n)
    (hj2 : ¬ j < n / 2 - 1 + n / 3) :
    mf4_d n i j < n ∧
    ((j = n / 2 - 1 + n / 3 ∧ n / 3 ≤ i ∧ i < 2 * (n / 3) ∧ mf4_d n i j + n / 3 = i) ∨
     (j = n / 2 - 1 + n / 3 ∧ i ≥ 2 * (n / 3) ∧ n = 12 ∧ mf4_d n i j + 7 = i) ∨
     (j = n / 2 - 1 + n / 3 ∧ i ≥ 2 * (n / 3) ∧ n ≥ 18 ∧ mf4_d n i j + n / 3 + 4 = i) ∨
     (n / 2 + n / 3 ≤ j ∧ j ≤ n - 2 ∧ i ≥ n / 3 ∧ mf4_d n i j + 2 * n = i + 2 * j + 1) ∨
     (j ≤ n - 2 ∧ i < n / 3 ∧
      (mf4_d n i j + n = i + 2 * j + 3 ∨ mf4_d n i j + 2 * n = i + 2 * j + 3)) ∨
     (j = n - 1 ∧ (mf4_d n i j = i + 2 ∨ mf4_d n i j + n = i + 2))) := by
  have hp := p4_ge n j hge (by omega) hjlt
  have hv := split_mod_prop n (p4 n) i j
  by_cases hjn1 : j = n - 1
  · have hp1 : p4 n j = 2 := by rcases hp with ⟨_, hlt, _⟩ | ⟨_, hp1⟩ <;> omega
    have hf : mf4_d n i j = split_mod n (p4 n) i j := by
      dsimp only [mf4_d]; split_ifs <;> omega
    refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hjn1, by omega⟩))))⟩
  · have hp1 : p4 n j = 2 * (j - (n / 2 - 1)) + 1 := by
      rcases hp with ⟨_, _, hp1⟩ | ⟨hjn, _⟩ <;> omega
    by_cases hik : i < n / 3
    · have hf : mf4_d n i j = split_mod n (p4 n) i j := by
        dsimp only [mf4_d]; split_ifs <;> omega
      refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hik, by omega⟩))))⟩
    · by_cases hjm : j = n / 2 - 1 + n / 3
      · by_cases hi2k : i < 2 * (n / 3)
        · have hf : mf4_d n i j = split_mod n (p4 n) i j - 1 := by
            dsimp only [mf4_d]; split_ifs <;> omega
          refine ⟨by omega, Or.inl ⟨hjm, by omega, hi2k, by omega⟩⟩
        · by_cases hn12 : n = 12
          · have hf : mf4_d n i j = split_mod n (p4 n) i j - 4 := by
              dsimp only [mf4_d]; split_ifs <;> omega
            refine ⟨by omega, Or.inr (Or.inl ⟨hjm, by omega, hn12, by omega⟩)⟩
          · have hf : mf4_d n i j = split_mod n (p4 n) i j - 5 := by
              dsimp only [mf4_d]; split_ifs <;> omega
            refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hjm, by omega, by omega, by omega⟩))⟩
      · have hf : mf4_d n i j = split_mod n (p4 n) i j - 2 := by
          dsimp only [mf4_d]; split_ifs <;> omega
        refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))⟩

lemma solve_family4 (n : ℕ)
    (hmod : n % 6 = 0) (hge : n ≥ 12) :
    ∃ cp : Index n → Index n,
      Bijective cp ∧
      IsCyclic n (colPermSquare n cp) ∧
      IsLatin n (colPermSquare n cp) ∧
      IsIncremental n (colPermSquare n cp) := by
  apply exists_incremental n (p4 n) (mf4_s n) (mf4_d n)
  · intro j hj
    by_cases h1 : j < n / 2 - 1
    · have := p4_lt n j h1; omega
    · have := p4_ge n j hge h1 hj; omega
  · intro j₁ hj₁ j₂ hj₂ heq
    by_cases h1 : j₁ < n / 2 - 1 <;> by_cases h2 : j₂ < n / 2 - 1
    · have := p4_lt n j₁ h1; have := p4_lt n j₂ h2; omega
    · have := p4_lt n j₁ h1; have := p4_ge n j₂ hge h2 hj₂; omega
    · have := p4_ge n j₁ hge h1 hj₁; have := p4_lt n j₂ h2; omega
    · have := p4_ge n j₁ hge h1 hj₁; have := p4_ge n j₂ hge h2 hj₂; omega
  · intro i _ j _; dsimp only [mf4_s]; split_ifs <;> omega
  · intro i _ j _; dsimp only [mf4_d]; split_ifs <;> omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hs hfeq
    by_cases h1a : j₁ < n / 2 - 1 <;> by_cases h2a : j₂ < n / 2 - 1
    · have := mf4_s_0_prop n i₁ j₁ hmod hge hi₁ h1a
      have := mf4_s_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h2b : j₂ < n - 5
      · have := mf4_s_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf4_s_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_s_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf4_s_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
    · by_cases h1b : j₁ < n - 5
      · have := mf4_s_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_s_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
      · have := mf4_s_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_s_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h1b : j₁ < n - 5 <;> by_cases h2b : j₂ < n - 5
      · have := mf4_s_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_s_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_s_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_s_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
      · have := mf4_s_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_s_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_s_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_s_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hd hfeq
    by_cases h1a : j₁ < n / 2 - 1 <;> by_cases h2a : j₂ < n / 2 - 1
    · have := mf4_d_0_prop n i₁ j₁ hmod hge hi₁ h1a
      have := mf4_d_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h2b : j₂ < n / 2 - 1 + n / 3
      · have := mf4_d_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf4_d_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_d_0_prop n i₁ j₁ hmod hge hi₁ h1a
        have := mf4_d_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
    · by_cases h1b : j₁ < n / 2 - 1 + n / 3
      · have := mf4_d_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_d_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
      · have := mf4_d_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_d_0_prop n i₂ j₂ hmod hge hi₂ h2a; omega
    · by_cases h1b : j₁ < n / 2 - 1 + n / 3 <;> by_cases h2b : j₂ < n / 2 - 1 + n / 3
      · have := mf4_d_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_d_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_d_1_prop n i₁ j₁ hmod hge hi₁ h1a h1b
        have := mf4_d_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega
      · have := mf4_d_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_d_1_prop n i₂ j₂ hmod hge hi₂ h2a h2b; omega
      · have := mf4_d_2_prop n i₁ j₁ hmod hge hi₁ hj₁ h1b
        have := mf4_d_2_prop n i₂ j₂ hmod hge hi₂ hj₂ h2b; omega

/-!
@divert: app_small
\begin{lemma}\label{lem:small}
For each `n ∈ {8, 9, 15, 21}`, the explicit witnesses `p8`--`p21` and majorants below
define an incremental cyclic Latin square.
\end{lemma}

Because `exists_incremental` quantifies over unbounded `ℕ` and $4$-tuples `(i₁, j₁, i₂, j₂)`,
`exists_incremental_of_fin_decide` restricts all quantifiers to `Index n` and eliminates `i₂` via
`i₂ = i₁ + j₁ - j₂` on sum-diagonals and `i₂ = i₁ + j₂ - j₁` on diff-diagonals, reducing each
dimension to at most `n ^ 3` finite triples (`21 ^ 3 = 9261` at `n = 21`) discharged by `by decide`:
- *`n = 8`:* sum-diagonal columns `{0, 3}` collide (omitting `(s + 4) % 8`), diff-diagonal
  columns `{1, 6}` collide (omitting `(d + 1) % 8`).
- *`n = 9`:* diff-diagonals have no collisions (`mf9_d = split_mod`); sum-diagonal column pairs
  `{0, 5}` and `{1, 6}` collide (omitting `(s + 2) % 9, (s + 3) % 9`).
- *`n = 15`:* sum-diagonals have no collisions (`mf15_s = split_mod`); diff-diagonal column pairs
  `{3, 13}` and `{9, 14}` collide (omitting `(d + 2) % 15, (d + 5) % 15`).
- *`n = 21`:* sum-diagonal column pairs `{0, 7}, {1, 8}, {2, 9}, {3, 14}` collide
  (omitting `(s + 7) % 21, (s + 8) % 21, (s + 10) % 21, (s + 14) % 21`); diff-diagonal column pairs
  `{2, 18}, {5, 19}` collide (omitting `(d + 2) % 21, (d + 5) % 21`).
-/

lemma exists_incremental_of_fin_decide
    (n : ℕ)
    (p : ℕ → ℕ)
    (mf_s mf_d : ℕ → ℕ → ℕ)
    (h_all :
      (∀ j : Index n, p j.val < n) ∧
      (∀ j₁ j₂ : Index n, p j₁.val = p j₂.val → j₁ = j₂) ∧
      (∀ i j : Index n, mf_s i.val j.val ≤ split_mod n p i.val j.val) ∧
      (∀ i j : Index n, mf_d i.val j.val ≤ split_mod n p i.val j.val) ∧
      (∀ i₁ j₁ j₂ : Index n, j₂.val ≤ i₁.val + j₁.val → i₁.val + j₁.val - j₂.val < n →
        mf_s i₁.val j₁.val = mf_s (i₁.val + j₁.val - j₂.val) j₂.val → j₁ = j₂) ∧
      (∀ i₁ j₁ j₂ : Index n, j₁.val ≤ i₁.val + j₂.val → i₁.val + j₂.val - j₁.val < n →
        mf_d i₁.val j₁.val = mf_d (i₁.val + j₂.val - j₁.val) j₂.val → j₁ = j₂)) :
    ∃ cp : Index n → Index n,
      Bijective cp ∧
      IsCyclic n (colPermSquare n cp) ∧
      IsLatin n (colPermSquare n cp) ∧
      IsIncremental n (colPermSquare n cp) := by
  rcases h_all with ⟨h1, h2, h3, h4, h5, h6⟩
  apply exists_incremental n p mf_s mf_d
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

def p8 : ℕ → ℕ
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 2 | 6 => 7 | _ => 5

def mf8_s (i j : ℕ) : ℕ :=
  if j = 3 ∧ i < 4 then i + 1
  else if j = 3 ∧ i = 4 then 3
  else split_mod 8 p8 i j

def mf8_d (i j : ℕ) : ℕ :=
  if j = 6 ∧ (i = 5 ∨ i = 6) then i - 5
  else if j = 6 ∧ i = 7 then 5
  else split_mod 8 p8 i j

lemma solve_8 :
    ∃ cp : Fin 8 → Fin 8,
      Bijective cp ∧
      IsCyclic 8 (colPermSquare 8 cp) ∧
      IsLatin 8 (colPermSquare 8 cp) ∧
      IsIncremental 8 (colPermSquare 8 cp) :=
  exists_incremental_of_fin_decide 8 p8 mf8_s mf8_d (by decide)

def p9 : ℕ → ℕ
  | 0 => 0 | 1 => 6 | 2 => 3 | 3 => 1 | 4 => 8 | 5 => 5 | 6 => 2 | 7 => 4 | _ => 7

def mf9_s (i j : ℕ) : ℕ :=
  if j = 5 ∧ i < 3 then i + 4
  else if j = 5 ∧ i = 3 then 2
  else if j = 6 ∧ i < 2 then i
  else if j = 6 ∧ (i = 2 ∨ i = 3) then 2 * i - 3
  else split_mod 9 p9 i j

def mf9_d (i j : ℕ) : ℕ := split_mod 9 p9 i j

lemma solve_9 :
    ∃ cp : Fin 9 → Fin 9,
      Bijective cp ∧
      IsCyclic 9 (colPermSquare 9 cp) ∧
      IsLatin 9 (colPermSquare 9 cp) ∧
      IsIncremental 9 (colPermSquare 9 cp) :=
  exists_incremental_of_fin_decide 9 p9 mf9_s mf9_d (by decide)

def p15 : ℕ → ℕ
  | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 9 | 4 => 12
  | 5 => 8 | 6 => 5 | 7 => 2 | 8 => 13 | 9 => 1
  | 10 => 4 | 11 => 7 | 12 => 10 | 13 => 14 | _ => 11

def mf15_s (i j : ℕ) : ℕ := split_mod 15 p15 i j

def mf15_d (i j : ℕ) : ℕ :=
  if j = 13 ∧ i = 10 then 5
  else if j = 13 ∧ 11 ≤ i ∧ i ≤ 14 then i - 8
  else if j = 14 ∧ (i = 5 ∨ i = 6) then i - 5
  else if j = 14 ∧ 7 ≤ i ∧ i ≤ 10 then i - 6
  else if j = 14 ∧ (i = 11 ∨ i = 12 ∨ i = 14) then 2
  else if j = 14 ∧ i = 13 then 1
  else split_mod 15 p15 i j

lemma solve_15 :
    ∃ cp : Fin 15 → Fin 15,
      Bijective cp ∧
      IsCyclic 15 (colPermSquare 15 cp) ∧
      IsLatin 15 (colPermSquare 15 cp) ∧
      IsIncremental 15 (colPermSquare 15 cp) :=
  exists_incremental_of_fin_decide 15 p15 mf15_s mf15_d (by decide)

def p21 : ℕ → ℕ
  | 0 => 0 | 1 => 18 | 2 => 15 | 3 => 12 | 4 => 9 | 5 => 6 | 6 => 3
  | 7 => 7 | 8 => 4 | 9 => 1 | 10 => 14 | 11 => 17 | 12 => 10 | 13 => 16
  | 14 => 2 | 15 => 5 | 16 => 11 | 17 => 8 | 18 => 20 | 19 => 13 | _ => 19

def mf21_s (i j : ℕ) : ℕ :=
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
  else split_mod 21 p21 i j

def mf21_d (i j : ℕ) : ℕ :=
  if j = 18 ∧ 16 ≤ i ∧ i ≤ 20 then i - 13
  else if j = 19 ∧ 14 ≤ i ∧ i ≤ 16 then i - 14
  else if j = 19 ∧ 17 ≤ i ∧ i ≤ 20 then i - 17
  else split_mod 21 p21 i j

lemma solve_21 :
    ∃ cp : Fin 21 → Fin 21,
      Bijective cp ∧
      IsCyclic 21 (colPermSquare 21 cp) ∧
      IsLatin 21 (colPermSquare 21 cp) ∧
      IsIncremental 21 (colPermSquare 21 cp) :=
  exists_incremental_of_fin_decide 21 p21 mf21_s mf21_d (by decide)

/-!
@divert: main
### Existence of Incremental Cyclic Latin Squares {#sec:exists-cyclic}

Families $F_1$--$F_4$ cover all `n ≥ 4` (`n ≠ 4 ∧ n ≠ 6`) except `n ∈ {8, 9, 15, 21}`
below the thresholds `n ≥ 10` ($F_2$) and `n ≥ 27` ($F_3$), which are certified by
`solve_8`, `solve_9`, `solve_15`, and `solve_21` in Appendix~\ref{app:small}
(Lemma~\ref{lem:small}).

\begin{theorem}\label{thm:main2}
For every `n ≥ 4` with `n ≠ 4 ∧ n ≠ 6`, there exists a bijection `cp : Index n → Index n` such that
`colPermSquare n cp` is cyclic , Latin, and incremental.
\end{theorem}

In `exists_cyclic_incremental`, a single `omega` call establishes an exhaustive $8$-way partition
`hmod` of all `n ≥ 4` with `n ≠ 4 ∧ n ≠ 6` by residue class modulo~$6$, and `rcases` dispatches
each branch directly to Lemmas~\ref{lem:fam1}--\ref{lem:fam4} and~\ref{lem:small}:
-/

theorem exists_cyclic_incremental
    (n : ℕ) (h : n ≥ 4) (hn : n ≠ 4 ∧ n ≠ 6) :
    ∃ cp : Index n → Index n,
          Bijective cp
        ∧ IsCyclic n (colPermSquare n cp)
        ∧ IsLatin n (colPermSquare n cp)
        ∧ IsIncremental n (colPermSquare n cp) := by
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
@divert: app_noncyclic
Explicit non-cyclic incremental Latin squares `L4` and `L6`~\cite{PalomarLean,CompanionRepo} are
given by the matrices:
\[
  \text{\leancode{L4}} :=
  \begin{pmatrix}
    2 & 0 & 1 & 3 \\
    1 & 3 & 2 & 0 \\
    0 & 2 & 3 & 1 \\
    3 & 1 & 0 & 2
  \end{pmatrix},
  \qquad
  \text{\leancode{L6}} :=
  \begin{pmatrix}
    1 & 0 & 2 & 3 & 5 & 4 \\
    3 & 1 & 4 & 0 & 2 & 5 \\
    4 & 3 & 5 & 2 & 1 & 0 \\
    0 & 2 & 1 & 5 & 4 & 3 \\
    2 & 5 & 0 & 4 & 3 & 1 \\
    5 & 4 & 3 & 1 & 0 & 2
  \end{pmatrix}.
\]

\begin{lemma}\label{lem:L4L6}
`L4` and `L6` are non-cyclic incremental Latin squares.
\end{lemma}

`isLatin_and_isIncremental_of_fin_decide` upgrades row/column injectivity on `Index n` to `IsLatin`,
applies `isIncremental_iff_diagsOk`, and bounds active sum-diagonals `s < 2 * n - 1` and active
diff-diagonals `-(n : ℤ) + 1 ≤ d ≤ (n : ℤ) - 1` over `Fin (2 * n - 1)` (discharging both
out-of-range diagonal cases via the shared empty-slice helper `sliceOk_le_of_empty`), allowing
`by decide` to certify both `L4` and `L6`:
-/

def L4_Nat : ℕ → ℕ → ℕ
  | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 1 | 0, _ => 3
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 2 | 1, _ => 0
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, _ => 1
  | _, 0 => 3 | _, 1 => 1 | _, 2 => 0 | _, _ => 2

def L4 : Fin 4 × Fin 4 → Fin 4
  | (i, j) => ⟨L4_Nat i.val j.val % 4, mod_lt _ (by decide)⟩

def L6_Nat : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 5 | 0, _ => 4
  | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 4 | 1, 3 => 0 | 1, 4 => 2 | 1, _ => 5
  | 2, 0 => 4 | 2, 1 => 3 | 2, 2 => 5 | 2, 3 => 2 | 2, 4 => 1 | 2, _ => 0
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 5 | 3, 4 => 4 | 3, _ => 3
  | 4, 0 => 2 | 4, 1 => 5 | 4, 2 => 0 | 4, 3 => 4 | 4, 4 => 3 | 4, _ => 1
  | _, 0 => 5 | _, 1 => 4 | _, 2 => 3 | _, 3 => 1 | _, 4 => 0 | _, _ => 2

def L6 : Fin 6 × Fin 6 → Fin 6
  | (i, j) => ⟨L6_Nat i.val j.val % 6, mod_lt _ (by decide)⟩

lemma sliceOk_le_of_empty (n k : ℕ) (S : Square n)
    (CP : CellPred n) [DecidablePred CP] (hemp : ∀ ij, ¬ CP ij) :
    #(sliceOk n CP k S) ≤ k + 1 := by
  have h0 : sliceOk n CP k S = ∅ := by
    ext ij; simp [sliceOk, hemp ij]
  rw [h0, Finset.card_empty]; omega

lemma isLatin_and_isIncremental_of_fin_decide (n : ℕ) (L : Square n)
    (h_decide :
      (∀ i j₁ j₂ : Index n, L (i, j₁) = L (i, j₂) → j₁ = j₂) ∧
      (∀ j i₁ i₂ : Index n, L (i₁, j) = L (i₂, j) → i₁ = i₂) ∧
      (∀ k : Index n, ∀ s : Fin (2 * n - 1),
        #(sDiagOk n s.val k.val L) ≤ k.val + 1) ∧
      (∀ k : Index n, ∀ d : Fin (2 * n - 1),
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
    · exact sliceOk_le_of_empty n k L _ (fun ⟨i, j⟩ => by have := i.isLt; have := j.isLt; omega)
  · intro d
    by_cases hd : -(n : ℤ) + 1 ≤ d ∧ d ≤ (n : ℤ) - 1
    · let d_nat : ℕ := (d + ((n : ℤ) - 1)).toNat
      have hd_lt : d_nat < 2 * n - 1 := by omega
      have hd_eq : ((d_nat : ℤ) - ((n : ℤ) - 1)) = d := by omega
      rw [← hd_eq]
      exact hdiff ⟨k, hk⟩ ⟨d_nat, hd_lt⟩
    · exact sliceOk_le_of_empty n k L _ (fun ⟨i, j⟩ => by have := i.isLt; have := j.isLt; omega)

lemma isLatin_and_isIncremental_L4 : IsLatin 4 L4 ∧ IsIncremental 4 L4 :=
  isLatin_and_isIncremental_of_fin_decide 4 L4 (by decide)

lemma not_isCyclic_L4 : ¬ IsCyclic 4 L4 := by
  intro h; have := h 0 0; revert this; decide

lemma isLatin_and_isIncremental_L6 : IsLatin 6 L6 ∧ IsIncremental 6 L6 :=
  isLatin_and_isIncremental_of_fin_decide 6 L6 (by decide)

lemma not_isCyclic_L6 : ¬ IsCyclic 6 L6 := by
  intro h; have := h 0 0; revert this; decide

/-!
@divert: main
## Combined Existence, Obstructions, and Complexity {#sec:combined}

*Why no cyclic solution exists for `n ∈ {4, 6}`.* When $\gcd(n, 6) > 1$, the Hall--Paige /
toroidal $n$-queens obstruction shows that no permutation `cp` of `Index n` makes both
`j ↦ (cp j - j) % n` and `j ↦ (cp j + j) % n` bijections (summing `cp j - j` modulo `n` yields a parity
contradiction when `2 ∣ n`, and similarly when `3 ∣ n`). Every `colPermSquare n cp` with
$\gcd(n, 6) > 1$ therefore has diagonal collisions. For `n ≥ 8`, the board is large enough to
lower colliding corners or seams into omitted diagonal values; for `n ∈ {4, 6}`, exhaustive
search over all $4! = 24$ and $6! = 720$ permutations confirms that every `colPermSquare n cp`
violates `IsIncremental`~\cite{CompanionRepo}. Explicit non-cyclic incremental Latin squares `L4`
and `L6` are certified in Appendix~\ref{app:noncyclic} (Lemma~\ref{lem:L4L6}).

*Algorithmic complexity.* Since `p1`--`p4` are piecewise-linear, computing `cp j` takes
$O(1)$ time per column ($O(n)$ for `cp`), and evaluating `(colPermSquare n cp (i, j)).val < q` takes
$O(1)$ time per cell ($O(n^2)$ for the full square, vs.\ $O(n^3)$ for naive diagonal prefix
checking); see the executable generator in \path{src/lean/Incremental-NC-Coins.lean}~\cite{CompanionRepo}.

\begin{theorem}\label{thm:main3}
For every `n ≥ 4`, there exists an incremental Latin square `L : Square n`.
\end{theorem}

\begin{theorem}\label{thm:main4}
For every `n ≥ 4`, there exists an incremental Latin square `L : Square n`
simultaneously representing $(n,q)$-queens solutions `queensFromSquare n q L` for all `0 ≤ q ≤ n`.
\end{theorem}

`exists_incremental_ge_4` splits on `n = 4` (`L4`), `n = 6` (`L6`), and `n ≠ 4 ∧ n ≠ 6`
(`exists_cyclic_incremental`), and `exists_incremental_representing_nq_queens` pairs that witness
with Theorem~\ref{thm:main1} (`incremental_represents_nq_queens`):
-/

theorem exists_incremental_ge_4
    (n : ℕ) (hge : n ≥ 4) :
    ∃ L : Square n, IsLatin n L ∧ IsIncremental n L := by
  by_cases h4 : n = 4
  · subst h4
    exact ⟨L4, isLatin_and_isIncremental_L4⟩
  · by_cases h6 : n = 6
    · subst h6
      exact ⟨L6, isLatin_and_isIncremental_L6⟩
    · obtain ⟨cp, _hp_bij, _hCyc, hLat, hInc⟩ := exists_cyclic_incremental n hge ⟨h4, h6⟩
      exact ⟨colPermSquare n cp, hLat, hInc⟩

theorem exists_incremental_representing_nq_queens
    (n : ℕ) (hge : n ≥ 4) :
    ∃ L : Square n, IsLatin n L ∧ IsIncremental n L
        ∧ ∀ q : ℕ, q ≤ n → IsNQQueensSolution n q (queensFromSquare n q L) := by
  obtain ⟨L, hLat, hInc⟩ := exists_incremental_ge_4 n hge
  exact ⟨L, hLat, hInc, fun q hq => incremental_represents_nq_queens n q hge hq L hLat hInc⟩

end IncrementalCyclic -- @omit

/-!
\begin{remark}
All definitions, proofs, and prose in this document---developed with the assistance of Gemini
(Google DeepMind Antigravity)---live inside the single literate Lean~4 source file
\path{src/lean/Literate-NQ-Queens-Proof.lean}~\cite{CompanionRepo,PalomarLean}. In keeping with
Terence Tao's principle that AI-assisted formalizations should be directly readable by humans,
unifying the mathematical exposition and the machine-checked Lean~4 code into one file eliminates
parallel symbol tables and guarantees that every stated definition, lemma, and theorem is verified
verbatim by Lean~4.
\end{remark}

\appendix

## Lean 4 Proofs for Infinite Families $F_1$--$F_4$ {#app:families}

@emit: app_families

## Small Cyclic Cases `n ∈ {8, 9, 15, 21}` {#app:small}

@emit: app_small

## Non-Cyclic Cases `n ∈ {4, 6}` {#app:noncyclic}

@emit: app_noncyclic

\begin{thebibliography}{99}
\raggedright

\bibitem{LLW1990}
M.-H. Le, W. Li, and E. T. Wang,
\emph{A generalization of the $n$-queen problem},
J. Systems Sci.\ Math.\ Sci.\ \textbf{3} (1990), no.~2, 183--192,
\url{https://zbmath.org/4212061}.

\bibitem{CompanionRepo}
M. Duponcheel and L. Duponcheel,
\emph{Companion repository: Incremental $(n,q)$-queens problem},
\url{https://github.com/NofanTasi/incremental-nc-coins-problem}.

\bibitem{PalomarLean}
L. Duponcheel and M. Duponcheel,
\emph{Palomar Lean~4 formalization
(\texttt{Challenge.lean}, \texttt{IncrementalNCCoins.lean}, \texttt{Solution.lean})},
\url{https://github.com/LucDuponcheelAtGitHub/incremental-nc-coins} and
\url{https://palomar-registry.org/entry?id=PALOMAR-2026-11-14-000018&version=1}.

\bibitem{MO510135}
M. Duponcheel, \emph{MathOverflow \#510135}, \url{https://mathoverflow.net/questions/510135}.

\bibitem{PSE138939}
M. Duponcheel, \emph{Puzzling SE \#138939}, \url{https://puzzling.stackexchange.com/questions/138939}.

\bibitem{MO516225}
L. Duponcheel, \emph{MathOverflow \#516225}, \url{https://mathoverflow.net/questions/516225}.

\bibitem{BS2009}
J. Bell and B. Stevens,
\emph{A survey of known results and research areas for $n$-queens},
Discrete Math.\ \textbf{309} (2009), no.~1, 1--31,
\url{https://www.sciencedirect.com/science/article/pii/S0012365X07010394}.

\bibitem{CW2010}
N. J. Cavenagh and I. M. Wanless,
\emph{On the number of transversals in Cayley tables of cyclic groups},
Discrete Appl.\ Math.\ \textbf{158} (2010), no.~2, 136--146,
\url{https://doi.org/10.1016/j.dam.2009.09.006}.

\bibitem{MY2026}
M. Mirzavaziri and D. Yaqubi,
\emph{Cyclic Latin Eulerian numbers},
arXiv:2609.28808 (2026),
\url{https://arxiv.org/abs/2609.28808}.

\end{thebibliography}
-/
