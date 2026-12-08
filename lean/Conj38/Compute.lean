import Mathlib

/-!
# The k-independent transfer computation

Columns take the values `0` (empty), `1` (top cell chosen), `2` (bottom cell chosen).
A *state* is five consecutive columns `c₀,…,c₄` (oldest first), coded as
`c₀ + 3c₁ + 9c₂ + 27c₃ + 81c₄ < 243`.

`runA s₀ m s` is the transfer value: `0` if the state `s` cannot be reached from `s₀` in `m`
steps, and otherwise `1 +` the largest number of chosen cells in the `m` new columns.
`run s₀ m` is the same table packed into one natural number (base `256`), which is what the
kernel evaluates; `eget_run` says the two agree for `m ≤ 200`.
-/

namespace Conj38

/-- Number of chosen cells in a column. -/
def pc (c : ℕ) : ℕ := if c = 0 then 0 else 1

/-- Two columns at horizontal distance one (or joined by a chord) may not share a row. -/
def hz (a b : ℕ) : Bool := !((a == 1 && b == 1) || (a == 2 && b == 2))

/-- Diagonal: the bottom cell of a column and the top cell of the column five later. -/
def dg (old new : ℕ) : Bool := !(old == 2 && new == 1)

/-- Digit `i` of a state. -/
def dig (s i : ℕ) : ℕ := s / 3 ^ i % 3

/-- The new column `c` may follow the state `s`. -/
def okStep (s c : ℕ) : Bool := hz (s / 81) c && dg (s % 3) c

/-- Candidate value through the predecessor `x + 3r` for the new state `r + 81c`. -/
def candA (V : ℕ → ℕ) (x r c : ℕ) : ℕ :=
  if okStep (x + 3 * r) c && (V (x + 3 * r) != 0) then V (x + 3 * r) + pc c else 0

/-- One transfer step on tables. -/
def stepA (V : ℕ → ℕ) (s : ℕ) : ℕ :=
  max (candA V 0 (s % 81) (s / 81)) (max (candA V 1 (s % 81) (s / 81)) (candA V 2 (s % 81) (s / 81)))

/-- The transfer table after `m` steps from `s₀`. -/
def runA (s₀ : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun s => if s = s₀ then 1 else 0
  | m + 1 => stepA (runA s₀ m)

/-! ### Packed version, evaluated by the kernel -/

def eget (V s : ℕ) : ℕ := V / 256 ^ s % 256

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pack f n + f n * 256 ^ n

def next (V : ℕ) : ℕ := pack (stepA (eget V)) 243

def run (s₀ : ℕ) : ℕ → ℕ
  | 0 => 256 ^ s₀
  | m + 1 => next (run s₀ m)

/-! ### The finite checks -/

/-- Valid start states: columns 2..6 with no horizontal conflict. -/
def startStates : List ℕ :=
  (List.range 243).filter fun s =>
    hz (dig s 0) (dig s 1) && hz (dig s 1) (dig s 2) && hz (dig s 2) (dig s 3) && hz (dig s 3) (dig s 4)

/-- Columns `0..6` of the window: `a₀, a₁` and the five digits of `s₀`. -/
def col7 (a₀ a₁ s₀ i : ℕ) : ℕ := if i = 0 then a₀ else if i = 1 then a₁ else dig s₀ (i - 2)

/-- Constraints among columns `0..6`. -/
def startOK (a₀ a₁ s₀ : ℕ) : Bool :=
  hz a₀ a₁ && hz a₁ (dig s₀ 0) && dg a₀ (dig s₀ 3) && dg a₁ (dig s₀ 4)

/-- Constraints involving the two row-2 cells `(2,0)` (bit `p`) and `(2,1)` (bit `q`). -/
def row2OK (a₀ a₁ s₀ : ℕ) (p q : Bool) : Bool :=
  !(p && q) && !(p && a₀ == 2) && !(q && a₁ == 2) && !(p && dig s₀ 3 == 2) && !(q && dig s₀ 4 == 2)

/-- End state `e` (columns `n-5..n-1`) against the start: chords and the two wraps. -/
def endOK (a₀ a₁ s₀ e : ℕ) (p : Bool) : Bool :=
  hz a₀ (dig e 0) && hz a₁ (dig e 1) && hz (dig s₀ 0) (dig e 2) && hz (dig s₀ 1) (dig e 3) &&
    hz (dig s₀ 2) (dig e 4) && !(dig e 4 == 1 && a₀ == 2) && !(dig e 4 == 2 && p)

def b2n (b : Bool) : ℕ := if b then 1 else 0

/-- Unweighted count of the start block (columns 0..6 and row 2). -/
def gU (a₀ a₁ s₀ : ℕ) (p q : Bool) : ℕ :=
  pc a₀ + pc a₁ + pc (dig s₀ 0) + pc (dig s₀ 1) + pc (dig s₀ 2) + pc (dig s₀ 3) + pc (dig s₀ 4) +
    b2n p + b2n q

/-- Weight of a column at index `i < 7` in the weighted window: row 0 weight `0` on columns
`0..4`, row 1 weight `2` on columns `1..5`, weight `1` otherwise. -/
def wcol (i c : ℕ) : ℕ :=
  if c = 1 then (if i < 5 then 0 else 1) else if c = 2 then (if 1 ≤ i ∧ i ≤ 5 then 2 else 1) else 0

def gW (a₀ a₁ s₀ : ℕ) (p q : Bool) : ℕ :=
  wcol 0 a₀ + wcol 1 a₁ + wcol 2 (dig s₀ 0) + wcol 3 (dig s₀ 1) + wcol 4 (dig s₀ 2) +
    wcol 5 (dig s₀ 3) + wcol 6 (dig s₀ 4) + b2n p + b2n q

/-- All choices of columns `0, 1` and of the two row-2 cells. -/
def combos : List (ℕ × ℕ × Bool × Bool) :=
  (List.range 3).flatMap fun a₀ => (List.range 3).flatMap fun a₁ =>
    [(a₀, a₁, false, false), (a₀, a₁, false, true), (a₀, a₁, true, false), (a₀, a₁, true, true)]

/-- All constraints of the window `2w` that involve the start block or the end state. -/
def feas2w (s₀ e a₀ a₁ : ℕ) (p q : Bool) : Bool :=
  startOK a₀ a₁ s₀ && row2OK a₀ a₁ s₀ p q && endOK a₀ a₁ s₀ e p

/-- `1 +` the best start-block weight compatible with the end state `e` (`0` if none). -/
def best2w (g : ℕ → ℕ → ℕ → Bool → Bool → ℕ) (s₀ e : ℕ) : ℕ :=
  combos.foldl (fun acc x => if feas2w s₀ e x.1 x.2.1 x.2.2.1 x.2.2.2 then
    max acc (g x.1 x.2.1 s₀ x.2.2.1 x.2.2.2 + 1) else acc) 0

/-- `tb F` = largest number of pairwise non-adjacent cells among five cells in a row,
avoiding the cells in the bit mask `F`. -/
def tbList : List ℕ :=
  [3, 2, 3, 2, 2, 2, 2, 1, 3, 2, 3, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 2, 1, 1, 1, 1, 0]
def tb (F : ℕ) : ℕ := tbList.getD F 0

/-- Forbidden tail cells (row 0, columns `n-5..n-1`), given the end state `e` (columns
`n-10..n-6`) and the start columns. -/
def forbid (a₀ a₁ s₀ e : ℕ) : ℕ :=
  b2n (dig e 0 == 2 || a₀ == 1 || dig e 4 == 1) +
  2 * b2n (dig e 1 == 2 || a₁ == 1) +
  4 * b2n (dig e 2 == 2 || dig s₀ 0 == 1) +
  8 * b2n (dig e 3 == 2 || dig s₀ 1 == 1) +
  16 * b2n (dig e 4 == 2 || dig s₀ 2 == 1 || a₀ == 2)

/-- `1 +` the best weight of start block plus tail for the window `2k+5`. -/
def best2k5 (s₀ e : ℕ) : ℕ :=
  combos.foldl (fun acc x => if !x.2.2.1 && !x.2.2.2 && startOK x.1 x.2.1 s₀ then
    max acc (gU x.1 x.2.1 s₀ false false + tb (forbid x.1 x.2.1 s₀ e) + 1) else acc) 0

/-- Window check: every reachable end state stays within the target. -/
def chk (B V target : ℕ) : Bool :=
  (List.range 243).all fun e => eget V e == 0 || eget B e == 0 || eget B e + eget V e ≤ target + 2

/-- Periodicity `T^{20} ≤ T^{13} + 6` on one row (`V = T^{20}`, `W = T^{13}`). -/
def perOK (V W : ℕ) : Bool :=
  (List.range 243).all fun e => eget V e == 0 || (eget W e != 0 && eget V e ≤ eget W e + 6)

/-- Window `2w`, unweighted: `m = k - 2`, target `2⌊3(m+8)/7⌋`. -/
def mU : List ℕ := [4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 18, 19]
/-- Window `2w`, weighted (class `k ≡ 5`). -/
def mW : List ℕ := [10, 17]
/-- Window `2k+5` (class `k ≡ 3`): `m = k - 7`, target `⌊3(2m+19)/7⌋`. -/
def mC : List ℕ := [3, 10, 17]

def tU (m : ℕ) : ℕ := 2 * (3 * (m + 8) / 7)
def tC (m : ℕ) : ℕ := 3 * (2 * m + 19) / 7

def checkAt (BU BW BC m V : ℕ) : Bool :=
  (!(mU.contains m) || chk BU V (tU m)) && (!(mW.contains m) || chk BW V (tU m)) &&
    (!(mC.contains m) || chk BC V (tC m))

/-- Walk `m = m₀, m₀+1, …` with `V = T^m` row, checking windows and periodicity. -/
def scan (BU BW BC : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, m, V, W =>
    checkAt BU BW BC m V && (m != 20 || perOK V W) &&
      scan BU BW BC f (m + 1) (next V) (if m = 13 then V else W)

def checkStart (s₀ : ℕ) : Bool :=
  scan (pack (best2w gU s₀) 243) (pack (best2w gW s₀) 243) (pack (best2k5 s₀) 243) 21 0
    (256 ^ s₀) 0

end Conj38
