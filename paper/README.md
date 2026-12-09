# Paper 5: Conjecture 38 of Carraher et al., {1, k, k+5} (draft 2, 2026-12-08)

## Draft 2 changes (these win over the draft 1 notes below)
- All seven classes proved. New Proposition (weighted window) for k ≡ 5: |A∩[x+5,x+2w)| + |A∩[x+w,x+w+5)| ≤ 2⌊3w/7⌋, from note 212:31 (agent), independent transfer 212:77-79, monitor-1720 DP spot check, and our Lean-checked transfer. Lemma 8 now has a weighted form.
- Old Section 4 (first-return lemma, Claim on k ≤ 338) replaced by: why the plain window fails (solver values, unchanged), the weighted window, and one paragraph on the earlier (superseded) evidence.
- New unnumbered section "Machine-checked proof" (prose only) describing `../lean/`.
- Prior work: cites the unrefereed GitHub proofs of μ = κ for all 3-sets, Davis & GPT-6.2 Astra (1337isnot1337/solved-conjectures, first commit 2026-11-19) and Agudelo (Daice-labs/DL-Math, 2026-11-25), as reported in `../../../reports/monitor-2026-12-08-1805.md`; not checked or built by us. Our proof framed as new and independent (does not use κ).
- 9 pages.


Files: `paper.tex`, `paper.pdf` (8 pages). Code: `../code/` (all written for this paper).

## Source of each result
| Paper | Source |
|---|---|
| Conjecture 38, exact statement | `../../data/carraher2014_ar5iv.html` (Conjecture 38); `../../data/carraher2014.txt:2673` |
| Exclusions k = 7, 12 (table values 3/8, 5/13) | `../../data/carraher_table.pkl`, keys (6,5), (11,5) |
| Theorem 2, short form ⌊3w/7⌋/w | 206:128–130 |
| Theorem 3, rotations | 206:106–121 (table of a, M, C; 49-class proof in `../../code/conj38_rotproof.py`) |
| Proposition 10, 7-cycles, k ≡ 1 | 206:125, 206:140 |
| Proposition 11, window values | 206:240–258 (agent's ladder, `../../code/conj38_ladder*.{py,out}`) |
| Remark after Prop. 11, covers | 206:182–213 |
| Claim 6, k ≡ 5 to 338 | 206:74–93, 206:123–124; `../../code/conj_33_38.out` (k ≤ 67), `conj38_index_test.out` (60–70), `conj38_index.out` (71–338) |
| Section 4.3, fixed windows fail | 206:153–162, 206:226–230 |
| Remark 5.1, short odd cycles | 206:148–151 (claim), corrected per `../../reports/monitor-2026-12-08-1500.md` |
| Remark 5.2, Conjecture 39 | 206:262–292; `../../reports/monitor-2026-12-08-1545.md` item 6 |
| Remark 5.3, prior work | 206:95–104, 206:293–296, 209:121–126 |

## Added in the write-up (`[ed]` in the source)
1. **A uniform proof of the lower bound** (Section 2). For k ≢ 3: the rotation b = p = ⌊3w/7⌋ mod w works iff w ≥ 5t, t = 3w − 7p; this fails for k ≥ 6 exactly at k = 7, 12. For k ≡ 3: explicit division identities with w′ = 14j + 11, b = 6j + 5, p = 6j + 4. This replaces the notes' 49-class verification (which we also checked, see below).
2. **Proof of the short form** (Theorem 2), by cases.
3. **The 7-cycle argument written out** (Proposition 10), including the boundary count.
4. **Our own transfer computation** (`../code/transfer.py`): 243 column states (each column ∅/top/bottom), periodicity T^20 = T^13 + 6 in the max-plus semiring, window formulas with explicit start/end conditions. Written from scratch, not from the agent's `conj38_ladder.py`.
5. **The 5-cycle at k = 10** and the proof that the shortest odd cycle has length 7 for k ≥ 26 (computation for 11 ≤ k ≤ 25).

## Checks by us (the audit asked for in the brief)
- **Lower bound.** `lower.py`: the agent's table rotations and our short-form rotations, exact arithmetic, every 6 ≤ k ≤ 20000: fail exactly at k = 7, 12. Direct D-freeness and density on [0, 3M) for k ≤ 200 and seven k near 1000. The w ≥ 5t criterion matches direct computation for every k ≢ 3 in that range. gcd(6j+5, 14j+11) = 1 checked and proved.
- **Upper bound, k ≡ 0, 2, 3, 4, 6 (and 1).** Our transfer gives f(2w) = 2⌊3w/7⌋ for k ≡ 0, 1, 2, 4, 6 and f(2k+5) = ⌊3(2k+5)/7⌋ for k ≡ 3, at every k from 7 to 34 (`transfer.out`), and the periodicity holds from m = 13, so the statements hold for all k. `brute.py` (exact DP over positions) agrees for 6 ≤ k ≤ 26 on both windows. Our values also agree with the agent's `conj38_ladder_2w.out` and `conj38_ladder_c3.out` where both exist.
- **k ≡ 1 by hand:** the 7-cycle argument, re-derived.
- **Locality argument for the covers (k ≡ 1, 3, 4, 6):** read but **not re-derived or rerun**. The paper does not rely on it; the transfer covers these classes.
- **k ≡ 5:** our own index-model encoding (`k5class.py`, all pairs, x_{n+1} ≥ x_n + 2, no other constants) certifies the conjectured upper bound at every k ≡ 5 from 19 to 243 (`../code/k5class.out`); 250–338 rest on the agent's runs only. No certificates anywhere.
- **Short odd cycles:** `oddcycle.py`, 6 ≤ k ≤ 2000: shortest odd cycle 7 except k = 7, 10 (length 5).
- **Conjecture 39:** only the rotation at k = 50 was checked (residues 25, 32, 33 mod 58). The eight-class upper bounds and the k ≡ 5 (mod 9) failure are the notes' claims, not re-derived.

## Not verified
- The cover proofs and their locality argument (206:196).
- The window-growth data for k ≡ 5 for k ≥ 40 (solver runs in the notes). The values at k = 19, 26, 33 were recomputed on 2026-12-09 by `../code/check_windows.c` (exact DP over positions, written from the definition of f_k; output in `../code/check_windows.out`): smallest certifying odd window 7w at k = 19 (draft 2 said 9w, from the notes; corrected), 9w at k = 26, 11w at k = 33. The same run reproduces f_k(2w) of Proposition 11 and f_k(2k+5) for every 6 ≤ k ≤ 25. k ≥ 40 needs over 10⁹ states and was not attempted.
- Any statement about Conjecture 39 beyond the k = 50 rotation.
- Prior work: Haralambis (1977) was not read; the Liu–Robinson content is from a fetched summary quoted in note 206. The literature search was not exhaustive.

## Before submission
1. Run a certified check for k ≡ 5 at least on a sample (DRAT via a SAT encoding), or state the range as computational only (as now).
2. Read Haralambis 1977 and the journal version of Carraher et al.
3. Authorship: Claude as sole author, as instructed; most journals require a human author.
