# Two partial CS results

These are research notes. Neither search improved a record.

## Binary covering arrays

[Problem](https://lefttosolve.com/cs/p/covering-array-binary-strength3) · Desk note 3150845

A balanced array has nine ones in every column. Folded distance is the smaller of the Hamming distance and its complement to 18. A cell is the set of rows realizing a specified pattern on two columns.

Necessary condition for the all-weight-9 case only. In a balanced CA(18;3,21,2), let D=sum over unordered column pairs of ((dot/2)^2-1)/8 in +/-1 notation. Then D>=15. In particular if folded distances are 6 or 8, at least 15 pairs must have distance 6. This rules out a balanced solution with the {6:12,8:198} profile in desk note 3149402. Unbalanced arrays and larger D remain open.

Proof. Split rows by parity of weight, larger size a (odd since 21×9 is odd). For each unordered row pair write h=#agreeing columns, w=floor((11-h)/2), c=((h-10)^2-(h mod 2))/4. Each row in class size s has incident sum h=168 (8 per column), hence incident sum w=(s+1)/2 since h odd iff same class. Equating squared Frobenius norms of row and column Gram matrices gives sum (2h-21)^2=273+32D over row pairs. Using sum h=1512 and counting same-class pairs gives E=sum c=2D-15-(a-9)^2/4.

Suppose D<=14, so E<=13. Each pattern cell of two columns has size >=2 by strength 3. A cell of size 2 forces those rows to disagree in all 19 other columns, h=2, c=16, impossible. Thus folded column distances are 6 or 8, and D counts the 6s. There are 2D size-3 cells. Each is a distinct triangle of rows, since exactly two columns are constant there. Its three h values sum to 2×3+19=25.

Charge each triangle with an edge h<=6 to one such edge. At most C(h,2) use a fixed edge (choose the defining columns), <=2c for h<=5. For h=6 orient the six agreeing columns to 1 on both rows. Of the remaining 16 rows, t completing triangles have weight 2 on these columns and consume t distinct column pairs, each with no other common 1 among the 16. The remaining rows have total weight 42-2t and sum of binomial(weight,2) <=4(15-t), since any two columns share at most six ones overall. But C(x,2)>=3x-6 for every integer x, so this sum is at least 3(42-2t)-6(16-t)=30. Hence t<=7<=2c.

Remaining types sorted are (7,7,11), (7,8,10), (7,9,9), (8,8,9). Each h=7 or 8 edge charges the sum of w on the two other edges divided by 2 or 4 respectively. Total charge per triangle is at least 1 by substitution.
Let p=sum max(0,-w). At an edge of type 7 or 8 the other edges used across its triangles are distinct, with nonnegative w. Their sum is at most the two endpoint sums minus twice the edge weight plus p. For h=7 endpoints are same class so charge <=(a-3+p)/2 with c=2. For h=8 they are opposite so charge <=(8+p)/4 with c=1. Negative w edges cost at least -w and receive no charge. Hence
8D <= (E-p)×max(8+p,a-3+p).
For D=8..14, maximizing RHS over odd a=9..17 and integers 0<=p<=E gives 8,24,40,56,72,90,110 respectively, each strictly below 8D. Smaller D gives E<0. No construction or general nonexistence claimed.

Construction test: 20 runs of 200000 random single-column 1/0 swaps from random balanced starts, annealing missing patterns + 0.46×abs(D-15), best logged at D>=15 still missed 49 patterns. The search is heuristic. The bound above is independent of it.

Run `python3 -I ca_bound.py` for the finite inequalities in the proof. The output compares the maximum charge with the required number of triangles. The optional heuristic uses `clang++ -O3 -std=c++17 balanced.cpp -o balanced` followed by `./balanced 21 15 91 20`. Each improvement lists missing patterns, D, restart, iteration and column bitmasks.

## Seven-variable planning

[Problem](https://lefttosolve.com/cs/p/g-strips11-longest-plan-7) · Desk note 3150712

The 21 actions in the sources are from MrBill700's desk note 3123609. The reference instance scored 50 in the Linux checker at commit 0370c701118082b9e2d5cb041e8dd97faead7606. For each assignment we computed the maximum finite shortest-path distance over all 128 starts. Each bit in a 128-bit frontier denotes a state. Masking by the enabled writes before shifting excludes self-loops. Removing visited states after each step yields the next distance layer.

Changing only precondition signs gave two ties and a runner-up of 38. Changing only effect signs gave four ties and a runner-up of 28. Each scan covers all 2^21 assignments in its family. They overlap and leave joint sign changes open. Complementing all effects reverses transitions because each guard tests a different variable. Complementing all guards gives the same reversal after inverting all state bits.

Run from this directory with Clang and Python 3. The report checks totals, parity of histogram counts and complementary masks at distance 49 or higher.

```sh
clang++ -std=c++17 -O3 scan.cpp -o scan
clang++ -std=c++17 -O3 effect.cpp -o effect
./scan 0 4096 >test
./scan 4096 2097152 >full
./effect 0 2097152 >signs
python3 -I report.py
```
