# Checks for Low-rank recovery with required coverage from column and entry queries

Run in this folder with Python 3.12 and NumPy 2.2.6. Use an environment in which the packages are visible to isolated Python. Each script can also be run separately. Keep assertions enabled.

    python -B run.py
    python -I -B two-lines.py

The first command runs the full local suite in a temporary copy and prints the results. The second runs the focused check described next. [Recorded output](results.txt) gives a reference run. Floating-point diagnostics, numerical search counts and formatting can vary by platform.

The two-line check covers all 1,098 labeled residual graphs of orders two through five. It compares 234,228 partitions with the two-class payoffs, checks both star formulas, verifies small unicyclic and disconnected cases and runs the one-column partition recurrence through 180 residual vertices. The mixture and the real asymptotic are proved in the manuscript.

Theorem 14 is tested with exact integer and rational arithmetic. The checks enumerate line partitions and entry budgets up to order 24, test every internal edge pattern in specified small block designs, and check bounds through order 150. The two-column examples use both the star and the extra unit of loss.

The coverage check enumerates all orders under the specified signed adversary through order five, giving 8,834 states. It checks the kernel class-size extremum through order 20 and compares the two endpoint formula with the full maximization for both fields through order 130.

These examples test patterns, tree fibers, sign and phase counts, dimension calculations, finite change points and a two-dimensional construction. The dimension tests on sampled matrices use floating-point arithmetic. They give no proof for exceptional configurations.

A passing run checks the stated examples. The general results rely on the arguments in the paper.

In a full repository checkout run **python -I -B -S check-calculator.py** from the top level to verify the 1,352 designs embedded in sparse.html. The standalone checks archive works without those files.

## Dense real designs

The dense-real check exhausts the weighted triple optimization at orders 6 and 7, computes all induced-set losses on example designs through residual order 15 and checks the finite range in Theorem 15 with exact fractions. The four-vertex inequality and small column thresholds are checked separately. The limits use the written arguments in Section 5.4.

    python -I -B dense-real.py

## Additional checks

[near-cuts.py](near-cuts.py)

Enumerates four- and five-vertex graphs for the local obstruction and tests the neighborhood-cut edit count.

[five-vertex.py](five-vertex.py)

Checks every labeled graph of order five, averages the signed correction over all graphs of order six and tests the polynomial comparisons at rational densities. The Lean proof covers arbitrary finite graphs on at least five vertices for the distinct-sample estimate and weighted graphs for the independent large-test estimate. The limiting optimum and stability use the written argument.

## [all-budgets.py](all-budgets.py)

For Theorem 16 the program compares the stopping rule to a direct scan through size 31 on rational profiles, including ties. It checks the column-avoidance identity and enumerates all 32,768 labeled graphs on six positions for the four-set argument. For residual orders two through six it checks every graph at each cut budget on the same split as the proposed cut, for a small range of column counts. These small cases illustrate the new theorem for all admissible orders. The separate finite_cut.py checks the finite certificates used in its proof.

## [check_cut_threshold.py](check_cut_threshold.py)

Checks the large-order estimates at the sufficient threshold of 32,768 as a separate arithmetic test. The finite cut result and adjacent bracket apply at every admissible order using the certificates in [finite_cut.py](finite_cut.py) and written estimates.

## [joint-service.py](joint-service.py)

For five equal diagonal weights and target rank two, test three budgets on signed partitions and a rational Gram matrix. Check all ten single-pair losses and all 1,024 zero masks. The general argument is in Section 4.

## [odd-cycle.py](odd-cycle.py)

For Proposition 10, compare odd cycles and two-colorings on all 33,864 labeled graphs of orders three through six. Check signed examples, phase recovery and rejection on higher-rank inputs. Test every first mismatch position on triangle-free examples up to order 23.

## [finite_cut.py](finite_cut.py)

Checks the six-vertex certificates for splits four and five, the pair and triple comparisons at small orders, and the location bound for the adjacent bracket. The large-split argument uses analytic estimates for sampling distinct vertices.

## [A sharp interval under correct issuance](window.py)

Check the combinatorics of observing whole columns followed by entries at all orders from two through seven. Test the joint-service clique, the exact inverse cost formula and the conditional probability bound for two different nonzero pairs. The same program accompanies the two statements. It does not establish the trace-norm or measurability arguments.
