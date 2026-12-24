# Kernel axiom audit

Lean reported dependencies for 48 distinct declarations in 48 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BruckLeftReversible.HasRNP.isDentable` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.cor_1_6` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.exists_curve_of_switchTree` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.exists_equiv_dual_of_unconditional` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.exists_switchTree_of_minimal` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.hasRNP_of_isDentable` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.hasRNP_of_separable_dual` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_1_1` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_1_2_weak` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_1_3` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_2_1` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_2_2` | 26 | `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_2_3` | 27 | `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_3_2_1` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_3_2_2` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_3_2_3` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_4_1` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_3_1` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_4_2` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_4_3` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_5_1` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_B_1` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.sec1_comm_left_reversible` | 19 | None |
| `BruckLeftReversible.sec1_conditions` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.sec1_group_left_reversible` | 21 | `Quot.sound`, `propext` |
| `BruckLeftReversible.sec1_left_amenable_left_reversible` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.sec7_nowhere` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.sec8_retract_domain` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.sec8_retraction` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.single_map_fix` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_1_reflexive` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_2_isometries` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_3` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_3_reduction` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_4_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_4_2` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_4_2_examples` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_2_not_weakly_compact` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_2_shift` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_3_pointwise` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_4` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_7_3` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_7_3_abstract` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
