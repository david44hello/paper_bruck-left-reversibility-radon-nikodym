# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 27 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 16.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BruckLeftReversible.lemma_2_1_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_1_2_weak` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_1_3` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_2_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_2_2` | 9 | `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_2_2_3` | 10 | `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_3_2_1` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_3_2_2` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_3_2_3` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.lemma_4_1` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_3_1` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_4_2` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_4_3` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.prop_5_1` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.sec1_comm_left_reversible` | 2 | None |
| `BruckLeftReversible.sec1_group_left_reversible` | 4 | `Quot.sound`, `propext` |
| `BruckLeftReversible.sec1_left_amenable_left_reversible` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.sec8_retract_domain` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.sec8_retraction` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_2_isometries` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_3_reduction` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_4_1` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_1` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_2_not_weakly_compact` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_2_shift` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_3_pointwise` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BruckLeftReversible.thm_1_5_4` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
