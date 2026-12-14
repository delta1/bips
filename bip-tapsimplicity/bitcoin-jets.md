# TapSimplicity Bitcoin jets

This document is a companion to [bip-tapsimplicity.md](../bip-tapsimplicity.md). It tabulates
the application-specific _Bitcoin jets_ included in that proposal: the jets that expose the
spending transaction and the Taproot spend to a Simplicity program.

This is a reference table for implementers. It is not the normative definition. The normative
semantics, Merkle roots, and implementations of these jets are defined by the [Simplicity
technical report][simplicity-tr] and the reference implementation; this table is generated from
[decodeBitcoinJets.inc][decode], [bitcoinJets.c][jets-c], and [primitiveJetNode.inc][nodes] at
commit `a5ce00c`.

## Conventions

- **code** is the jet's position in the Bitcoin jet table. At consensus a jet is encoded as a
  1-bit selector (`0` for core jets, `1` for Bitcoin jets) followed by a sequence of positive
  integers indexing the corresponding table, as described in the
  [Encoding](../bip-tapsimplicity.md#encoding) section of the BIP.
- **type** is the Simplicity type of the jet, `source ⊢ target`. `ONE` is the unit type,
  `TWO^n` is the type of `n`-bit words, `×` is the product type, and `S T` is the option type
  `1 + T`, used where a value may be absent (for example, an input index that is out of range
  returns the left, "none", alternative).
- **cost** is the jet's tabulated cost in milli weight units (mWU), as defined by the reference
  implementation. It replaces the cost of evaluating the equivalent Simplicity expression.

The jets are grouped as in the BIP's [Transaction
environment](../bip-tapsimplicity.md#transaction-environment) section.

## Aggregate hashes

Jets that commit to a hash over part of the transaction or its environment.

| code  | jet                       | type                              | cost (mWU) |
| :---- | :------------------------ | :-------------------------------- | ---------: |
| 1.1   | `sig_all_hash`            | `ONE ⊢ TWO^256`                   |        120 |
| 1.2   | `tx_hash`                 | `ONE ⊢ TWO^256`                   |        119 |
| 1.3   | `tap_env_hash`            | `ONE ⊢ TWO^256`                   |        120 |
| 1.4   | `outputs_hash`            | `ONE ⊢ TWO^256`                   |        117 |
| 1.5   | `inputs_hash`             | `ONE ⊢ TWO^256`                   |        122 |
| 1.6   | `input_utxos_hash`        | `ONE ⊢ TWO^256`                   |        122 |
| 1.7   | `output_hash`             | `TWO^32 ⊢ S TWO^256`              |        822 |
| 1.8   | `output_values_hash`      | `ONE ⊢ TWO^256`                   |        119 |
| 1.9   | `output_scripts_hash`     | `ONE ⊢ TWO^256`                   |        123 |
| 1.10  | `input_hash`              | `TWO^32 ⊢ S TWO^256`              |        832 |
| 1.11  | `input_outpoints_hash`    | `ONE ⊢ TWO^256`                   |        126 |
| 1.12  | `input_sequences_hash`    | `ONE ⊢ TWO^256`                   |        125 |
| 1.13  | `input_annexes_hash`      | `ONE ⊢ TWO^256`                   |        124 |
| 1.14  | `input_script_sigs_hash`  | `ONE ⊢ TWO^256`                   |        127 |
| 1.15  | `input_utxo_hash`         | `TWO^32 ⊢ S TWO^256`              |        824 |
| 1.16  | `input_values_hash`       | `ONE ⊢ TWO^256`                   |        126 |
| 1.17  | `input_scripts_hash`      | `ONE ⊢ TWO^256`                   |        129 |
| 1.18  | `tapleaf_hash`            | `ONE ⊢ TWO^256`                   |        116 |
| 1.19  | `tappath_hash`            | `ONE ⊢ TWO^256`                   |        123 |
| 1.20  | `outpoint_hash`           | `CTX8 × TWO^256 × TWO^32 ⊢ CTX8`  |      1,788 |
| 1.21  | `annex_hash`              | `CTX8 × S TWO^256 ⊢ CTX8`         |      1,491 |
| 1.22  | `build_tapleaf_simplicity`| `TWO^256 ⊢ TWO^256`               |      1,927 |
| 1.23  | `build_tapbranch`         | `TWO^256 × TWO^256 ⊢ TWO^256`     |      2,554 |
| 1.24  | `build_taptweak`          | `PUBKEY × TWO^256 ⊢ PUBKEY`       |     77,780 |

## Time locks

Lock-time assertions (`check_lock_*`), and the raw lock-time values. Each `check_lock_*(x)`
checks unsigned `x ≤ tx_lock_*()` (so `nSequence == 0xffffffff` accepts `0`, unlike BIP-65 and
BIP-112, which both reject it). `tx_lock_distance` and `tx_lock_duration` inspect the current
input's sequence number (per the C and Haskell reference implementation, rather than the
technical report's max-over-inputs rule).

| code  | jet                    | type                | cost (mWU) |
| :---- | :--------------------- | :------------------ | ---------: |
| 2.1   | `check_lock_height`    | `TWO^32 ⊢ ONE`      |        108 |
| 2.2   | `check_lock_time`      | `TWO^32 ⊢ ONE`      |        123 |
| 2.3   | `check_lock_distance`  | `TWO^16 ⊢ ONE`      |         84 |
| 2.4   | `check_lock_duration`  | `TWO^16 ⊢ ONE`      |         78 |
| 2.5   | `tx_lock_height`       | `ONE ⊢ TWO^32`      |         72 |
| 2.6   | `tx_lock_time`         | `ONE ⊢ TWO^32`      |         72 |
| 2.7   | `tx_lock_distance`     | `ONE ⊢ TWO^16`      |         72 |
| 2.8   | `tx_lock_duration`     | `ONE ⊢ TWO^16`      |         66 |
| 2.9   | `tx_is_final`          | `ONE ⊢ TWO`         |         62 |

## Transaction and Taproot data

Jets that expose individual fields of the spending transaction and of the Taproot spend.

| code  | jet                       | type                                  | cost (mWU) |
| :---- | :------------------------ | :------------------------------------ | ---------: |
| 3.1   | `script_cmr`              | `ONE ⊢ TWO^256`                       |        122 |
| 3.2   | `internal_key`            | `ONE ⊢ TWO^256`                       |        124 |
| 3.3   | `current_index`           | `ONE ⊢ TWO^32`                        |         66 |
| 3.4   | `num_inputs`              | `ONE ⊢ TWO^32`                        |         74 |
| 3.5   | `num_outputs`             | `ONE ⊢ TWO^32`                        |         68 |
| 3.6   | `lock_time`               | `ONE ⊢ TWO^32`                        |         66 |
| 3.7   | `fee`                     | `ONE ⊢ TWO^64`                        |         65 |
| 3.8   | `output_value`            | `TWO^32 ⊢ S TWO^64`                   |         82 |
| 3.9   | `output_script_hash`      | `TWO^32 ⊢ S TWO^256`                  |        135 |
| 3.10  | `total_output_value`      | `ONE ⊢ TWO^64`                        |         71 |
| 3.11  | `current_prev_outpoint`   | `ONE ⊢ TWO^256 × TWO^32`              |        130 |
| 3.12  | `current_value`           | `ONE ⊢ TWO^64`                        |         85 |
| 3.13  | `current_script_hash`     | `ONE ⊢ TWO^256`                       |        127 |
| 3.14  | `current_sequence`        | `ONE ⊢ TWO^32`                        |         66 |
| 3.15  | `current_annex_hash`      | `ONE ⊢ S TWO^256`                     |         74 |
| 3.16  | `current_script_sig_hash` | `ONE ⊢ TWO^256`                       |        126 |
| 3.17  | `input_prev_outpoint`     | `TWO^32 ⊢ S (TWO^256 × TWO^32)`       |        140 |
| 3.18  | `input_value`             | `TWO^32 ⊢ S TWO^64`                   |         81 |
| 3.19  | `input_script_hash`       | `TWO^32 ⊢ S TWO^256`                  |        143 |
| 3.20  | `input_sequence`          | `TWO^32 ⊢ S TWO^32`                   |         78 |
| 3.21  | `input_annex_hash`        | `TWO^32 ⊢ S (S TWO^256)`              |         77 |
| 3.22  | `input_script_sig_hash`   | `TWO^32 ⊢ S TWO^256`                  |        137 |
| 3.23  | `total_input_value`       | `ONE ⊢ TWO^64`                        |         69 |
| 3.24  | `tapleaf_version`         | `ONE ⊢ TWO^8`                         |         66 |
| 3.25  | `tappath`                 | `TWO^8 ⊢ S TWO^256`                   |         76 |
| 3.26  | `version`                 | `ONE ⊢ TWO^32`                        |         78 |
| 3.27  | `transaction_id`          | `ONE ⊢ TWO^256`                       |        122 |

## Notes

- `S T` (the option type `1 + T`) is used for indexed lookups that may be out of range and for
  fields that may be absent. `input_annex_hash` returns `S (S TWO^256)` because both the validity
  of the index and the presence of the annex are optional, whereas `current_annex_hash` returns
  `S TWO^256` (annex presence only).
- `CTX8` is an opaque SHA-256 midstate ("context") type, used by `outpoint_hash` and
  `annex_hash` to build a hash incrementally.
- `PUBKEY` is the type of a 256-bit x-only secp256k1 public key.
- `sig_all_hash` is `SHA256(tx_hash ‖ tap_env_hash ‖ BE32(current_index))`, committing to the
  transaction version, lock time, inputs (outpoints, sequences, and `0x50`-stripped annex hashes),
  outputs, spent UTXOs, the current input's Taproot environment, and which input is being spent,
  while excluding `scriptSig`s and other witness data.
- The `build_tapleaf_simplicity`, `build_tapbranch`, and `build_taptweak` constructors let a
  program recompute Taproot commitments, which is required for covenant-style constructions.

[simplicity-tr]: https://github.com/BlockstreamResearch/simplicity/blob/8adafc9b55d694111c99fa11f90c7e48376ed1e5/Simplicity-TR.pdf
[decode]: https://github.com/BlockstreamResearch/simplicity/blob/a5ce00ccc542cba5afe8aaaa1d898280925646eb/C/bitcoin/decodeBitcoinJets.inc
[jets-c]: https://github.com/BlockstreamResearch/simplicity/blob/a5ce00ccc542cba5afe8aaaa1d898280925646eb/C/bitcoin/bitcoinJets.c
[nodes]: https://github.com/BlockstreamResearch/simplicity/blob/a5ce00ccc542cba5afe8aaaa1d898280925646eb/C/bitcoin/primitiveJetNode.inc
