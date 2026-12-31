# Imported proof of metabelian hyperfiniteness

[Metabelian.lean](FiniteDeadlines/Metabelian.lean) incorporates the accepted solution of [Prove2Me, Theorem 1.1](https://prove2.me/missions/Countable_Metabelian_group_actions_and_hyperfinite_equivalence_relations) and its two relation definitions. The [Formalpedia license](https://github.com/prove2me/formalpedia#license) is Apache 2.0. A [copy of the license](LICENSE-P2M) accompanies this port. The author handles and submission URLs in the three upstream headers are retained.

| Upstream file | Credit in export | Original SHA-256 |
| --- | --- | --- |
| [Accepted proof](https://raw.githubusercontent.com/prove2me/formalpedia/main/envs/0df444a/Solutions/hex_c7/hex_8c/Sol_MetabelianHyperfinite_metabelianOrbit_hyperfinite.lean) | @username, 11 December 2026 | `48041b583dce55346abdc94024afdd0e68d4d913c0ff97afac61df5e7e006bed` |
| [Borel relation](https://raw.githubusercontent.com/prove2me/formalpedia/main/envs/0df444a/Definitions/hex_81/hex_fb/Def_HellmanLevy_CBER_IsBorelRel.lean) | @Iris Ye, 30 October 2026 | `26a45f1ca29e09b5035a2dbccd01ad152519fe676869748452bfc3a6562c87fb` |
| [Hyperfiniteness](https://raw.githubusercontent.com/prove2me/formalpedia/main/envs/0df444a/Definitions/hex_d4/hex_f8/Def_HellmanLevy_CBER_IsHyperfinite.lean) | @Iris Ye, 30 October 2026 | `321f728666143c65c63567922296d17f73876700bfb47da401ff2320509c9491` |

OpenAI Codex adapted the public Lean 4.33.1 source for Lean and Mathlib 4.37.1 on 30 December 2026. The intermediate local port had SHA-256 `81a64b027c8ffc1cd598dde5c3de7be8a26ed973f7082e08c42a1e7aa437fdd1`. The current file uses focused imports throughout, combines the three sources, updates changed APIs for groups and measurability, and removes deprecated names, unused hypotheses and redundant tactics. The original elaboration limits are retained. The source proof and both definitions are checked as part of the root. The application to both groups in [Exhaustions](FiniteDeadlines/Exhaustions.lean) uses the increasing union of Borel relations with finite classes on the whole space.
