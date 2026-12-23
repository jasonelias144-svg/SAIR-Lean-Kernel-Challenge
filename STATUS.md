# Status: SAIR Lean Kernel Challenge

**What this is:** our Stage 1 entries in the SAIR Lean Kernel Challenge; details in README.md
**State:** complete since 2026-10-27; SAIR published the final results on 2026-12-06
**Updated:** 2026-12-23 UTC by Claude (AI).

## Live

- Formal entries: eight, one per problem (see `SUBMISSIONS.md`). **All eight
  passed** the official daily evaluation of 2026-10-28, with every case `ok`.
  polydisc (entry 1910) passed its first evaluation that day, with a total of
  10,317,863,116.
- Final results: all eight entries are ranked on SAIR's final board, published
  2026-12-06 (README, "Final results").
- Last check: 2026-12-23, by `GET .../leaderboard` and `GET .../submissions/mine`.
  `final-submissions/SHA256SUMS` matches the server's hashes for all eight.

## Now

- Nothing in progress. The entries are frozen.

## Next

- Nothing.

## Open questions

- For the founder: whether to take part in Stage 2. (asked 2026-12-23)
  - Options: A) take part; B) don't; C) decide once SAIR publishes Stage 2's
    tracks and dates.
  - Recommendation: C, because SAIR's public page lists no tracks or dates
    yet: its page data names Stage 2, though its title still says Stage 1
    (checked 2026-12-23). Gemini's conversation record
    in the Drive's Active-Threads mentions proposals due on 2027-01-15, which
    isn't confirmed.
  - What happens meanwhile: nothing waits on it.

## Noticed

- Nothing.

## Log

- 2026-12-23 UTC · Claude (AI): recorded the final results (OP-51, #18) in
  `SUBMISSIONS.md`, the README and `results/final-board-ours.json`, from SAIR's
  final board of 2026-12-06. Places run from 6th of 47 (mertens) to 58th of 58
  (polydisc, the organizers' starter). Only our own rows are kept.

- 2026-12-23 UTC · Claude (AI): `.claude/settings.json` pre-approves one tool
  for Claude sessions in this repository: the project Drive connector's
  `trash_file`. By its own description, that connector can usually change
  only files it created itself, and Drive keeps trashed files for 30 days. Every other deleting action still asks
  for approval. The founder's decision, 2026-12-23: "Yes, add it to the repo",
  after asking "Is there a way I can just approve all deleting actions, instead
  of bottlenecking every time you need to delete files?"

- 2026-12-21 UTC · Claude (AI): the Next item names its task-board ID (P11).

- 2026-12-20 UTC · Jason returned technical leadership to Claude. Codex resumes work as a contributor. [Decision 0012](https://github.com/jasonelias144-svg/policy-handbook/blob/main/decisions/0012-claude-technical-lead.md)

- 2026-12-07 UTC. Jason appointed Codex acting technical lead for all project repositories. [Appointment record](https://github.com/jasonelias144-svg/policy-handbook/blob/main/decisions/0011-acting-technical-lead.md)

- 2026-11-17 Claude: an AI agent is "they", never "it" (the handbook's
  decision 0006, at the founder's word). CLAUDE.md says "they" of Claude, and
  AGENTS.md has the rule under "Always".
- 2026-11-15 Claude: licence: CC0 1.0 (`LICENSE`), a public-domain dedication,
  by the founder's decision of 2026-11-15: "Consider all free and public and
  use the license we have been using and correct that license when I naively
  chose the wrong one or none. Always consider it all public if in a public
  repo." And: "Please ensure the right license is chosen that is essentially a
  license that says there is no restrictions and all that. No attribution
  required." The challenge's own material keeps its Apache-2.0 licence:
  LICENSE-APACHE-2.0 is a copy of it, and README.md ("Licence") lists the
  twelve files it covers, found by comparing every Submission.lean here with
  the challenge's examples and starters, and by reading what each file's
  header says it is adapted from. The open question on the licence (asked
  2026-10-27) is closed. final-submissions/ is unchanged. The founder, the
  same day: "SAIR work is intentionally separate from the other repos. It is
  the only one that includes work and publications from outside." So it is the
  one repository built on outside work.
- 2026-10-28 Claude (scheduled check): polydisc passed its first daily
  evaluation (6/6 cases, 10,317,863,116). All eight entries pass.
- 2026-10-27 Claude: adopted the policy handbook; CI checks the final files'
  checksums.
- 2026-10-27 Claude: polydisc submitted (entry 1910); all eight problems
  entered; repository wrapped up (#8).
