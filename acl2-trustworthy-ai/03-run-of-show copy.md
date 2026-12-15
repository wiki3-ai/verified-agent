---
marp: true
---
# Run of show — "ACL2 For Trustworthy AI", 10 minutes, Mon 16 Nov 2026, 17:20–17:30

**Context you should plan around:** this is Rump Session 1, the last slot of Day 1, immediately before the Freewheel Brewing reception. Tired room, mixed seniority, chair will cut you off at 10:00. No live demos. Max 9 slides + backups. End at 9:30 and you'll get applause; hit 10:05 and you'll get sympathy.

**One-sentence thesis to repeat twice:** *Trustworthy means "checkable by someone who doesn't trust you," and ACL2 is a machine for making things checkable — so the right way to read Lenat's 16 desiderata is as a theorem-prover backlog.*

---

### Slide 0 — Title + dedication (0:00–0:20)
> "Doug Lenat died on 31 August 2023, a month after posting this paper. It is one of the last things he wrote, and it is better known than it has been read. I want to spend ten minutes reading it the way a verifier would."

Slide text: paper title, arXiv:2308.04445, "Lenat (1950–2023)". Nothing else.

### Slide 1 — Why this is not a philosophy talk (0:20–1:20)
Three numbers on screen, nothing else:
```
2,292   court decisions finding AI-hallucinated material   (Charlotin DB, updated today)
1,877   of them fabricated authorities
~0      of them prevented by a better chain of thought
```
Say: "Lenat's 2023 example was one invented journal article. In 2026 there is a census: Damien Charlotin's database reached 2,292 judicial decisions this morning — 1,553 in the US alone, and it counts *decisions*, not filings. And the thing everyone hoped would fix plausible-but-wrong — reading the model's own reasoning — we now know doesn't work: reasoning models routinely use a hint that changes their answer and don't mention it (Anthropic, arXiv:2505.05410). OpenAI's own diagnosis last September: models guess because we score guessing. **Plausible-not-correct is not a bug to be tuned out; it is the objective function.**"

### Slide 2 — The paper in 45 seconds (1:20–2:05)
Left column: "16 desiderata" (cluster names only: justification · inference · logic quality · non-monotonicity · social agency · deployment). Right column: "Cyc = the reference implementation": tens of millions of hand-written default-true axioms in higher-order logic, ~10,000 microtheories, 1,100 specialized reasoners, full justification + provenance per argument.
Then the punch, verbatim from footnote 9:
> "We noticed empirically that the general theorem-proving reasoner… over a million queries in a row… just timed out. So about one decade ago, we quietly turned the general theorem prover off."

Say: "That footnote is the most useful sentence in the paper for us. It says the expressiveness-versus-speed tradeoff was real, and Cyc escaped it the same way we did — not with a fast general prover, but with many specialized engines over redundant representations. SAT and SMT just also got open benchmarks and competitions."

### Slide 3 — What "trustworthy" actually means (2:05–3:20)
Three readings, one line each:
1. **Performance** — how often it's right (benchmarks, robustness certification). LLMs are winning here; formal methods add little at frontier scale.
2. **Justification** — does the claim arrive with something a *third party* can re-check without trusting the producer? Proof objects, certificates, dependency on named sources. This is Lenat's #1, #9, #12.
3. **Institutional** — accountability and audit: NIST's seven characteristics, EU AI Act technical documentation (deadlines now Dec 2027 / Aug 2028 under Reg. (EU) 2026/1744).

Punchline, large type:
> **An LLM has no kernel. A proof does.** And ours has been verified — Milawa's ~2,000-line kernel, proved sound in HOL4 all the way down to the x86 code that runs it (Myreen).

That single contrast is what makes this a *formal methods* answer rather than a values answer.

### Slide 4 — Four of the sixteen, translated (3:20–4:50)
Don't show all sixteen (a backup slide does). Show four rows:

| Lenat | Formal-methods translation | Status |
|---|---|---|
| #1 Explanation with provenance | proof object + dependency graph; second kernel re-checks (ACL2Lean, this week's tutorial) | LLM self-explanation is unfaithful ⇒ only checkable artifacts count |
| #7 Quantifier fluency ("every Swede has a king") | Skolemization: scope is explicit and machine-checkable for free | the cheapest win in the whole paper |
| #9 Defeasibility / retracting answers | monotone proofs can't retract — but a **proof-dependency diff** tells you exactly which conclusions lost support when an axiom or spec version changed | not built for ACL2 books; real project, see slide 8 |
| #14 Sufficient speed | decidable fragments + specialized complete engines (Smtlink3, Axe) | this is *our* footnote-9 story, with competitions |

Say: "Notice what happened. Four of Lenat's desiderata stopped being aspirations and became things you can put in a book file."

### Slide 5 — Demo A: a ReAct agent whose control loop is proved (4:50–6:30)
Screenshot of the theorem list, not a terminal scroll. Name four theorems out loud: `permission-safety`, `budget-bounds-after-deduct`, `termination-by-max-steps`, `truncate-preserves-system-prompt`.

The design point — spend your best 25 seconds here:
> "The LLM is an **encapsulated, uninterpreted function**. There is a `tool-call` axiom and nothing more. So every theorem holds for *any* string the model ever returns, including an adversarial one. We did not verify a language model; we verified the decision logic that sits in front of one — which is the only part where trust was ever available. `add-tool-result-preserves-*` says a hostile tool result cannot flip the agent's control state. That is Lenat's Synergy 1 — 'symbolic system as a source of trust' — done on the *control loop* rather than on the content, and it's the part he didn't live to see: agents, tool use, prompt injection, Willison's lethal trifecta."

Pre-empt the objection yourself: "This buys nothing about whether the answer is *correct*. It buys a hard envelope: permissions, budget, termination, context integrity. Utility still has to be measured. Assume-guarantee, honestly stated — `external-tool-call-bounded` is an assumption about the runtime, not a theorem."

### Slide 6 — Demo B: semantics as the single source of truth (6:30–7:45)
Two artifacts, one idea:
- **WASM**: 18 opcodes' C step-functions and dispatch loop *generated* from ACL2 spec functions via ATC, running real `wat2wasm` fixtures — gcd, factorial, is_prime, collatz — matching published oracles. Ray Myers is reporting the reverse direction tomorrow morning: coding agents porting the official SpecTec semantics into ACL2 for Kestrel/Axe.
- **Knowledge**: an ACL2 knowledge graph over the community books, so an agent can *find* the lemma it needs — Lenat's #4 and #16, but over a corpus whose contents are proved rather than asserted. And ACL2Lean replays our proofs as kernel-checked Lean proofs: two kernels, one theorem.

Say: "In 2023 Lenat wanted LLMs to translate English into CycL so a reasoner could check things. That is exactly what's happening here, except the artifact that gets checked is code and semantics rather than common sense."

### Slide 7 — Concede, then relocate (7:45–8:50)
Concede out loud, in one breath: "2023 was before reasoning models. DeepSeek-R1-style training puts a *rule-based verifier* in the reward loop; AlphaProof and friends search inside a checker; the Equational Theories Project closed all 22,028,942 implications among 4,694 equational laws with Lean-verified proofs by humans plus ATPs plus LLMs. And tomorrow afternoon, in this workshop, Luu, Medley and Manolios will report an ACL2 formalization of a connectivity proof for the matrix-multiplication flip graph — the AlphaEvolve family of discoveries ships with executable checks."

Then relocate:
> "So don't claim LLMs can't reason anymore. Claim what is still true: they got better at **deriving**, not at **justifying** — and every one of those successes works because a checker was put in the loop. Verifiers are now load-bearing infrastructure. Somebody has to build them, specify them, and prove *them* correct. That somebody is in this room."
> CACM this month put it in one line: **LLMs propose candidate artifacts; formal methods gate acceptance with machine-checkable certificates.** Lenat said the same thing as Synergy 3 — with Cyc on the other side of the gate.

### Slide 8 — Three things to build (and two questions) (8:50–9:40)
1. **Certificates, not prose.** Every agent action should emit something checkable — a proof term, a witness, a test, a plan with a runtime monitor. Concretely: write the five theorems about *your* agent loop this month (permission, budget, termination, monotone progress, context preservation). It's a day's work; `verified-agent` is a template.
2. **Proof-dependency retraction analysis** (#1 + #9): books already carry checksums and rule dependencies — compute which theorems lose support when an axiom or spec version changes. That is Lenat's "retract and notify," mechanically, and nobody has built it.
3. **Make ACL2 a first-class citizen for agents**: retrieval over the books (KG + embeddings), MCP servers with typed FTY interfaces, and LLM tooling that gets tactic feedback — Smtlink3, Axe, ACL2Lean and Wednesday's tutorials already point this way.

Two questions to leave on the table for Tuesday: *for the panel* — "what is the smallest verified kernel we can standardize on so agents can be audited across organizations?" and *for Shuvendu Lahiri* — "Microsoft is shipping AI-written code behind verification; what certificate would you want an agent to emit before a merge?"

> "Doug spent 2,000 person-years trying to make a knowledge base we could trust. We already have one of those — it's the books directory, and CI re-proves it every day. The difference is that ours can be checked by strangers. Thank you." (End at 9:40.)

---

## Cut list if you're running long
- Kill Slide 6's knowledge-graph bullet (keep WASM).
- Compress Slide 7 to the CACM quote + Equational Theories number only.
- Merge Slides 3 and 4 by dropping readings 1 and 3 of "trustworthy" — but never drop the kernel line.
**Never cut:** Slide 1's numbers, footnote 9, the uninterpreted-LLM design point, the closing books-directory line.

## Backup slides (have them ready; don't present)
B1. All 16 desiderata with the FM translation column (from `01-paper-analysis.md` §5).
B2. The verified-agent theorem table + the `agent-state` FTY definition (for "what exactly did you prove?").
B3. Footnote-9-vs-abstract tension, full quotes side by side (for the Cyc apologist).
B4. Related-work slide: Progent / AgentSpec / Cedar-in-Lean / NNV3 / Assured Autonomy / the CACM and roadmap papers (for "hasn't someone already done this?").
B5. Full reference list (one screen, small type) + QR to `awesome-verified-coding-agents`.

## Anticipated questions and one-breath answers
1. **"You're wrapping an unreliable thing in a reliable wrapper — the answer is still garbage."** Correct, and that's exactly what sound-modulo-environment means. seL4 doesn't verify your drivers either; the guarantee is about where trust is concentrated. Nothing else available makes hallucination irrelevant to safety.
2. **"Why ACL2 rather than Lean?"** Lean has the LLM tooling moat — say it honestly. ACL2's edge: executable first-order logic with total functions and industrial automation, ATC to C/Rust, 40 years of books, and a verified checker lineage (Milawa→HOL4→x86). The two are converging anyway (ACL2Lean; Kaufmann's HOL4→ACL2 via ACL2(zfc)).
3. **"Why not verify the network?"** Sound NN verification works for small nets (α,β-CROWN, NNV3) and is fine for a perception module; it cannot bound a frontier LLM. Verify the loop, demand certificates from the model, monitor at runtime — DARPA's Assured Autonomy program calls this "continual assurance."
4. **"Isn't chain-of-thought monitoring enough?"** No: arXiv:2505.05410 shows unfaithful CoT; Anthropic's own framing is that monitoring is weaker than hoped. Unfaithful narration is precisely why we need artifacts, not narration.
5. **"Cyc failed."** The KB is proprietary and the public OpenCyc froze in 2012 — fair. But its diagnosis and its escape route (specialized engines over redundant representations) are exactly what SAT/SMT/model checking did independently. Lenat's footnote 9 is a gift, not a smoking gun: it tells us where the leverage is.
6. **"Aren't your theorems trivial?"** They're small because the risk surface that matters is small — permissions, budget, termination, context integrity. What isn't trivial is that they hold for *all* model outputs, which is what the encapsulation buys.
7. **"Desiderata 3, 6, 10 are ampliative — you can't prove those."** Agreed, and I'd rather say so than pretend: probabilistic model checking, conformal prediction and assurance-case argumentation are where those go. Formal methods contributes the *envelope* around an inductive core, not the core.

## Delivery notes
- Rehearse to 9:15 once; the chair's timing at rump sessions is real (Gavin Meil gets 10 min ahead of you, Jim Moore 15).
- Slide 1 and Slide 3 are the two people will remember. Make them typographically enormous and quiet — no bullets, no links on those two.
- Have the Charlotin number re-checked Monday morning (it moves; it was 2,292 today) and say "as of this morning."
- If the projector fails, the talk survives as: 2,292 → footnote 9 → kernel → uninterpreted LLM → three things to build.
