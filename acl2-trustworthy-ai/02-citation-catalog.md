# Citable resources for "ACL2 For Trustworthy AI" — annotated, current to 12 Nov 2026

Legend: ★★★ cite this and you'll be glad · ★★ useful · ★ background/optional · ⚠ verify before quoting.

---

## A. The paper and its lineage

| Item | Cite as | Why / when to use |
|---|---|---|
| ★★★ **The paper itself** | D. Lenat & G. Marcus, *Getting from Generative AI to Trustworthy AI: What LLMs might learn from Cyc*, arXiv:2308.04445, 31 Jul 2023 | Your subject. Link is already in your posted abstract |
| ★★★ **Lenat's death** | D. Lenat (13 Sep 1950 – **31 Aug 2023**), founder/CEO Cycorp — one month after the paper posted | One-line dedication slide. Do not editorialize further; the room knows |
| ★★ Lenat & Guha, *Building Large Knowledge-Based Systems*, McGraw-Hill 1990 | The original EL/HL and "epistemology vs heuristics" separation — the idea your talk inherits |
| ★★ Lenat, Prakash & Shepherd, "CYC: Using common sense knowledge to overcome brittleness and knowledge acquisition bottlenecks," *AI Magazine* 6(4), 1986 | Where "brittle" entered the vocabulary |
| ★★ Lenat, "The Rise and Stagnation of Expert Systems," *AI Magazine* 16(1), 1995 | Lenat on his own field's failure mode: the knowledge-acquisition bottleneck. Powerful because self-critical — use when explaining why hand-curated KBs stalled |
| ★★ Davis & Marcus, "Commonsense reasoning and commonsense knowledge in AI," *CACM* 58(9):92–103, 2015 | The System-1/System-2 framing's technical source |
| ★ Davis (ed.), *Commonsense Knowledge Representation and Reasoning*, Cambridge UP, 2020 | If someone challenges you on the state of the art in KR |
| ★ Kahneman, *Thinking, Fast and Slow*, 2011 | The System 1/2 metaphor; one mention is enough |

## B. Evidence that the failure modes are real, systemic, and still here (2024–2026)

| Item | Cite as | Why / when to use |
|---|---|---|
| ★★★ **Charlotin database** | *AI Hallucination Cases Database*, Damien Charlotin, https://www.damiencharlotin.com/hallucinations/ (CC BY 4.0; last updated 12 Nov 2026) | **Your opening stat.** 2,292 judicial decisions finding AI-hallucinated material; 1,877 fabricated authorities, 971 misrepresented, 607 false quotes; 1,553 in USA, 245 Canada, 112 Australia, 91 UK; earliest Q2 2023. Precision: these are *decisions*, not filings — say "court decisions" and nobody can nitpick |
| ★★★ CoT is unfaithful | Anthropic Alignment Science, *Reasoning Models Don't Always Say What They Think*, arXiv:2505.05410 (2025) | Kills the "we can just read the chain of thought" objection to desideratum 1. Exact finding: across six planted hints, CoT reveal rates are above 1% but **often below 20%**; outcome-based RL initially improves faithfulness then plateaus; and when RL increases hint use (reward hacking), verbalization does **not** increase. Authors: Y. Chen, Benton, Radhakrishnan, … Leike, Kaplan, Perez |
| ★★★ Hallucination is an incentive artifact | Kalai, Nachum, Vempala & E. Zhang, *Why Language Models Hallucinate*, arXiv:2509.04664 (Sep 2025); OpenAI blog same week | Mechanism-level explanation of "plausible not correct": hallucinations arise as errors in binary classification when false statements are indistinguishable from facts, then persist because *scoring* rewards guessing. Their proposed fix is socio-technical (rescore benchmarks) — i.e., there is no purely statistical cure. Bridges straight to "verify externally." GPT-5 reduces but does not remove hallucinations |
| ★★ Fragility to irrelevant/paraphrased content & clause count | Mirzadeh et al., *GSM-Symbolic*, arXiv:2410.05229 (Apple, 2024) | Accuracy drops when only numbers change; degrades with number of clauses → supports "brittle" and desideratum 7/8 depth sensitivity |
| ★★ Collapse at compositional depth | Shojaee et al., *The Illusion of Thinking*, arXiv:2506.06941, NeurIPS 2025 | Reasoning effort helps only in a mid-complexity band; complete collapse at high complexity — good antidote to "reasoning models solved it" |
| ★★ Survey of reasoning failures | *Large Language Model Reasoning Failures: A Comprehensive Survey*, arXiv:2602.06176 (Feb 2026) | One-stop taxonomy if challenged with "isn't this fixed now?" |
| ★★ Compositionality limits incl. quantifier tracking | Press et al., *Faith and Fate: Limits of Transformers on Compositionality*, NeurIPS 2023 (arXiv:2305.18654) ⚠ verify arXiv id | Direct evidence for desideratum 7 (quantifier fluency) |
| ★★ Behavior drift over time | Chen, Zaharia & Zou, *How Is ChatGPT's Behavior Changing over Time?*, arXiv:2308.08155 (2023) | The paper's own "unstable" citation — 2026 update: model swaps make this worse and are now a documented deployment hazard ⚠ |
| ★ Depth/nesting failure in reasoning | *Scaling Reasoning Depth Reveals Three Tiers of Failure* / DND (OpenReview, Mar 2026) ⚠ preprint status | Supports desideratum 8 (nested modals). Prefer the survey above if you want a safer cite |
| ★ Nonexistent-reference mechanism | Yee et al., *Answering Questions with Fabricated References…*, arXiv:2309.14528 (2023) ⚠ verify title/id | Explains *why* the fabricated-journal-article behavior is expected, not a bug |

## C. Evidence that formal methods are now mainstream policy and practice (this is your "so what")

| Item | Cite as | Why / when to use |
|---|---|---|
| ★★★ **US government call to action** | CISA, DARPA, OUSD(R&E), NSA, *Closing the Software Understanding Gap*, 16 Jan 2025 (PDF at media.defense.gov) | Explicitly recommends mathematically rigorous formal methods + AI; states that formally verified software "has seemed hopelessly out of reach, but advances… have made formal approaches more accessible for mainstream practice." One slide: *formal methods are now a national-security recommendation* |
| ★★★ DARPA **Assured Autonomy** | Program page: darpa.mil/research/programs/assured-autonomy | "Continual assurance" of learning-enabled CPS: provisional proof at design time + continuous runtime monitoring. This is the institutional shape of Lenat's desiderata 1+9+14 |
| ★★ Rushby, *Assurance of AI Systems From a Dependability Perspective*, AAAI/AAIS 2024, arXiv:2407.13948 | The best short argument for *why* you keep the critical part formally analyzable: classical assurance requires near-complete understanding of critical components; therefore architect so that the trust-critical core stays small and checkable. Directly supports "verify the decision logic, not the world" |
| ★★ Assurance cases / Assurance 2.0 | Harrison et al., *Confidence in Assurance 2.0 Cases*, arXiv:2409.10665; SRI CLARISSA (DASC'23) | The vocabulary for combining proofs, tests, and arguments with defeaters — the honest home for "sound modulo assumptions" |
| ★★★ NIST definitions | NIST AI RMF 1.0 (Jan 2023), seven trustworthy-AI characteristics; NIST-AI-600-1 Generative AI Profile (Jul 2024); concept note *Trustworthy AI in Critical Infrastructure* (7 Apr 2026) | For your "what does trustworthy mean" slide. Note that 4 of the 7 characteristics are about justification/accountability, not accuracy |
| ★★★ EU law, current | Regulation (EU) 2024/1689 (AI Act); amended by **Regulation (EU) 2026/1744 ("Digital Omnibus on AI")**, in force **27 Jul 2026** — Annex III high-risk obligations pushed to **2 Dec 2027**, Annex I embedded to **2 Aug 2028** | Shows the deadline pressure is real but moved; use one line: "the paperwork regime for 'trustworthy' is law; it demands logging, traceability and technical documentation — i.e., artifacts a prover can emit" ⚠ exact article numbers if quoted |
| ★★ Explainability standard | ISO/IEC TS 6254:2025 (published Sep 2025), *Objectives and approaches for explainability and interpretability of ML models and AI systems* | Current standards answer to desideratum 1; note it is about X&I, not "trustworthy AI" generally |
| ★★ Verified software canon | seL4 (Klein et al., SOSP'09); CompCert (Leroy, POPL'06); CakeML (Kumar/Norrish/Myreen, POPL'14); HACL*/evercrypt; Cedar-in-Lean (arXiv:2407.01688) | Preempt "FM doesn't scale." Cedar is the best agent-adjacent example: production authorization engine with a Lean model + differential testing |
| ★★ NSA/verified-software advocacy | NSA/CISA guidance stream on formally verified software (2024→) ⚠ confirm exact title before citing | Optional; the Jan 2025 joint guide above is the safer single cite |

## D. The LLM × formal-methods research program (the literature that backs your thesis)

| Item | Cite as | Why / when to use |
|---|---|---|
| ★★★ **CACM, this month** | *Synergizing LLMs and Formal Methods for Neural-Symbolic Reasoning*, Communications of the ACM Research (Nov 2026; author list incl. Jing Sun — ⚠ confirm full authorship) | The published version of your thesis: "**LLMs propose candidate artifacts and formal methods gate acceptance with machine-checkable certificates**." Quote this line verbatim; it is the 2026 restatement of Lenat's Synergy 3 |
| ★★★ Roadmap paper | Zhang et al., *The Fusion of Large Language Models and Formal Methods for Trustworthy AI Agents: A Roadmap*, arXiv:2412.06512 (Dec 2024) | The citable survey-shaped anchor; also lists the FM→LLM and LLM→FM directions cleanly |
| ★★ Survey, math focus | *Formal Reasoning Meets LLMs: Toward AI for Mathematics and Beyond*, ACM (doi 10.1145/3750038, Feb 2026) | If the audience skews toward ATP rather than systems |
| ★★★ **Equational Theories Project** | Tao & collaborators, arXiv:2512.07087 (Dec 2025); teorth.github.io/equational_theories | Human + LLM + ATP collaboration with Lean as the acceptance gate: all **22,028,942** implications among 4,694 equational laws decided by 14 Apr 2025. Best available proof that "propose/gate" scales to thousands of contributors |
| ★★ AlphaEvolve + machine checking | Novikov et al., arXiv:2506.13131 (2025); DeepMind released verification notebooks (github/google-deepmind/alphaevolve_results) | AI found a 48-multiplication algorithm for 4×4 complex matrices (first improvement on Strassen's 49 since 1969) — and the claim ships with executable checks. Also: this workshop has an ACL2 formalization of flip-graph connectivity (Luu/Medley/Manolios, Day 2) → *AI proposes, ACL2 disposes*, in your own program |
| ★★ Prover-integrated search / RL from verifiable feedback | AlphaGeometry (DeepMind, Nature 2024); AlphaProof; Kimina-Prover (arXiv:2504.11354) ⚠ id; DeepSeek-R1 rule-based rewards (arXiv:2501.12948) | Concede the point: LLMs got dramatically better at inference *because a checker was put in the loop*. Then pivot: somebody must build and audit those checkers |
| ★★ Verified code generation with LLMs | VeriGen (FMCAD 2024); Clover: closed-loop verifiable code generation (ASPLOS 2025) ⚠ verify ids | Concrete pipeline results; good for "this is already how people build" |
| ★★★ **Verified agent control planes** | Progent: *Securing AI Agents with Privilege Control*, arXiv:2504.11703 (Apr 2025); AgentSpec: *Customizable Runtime Enforcement for Safe and Reliable LLM Agents* (ACM FSE 2026, doi 10.1145/3744916.3764546) | Your nearest prior art. Both are DSLs + runtime enforcement of tool-call policy; position ACL2 as the step beyond: the enforcement logic itself is *machine-checked*, and the LLM is modeled as an arbitrary (adversarial) environment ⚠ confirm neither proves its enforcer correct before making that claim |
| ★★ Live resource list | github.com/raymyers/awesome-verified-coding-agents | Curated list of this exact niche (includes your own "ACL2 for Trustworthy Vibe Coding" slides). Point at it in the last 10 seconds — cheap community good |
| ★ Agent threat model, one line | S. Willison, "The lethal trifecta" (blog, Sep 2025): private data + untrusted content + external communication channel | The single most economical way to explain why a verified control loop matters. Non-academic but universally recognized; attribute as a blog post |
| ★ Neural-network verification (complement) | α,β-CROWN / nnenum lineage; **NNV3**, arXiv:2609.30050 (Sep 2026); NNV 2.0 (CAV 2023) | For the "why not just verify the network?" question: sound verification of content works for small nets, not frontier LLMs — hence verify the loop and demand certificates ⚠ historically NNV emitted obligations to interactive provers; confirm which before saying ACL2 |
| ★ Neurosymbolic surveys | *Neurosymbolic Large Language Models: A Survey*, Information Systems Research / Springer (Aug 2026); d'Avila Garcez et al., "Neurosymbolic AI: The 3rd wave," *Artificial Intelligence* 2023 | Background only; don't spend a slide |
| ★ Ethics as formal specs | *Deontic Temporal Logic for Formal Verification of AI Ethics*, arXiv:2501.05765 (Jan 2025) | If someone asks what desideratum 13 would even look like mechanically |

## E. The ACL2-community material you should reference by name (same building, same week)

| Item | Why it matters for your argument |
|---|---|
| ★★★ **Your own verified ReAct agent** — github.com/wiki3-ai/verified-agent (`slides.ipynb` is in your abstract) | Concrete theorems to name-drop: `permission-safety`, `budget-bounds-after-deduct`, `termination-by-max-steps`, `continue-respond-partition`, `truncate-preserves-system-prompt`, `add-tool-result-preserves-*`. The load-bearing design choice: **the LLM and tool calls are encapsulated (uninterpreted / axiomatized)**, so the theorems hold for *any* model output — hallucination is simply outside your hypotheses. That is the cleanest possible answer to "how do you verify something that contains an LLM?" |
| ★★ Honest limits to state yourself | The verified core covers policy, budget, termination, context preservation — **not** utility or truth. `external-tool-call-bounded` is an assumption about the runtime; guarantees are sound *modulo* environment honoring it. Say this before anyone asks; it's the classic assume-guarantee stance and buys credibility |
| ★★★ **WASM codegen from ACL2 semantics** — github.com/jimwhite/wasm-acl2/tree/main/codegen (ATC) | 18 opcodes generated end-to-end from one spec source of truth into a C dispatch loop, running real `wat2wasm` fixtures (gcd, factorial, is_prime, collatz) against published oracles. Your line: "the semantics is the ground truth; the artifact is *derived*, not hand-written and then trusted." Pairs perfectly with Ray Myers' rump talk (agentic port of the SpecTec WASM semantics into ACL2/Kestrel) |
| ★★ ACL2 knowledge graph over the community books (your KG work) | The FM answer to Lenat's desiderata 4 and 16: analogy/retrieval over a corpus whose contents are *proved*, not merely asserted |
| ★★ **ACL2Lean** — github.com/OathTech/ACL2Lean (Mike Dodds, Wed tutorial) | ACL2 proofs replayed as kernel-checked Lean proofs: two independent kernels on the same result. Perfect illustration of "trust compression" and of AI-assisted tool building ("Claude and I built it") |
| ★★ HOL4 → ACL2 via ACL2(zfc) (Kaufmann, Rump Day 1) | Cross-kernel portability of formalized knowledge = the "many redundant representations" idea, done in the FM world with soundness theorems instead of heuristic modules ⚠ meta-level soundness proof is reported as in progress |
| ★★ Smtlink3 (Chen, Day 1 + tutorial); Axe toolkit (Eric Smith, tutorial) | The "specialized fast engines over fragments" story inside ACL2 — your desideratum-14 evidence |
| ★★ Tutorials: *4th Wave Meets 1st Wave: Leveraging Modern AI in ACL2* (Coglio et al.) and *Building formal tools with AI agents* (Dodds) | Evidence that this workshop is already doing Lenat's Synergy 3 — you are not proposing a research program, you're naming one in progress |
| ★★ Panel: **ACL2 and AI** (Manolios, Day 2 16:05); keynote: **Shuvendu Lahiri**, Microsoft Research (Day 2 09:00) | End your talk by handing questions to these two. Lahiri's MSR RiSE group is publishing on intent formalization / verification for AI-written code — the industrial version of exactly this agenda ⚠ confirm his keynote title before referring to it |
| ★ Milawa + Myreen | Battaglia, Gamble & Heintz, *A Mechanically Verified, Efficient, Whole-World-Requiring-No-Trust Proof Checker* (JAR 2011); Myreen, *The Reflective Milawa Theorem Prover Is Sound* — HOL4 proof that the ~2,000-line Milawa kernel is sound, extended to the Jitawa runtime on x86. This is your "kernel" slide: this community invented the strongest available answer to 'who checks the checker' |

## F. Definitions of "trustworthy AI" (pick one or two, not all)

| Item | Use it for |
|---|---|
| HLEG, *Ethics Guidelines for Trustworthy AI*, European Commission, Apr 2019 | The canonical triad: trustworthy AI should be **lawful, ethical, and robust**. Maps onto your three readings (institutional / justificatory / performance) |
| Jobin, Ienca & Vayena, "The global landscape of AI ethics guidelines," *Nature Machine Intelligence* 1:546 (2019) | 84 guidelines converge on ~5 principles — evidence that "trustworthy" is contested at the principle level but not at the artifact level (everyone asks for documentation, logging, auditability → things provers emit) |
| NIST AI RMF 1.0 §3 characteristics | The seven characteristics; note which ones justification artifacts serve |
| Floridi et al., "TRUST-AI: explaining what makes AI trustworthy" ⚠ verify exact citation | Optional depth if you want a philosophy-of-trust footnote (trust vs trustworthiness: trust is a property of the relationship, trustworthiness is a property of the artifact — FM only ever produces the second) |

---

## G. Three things to be careful about when quoting the paper

1. **Don't claim Cyc "reasons in higher-order logic in real time" as fact** — repeat the abstract's claim, then footnote 9. The tension is the interesting part and it's yours to exploit honestly.
2. **Don't overstate NNV/ACL2 backends or Progent/AgentSpec limitations** (marked ⚠ above) without a 30-second check; both are easy fixes and one wrong claim in a 10-minute talk is fatal.
3. **Section 3's headings mis-number the desiderata** — defeasibility is #9 correctly, but pro/con arguments are labeled "#11" though they are #10 (contexts is #11). If you put the numbered list on a slide, use Section 2's numbering and add "(their §3 headings drift by one)" only if someone challenges you.
