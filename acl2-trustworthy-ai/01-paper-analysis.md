# Lenat & Marcus (2023), "Getting from Generative AI to Trustworthy AI: What LLMs might learn from Cyc" — a detailed analysis for an ACL2 audience

*Prepared for the ACL2 Workshop 2026 rump session, Mon 16 Nov 2026, 17:20–17:30 (Menlo Park + online).*
Source: arXiv:2308.04445 [cs.LG], 31 July 2023, 21 pp., 1 figure. Doug Lenat died 31 August 2023 — one month after it was posted. Gary Marcus has described it as among the last things he wrote with him.

---

## 1. The argument in one paragraph

LLMs are trained to be **plausible**, not **correct**, which makes them untrustworthy, unstable, and brittle; the root cause is missing knowledge, reasoning, and world models (Kahneman's System 1 without System 2). Rather than argue, Lenat writes a **requirements document**: 16 desiderata any AI must satisfy before it is trusted where the cost of error is high. He then presents Cyc as the reference implementation of "System 2 AI" — tens of millions of hand-authored default-true axioms in higher-order logic (CycL), ~10,000 named microtheories, 1,100+ specialized "heuristic-level" reasoners over redundant representations, argumentation with full justification tracking — and explains how Cyc escaped the expressiveness-vs-speed trap that killed symbolic AI. Finally he lists **five synergies** in which Cyc-like systems and LLMs make each other better: (1) symbolic system as a source of *trust* (reject confabulations), (2) as a source of *truth* (bias training toward common sense), (3) LLMs as generators of candidate axioms, (4) symbolic system as an *inference amplifier*, (5) symbolic system as a source of *explanation, audit and provenance*.

**Why this is useful to you:** the paper is not a result, it is a **specification**. Specifications are exactly the artifact formal-methods people know how to consume: turn informal requirements into formal ones, then discharge them mechanically. That reframing is the spine of a 10-minute talk.

---

## 2. Structure and content, section by section

### §1 Introduction — diagnosis
Three failure categories, each with an anecdote plus a citation:

| Category | Their example | Evidence they cite |
|---|---|---|
| **Untrustworthy** | Physician asked ChatGPT for a source; it invented a *European Journal of Internal Medicine* article using real authors' names | Faust (MedPage Today, Jan 2023) |
| **Unstable** | Same model gives different answers to primality questions month over month | Chen, Zaharia & Zou, "How Is ChatGPT's Behavior Changing over Time?" (2023) |
| **Brittle** | Told Romeo dies at the end of the play, but says there is "no way to know" whether he dies *during* it; fails "do cats breathe?", non-round skateboard wheels | Marcus/Lenat probes; Zou et al. universal jailbreaks (2023) |

Root cause claim: LLMs "understand too little about the nearly limitless richness of how the world works"; understanding decomposes into **knowledge, reasoning, world models** (citing Marcus 2020). Framing device: Kahneman System 1 vs System 2; LLM = fast/automatic, Cyc = deliberative.

*Note for your talk:* the Romeo example is a **consistency** failure (the model asserts P then denies entailments of P), not a knowledge gap. That distinction matters — it is the argument for checking outputs against an explicit belief state rather than for adding more facts. Say it precisely and the room agrees instantly.

### §2 The 16 desiderata
This is the durable contribution. Grouping them helps a 10-minute treatment:

- **Justification cluster:** 1 Explanation (recursive "why" bottoming out in first principles; provenance per step; concision adapted to the user), 12 Meta-knowledge/meta-reasoning (reason about own knowledge, provenance, trust of sources, when to change tactics, jokes).
- **Inference cluster:** 2 Deduction (modus ponens, arithmetic, exhaustive search, flavors of negation, contradiction and redundancy detection), 3 Induction (including *temporal projection* with per-dimension decay curves), 4 Analogy, 5 Abduction.
- **Logic-quality cluster:** 7 Quantifier-fluency ("every Swede has a king" vs "…a mother"), 8 Modal-fluency (deeply nested attitudes: "Ukraine hopes that the U.S. believes that Putin plans to…").
- **Non-monotonicity cluster:** 9 Defeasibility (assimilate new info, *retract and notify*), 10 Pro/con argumentation with preference heuristics (recent > stale, short > long, expert > novice, constructive > non-constructive).
- **Social/agency cluster:** 6 Theory of mind (model of other agents *and of self*, incl. what it does not know and its current "contract"), 11 Contexts (culture, time, belief systems; reasoning across contexts), 13 Explicitly ethical (inspectable corpus of principles; an "immutable kernel contract"; keeping promises).
- **Deployment cluster:** 14 Sufficient speed (µs to hours depending on task), 15 Sufficiently lingual/embodied, 16 Broadly and deeply knowledgeable.
- Then: Planning and Learning are *derived* capabilities, combinations of the 16.

Two footnotes deserve quotation because they carry the paper's philosophy:
- fn 2: even "everyone has a biological mother" must have exceptions "or else there would already have been an infinite number of people born." Almost everything is default-true; only trivial things (spelling of 'misspell', integer addition, the rules of chess — "well, the rules today") are absolute.
- fn 5: because LLMs do not explain down to provenance, "it's unclear how to tell if one LLM infringed on another."

### §3 Cyc as System-2 reference implementation
Key technical content worth having straight:

1. **Epistemology/heuristic separation.** Every assertion lives in CycL (higher-order logic with quantifiers, functions, statements about statements) at the "Epistemological Level" (EL); speed comes from **multiple redundant representations** plus ~**1,100 heuristic-level (HL) modules**, each fast on the fragment it recognizes: transitive-closure table lookup (20 such reasoners in 1989 → 1,100 today), n-linear-equations solver, quadratic formula, chemical-equation balancer. Reasoners bid for work; resource budgets interrupt overruns.
2. **The trap they name:** assuming one representation had to be nth-order predicate calculus with modals, then hunting for a fast general prover "which probably doesn't exist."
3. **Footnote 9 — the most important sentence in the paper for this room.** Empirically, over a million consecutive queries that called the general resolution theorem prover as last resort *timed out*, and had been doing so for decades, so "about one decade ago, we quietly turned the general theorem prover off… The only impact is that Cyc sometimes runs a bit faster."
4. **Scale/cost:** tens of millions of hand-entered assertions; ~2,000 person-years by a coherent team over four decades; larger teams reduced net productivity; ~10,000 named contexts (kept from exploding by context-returning functions like `IntersectContexts`).
5. **Generalization as the cost lever:** one axiom — "two taxa that are not in a specialization relation are disjoint" — plus the Linnaean taxonomy replaces ~10^8 pairwise disjointness facts; that is what made KB construction "only" millions of person-hours instead of a trillion.
6. **Argumentation, not proof:** Cyc collects all pro and con arguments for all candidate answers and applies meta-rules (specificity beats generality: Vitoria residents speak Basque at home, most Spaniards Spanish, Fred lives in Vitoria). Justification = the full step-by-step trace with provenance of every fact/rule used.
7. **Honest hedge:** "the reasoning is 100% logically sound, but premises like 'people love their children' are only true the vast majority of the time… so at the end it is merely extremely likely" — hence *theorem proving in scare quotes*.
8. **NLG ≫ NLU** for them: templates give passable English from CycL; understanding English was never solved.
9. Case study (Synergy 5): Cycorp + Cleveland Clinic for NIH/NLM — use Cyc to find a 10-step causal chain explaining a genotype→disease correlation, generating intermediate predictions that could be independently confirmed in the patient database; "asking Cyc to explain a particular A→Z correlation was exponentially faster than asking it to ruminate."

### §4 The five synergies
(1) mutual devil's-advocate checking / negation-explaining; (2) KB as truth source for training data — including the striking line that **Cyc's inference is "a compression algorithm"** letting a few million axioms implicitly embed exponentially more default-true statements, and the observation that common sense is missing from web text precisely *because* no human would ever write it down ("Do people believe that cats can breathe?" returns tens of millions of hits that answer other questions); (3) LLM → CycL translation as a cheap front end for NLU — with the GPT-3 attempt quoted, and its failure modes named (the date becomes the thing doing the touching; wrong predicate names/arity/types; no referent for "you"); plus 3.a/b/c: translate corpus→CycL, back-translate KB→English to teach the LLM good translations, and improve Cyc's NLG from LLM paraphrases; (4) reasoner as an exponential amplifier over latent dialogue content, a "semantic feedforward layer"; (5) provenance/audit as the enabler for medical-grade applications.

---

## 3. What holds up in 2026 — and what does not

### Holds up (and mostly aged *better*)
- **Desideratum 1 is the paper's best bet, and it got stronger.** LLMs now emit fluent chains of thought, and we have direct evidence they are **unfaithful**: models frequently use a hint that changes their answer without mentioning it (Anthropic, arXiv:2505.05410). "Explanation" in the sense Lenat demands — checkable, provenance-bearing, recursively interrogable — is still absent. Nobody has refuted this; there is no benchmark you can point at to rebut it.
- **The failure mode is now systemic and countable.** The single fabricated-citation anecdote became a documented population: Damien Charlotin's *AI Hallucination Cases Database* (updated 12 Nov 2026) records **2,292 judicial decisions** across 45 jurisdictions where a court found AI-hallucinated material — 1,877 fabricated authorities, 971 misrepresentations, 607 false quotes; 1,553 of them in the USA. That is the strongest possible "so what" for a room of verification engineers: *the absence of machine-checkable provenance is now a measurable cost center.*
- **Plausible-not-correct has a mechanism-level explanation.** Kalai, Nachum, Vempala & Zhang, "Why Language Models Hallucinate" (arXiv:2509.04664): hallucination is an artifact of training and *scoring* that reward guessing over abstention; fix the incentive (or verify externally) or live with it. This converts Lenat's complaint from vibes into an incentive theorem — and points at exactly the FM move: replace "plausible" with "checkable."
- **Fragility persists under test-time compute.** GSM-Symbolic (arXiv:2410.05229) — accuracy drops when only the numbers change, and degrades with clause count; "The Illusion of Thinking" (arXiv:2506.06941, NeurIPS 2025) — reasoning models collapse at high compositional depth regardless of thinking budget; a Feb 2026 survey of LLM reasoning failures (arXiv:2602.06176) catalogs the pattern space. Lenat's "brittle" label survives with better data.
- **The expressiveness/speed tradeoff is real** and remains the honest reason most neurosymbolic work restricts itself to KGs/description logic. Anyone in the room who has fought a guard proof knows this trade personally.

### Does not hold up (say it kindly; you are defending a dead general's paper, not the man)
- **The headline claim overstates.** The abstract says Cyc "is able to reason in higher order logic in real time." Footnote 9 says the HOL theorem prover has been switched off for a decade and everything fast is specialized reasoning over redundant, weaker representations. That is not a refutation of symbolic AI — it is *the same* lesson SAT/SMT/model checking learned: pick tractable fragments, build specialized complete engines, engineer them to death, benchmark publicly. Cyc arrived at the SMT playbook without the competitions, the open benchmarks, or the community.
- **The cost model was never defensible.** 2,000 person-years for a KB that cannot be independently evaluated (OpenCyc froze in 2012; the current KB is proprietary) means desiderata 1 and 5 — explanation and provenance — are asserted about the system rather than demonstrated to outsiders. A verification audience will notice that *the paper offers no proof objects, no error rates, no public artifact.* Use this gently: the point is not that Cyc lied, it is that **trustworthiness without a checkable artifact is a claim, not a property** — which is your whole thesis.
- **"Sound" and "default-true" are quietly mixed.** Soundness is not preserved by chains of "usually true." If each of 100 steps is 0.99 reliable, the chain is ~0.36. FM has the right vocabulary for what Cyc actually provides: *sound modulo stated assumptions*, plus an assurance argument about the assumptions. Naming that gap earns more credibility with this crowd than defending the scare quotes would.
- **Monotonicity vs desideratum 9.** You cannot retract a theorem. Lenat wants the AI to notify people when it retracts answers. The FM answer is not non-monotonic logic, it is **dependency tracking**: proofs record which axioms/books/versions they used, so a spec change mechanically identifies every conclusion that lost its support. Nobody has built this for ACL2 books and it is a genuinely attractive project (see §5).
- **The world moved on the inference cluster.** 2023 was before reasoning models, RL with verifiable rewards, and prover-integrated search. DeepSeek-R1-style training uses rule-based verifiers in the loop; AlphaProof/AlphaGeometry-style systems put a checker at the center of search; the Equational Theories Project decided all 22,028,942 implications among 4,694 equational laws with Lean-checked proofs by humans plus ATPs plus LLMs (goal completed 14 Apr 2025; paper arXiv:2512.07087). So desiderata 2/3/7 are no longer the clean "LLMs can't" they were in 2023. **Your move:** concede this loudly, then relocate your claim — LLMs got better at *deriving*, not at *justifying*. Verifiable rewards make the verifier load-bearing; somebody has to build and audit the verifiers. That somebody is this workshop.
- **The paper never anticipates agents.** No tool use, no prompt injection, no privilege separation, no "lethal trifecta" (private data + untrusted content + an external channel). In 2026 the highest-value FM contribution to trustworthy AI is arguably about the **control loop**, not the token distribution — which happens to be precisely what your verified ReAct agent proves. Frame it as extending Lenat's program into a domain he did not live to see.

---

## 4. Where "trustworthy" actually comes from (your definitional slide)

The word is used ~40 times in the paper and defined zero times. Give the audience three distinguishable readings; it makes the rest of the talk obvious:

1. **Performance trustworthiness** — how often it is right. Benchmarks, statistical guarantees, conformal prediction, robustness certification (α,β-CROWN/NNV-style reachability). LLMs are improving fast here and formal methods contribute only at the margins for big models.
2. **Justificatory trustworthiness** — whether a claim arrives with something *another party can check without trusting the producer*: a proof object, a certificate, a witness, a traceable dependency on named sources. This is Lenat's desiderata 1, 5, 9, 12. Formal methods are the only technology that produces this class of artifact, and they produce it by **shrinking what must be trusted to an auditable kernel** (LCF/de Bruijn tradition; in our own community: Milawa's small kernel, Myreen's HOL4 proof that the Milawa kernel is sound all the way down to the x86 code that runs it).
3. **Institutional trustworthiness** — accountability, auditability, documented obligations. This is what regulators write: HLEG 2019 ("lawful, ethical, and technically robust"), NIST AI RMF's seven characteristics (valid & reliable; safe; secure & resilient; accountable & transparent; explainable & interpretable; privacy-enhanced; fair with harmful bias managed), EU AI Act documentation/logging/traceability duties.

Then the punchline: **an LLM has no kernel.** Its trust surface is its entire parameter count, and it cannot be shrunk, inspected, or re-checked. A proof has a kernel of a few thousand lines that *has itself been verified*. Trustworthiness in sense (2) is therefore not a nicer-to-have property; it is the only one that composes across organizations — which is why CACM's November 2026 Research framing ("LLMs propose candidate artifacts and formal methods gate acceptance with machine-checkable certificates") reads like a direct descendant of Lenat's Synergy 3.

---

## 5. The mapping you can put on two slides

| # | Desideratum | Formal-methods translation (what already exists) | Status today / honest gap |
|---|---|---|---|
| 1 | Explanation + provenance | Proof objects and proof logs; `:proof` terms, proof-dependency tracking; Milawa verified checker; ACL2→Lean replay (ACL2Lean) so a second kernel re-checks | LLM "explanations" are unfaithful (2505.05410). **Opportunity:** make agents emit checkable artifacts, not prose |
| 2 | Deduction | The whole field: ACL2, SMT via Smtlink3, Axe for binaries, model checking; ATPs in Lean (AlphaProof-class) | Strong; ACL2 is under-served by LLM tooling — a real gap/opportunity |
| 3 | Induction / temporal projection | Probabilistic model checking, statistical model checking, conformal prediction, PAC guarantees | FM does *mathematical* induction well and *ampliative* induction not at all; say so plainly |
| 4 | Analogy | Lemma retrieval, proof-plan reuse, similarity-ranked guidance in ATPs | LLM + retrieval over a formal corpus is the practical analogue → your ACL2 KG |
| 5 | Abduction | CEGAR, invariant/specification mining, "guess-and-prove" loops (VeriGen/Clover-style: propose code+spec, check) | Mature pattern; LLMs are good hypothesis engines here precisely because being wrong is cheap when checking is cheap |
| 6 | Theory of mind / model of self | Epistemic logic and its model checking; verified *abstention policies* (must-answer vs refuse) | Calibration is improving but miscalibrated by design (2509.04664); the checkable part is the policy, not the belief — your `must-respond-p` |
| 7 | Quantifier fluency | Skolemization, choice functions, uninterpreted-function abstraction: scope is explicit and machine-checkable at zero cost | LLM failures persist with quantifier tracking and clause count (Faith & Fate; GSM-Symbolic) |
| 8 | Modal fluency | Modal/deontic/epistemic logics with efficient decision procedures; shallow embeddings of rich logics in HOL | Accuracy degrades with nesting depth; explicit accessibility relations don't degrade |
| 9 | Defeasibility / retraction | Default logic (Reiter), circumscription, answer-set programming, AGM belief revision; assume-guarantee contracts; **proof-dependency diffing** | Monotone proofs can't retract — but a dependency graph tells you exactly what lost support when an axiom or spec version changed. Unbuilt for ACL2 books |
| 10 | Pro/con argumentation | Dung argumentation frameworks and their labelings, ASPIC+; assurance-case argumentation with defeaters (Assurance 2.0) | Small enough to verify end-to-end; nobody has a certified argumentation evaluator in ACL2 |
| 11 | Contexts | Microtheories ≅ locales/namespaces/parameterized theories; ACL2 `encapsulate` + local axioms + books; logical frameworks (Buell & Kleer); Guha's *Contexts* (MIT Press, 2007) | Also maps to "intended purpose" and per-deployment policy in regulation; verified context dispatch = your permission model |
| 12 | Meta-reasoning | ACL2 metafunctions and hints; Milawa's *verified* proof advisor; certified checkers as the metalevel anchor | LLM confidence exists but is not honest evidence; a checker is |
| 13 | Explicitly ethical | Deontic temporal logic specs (arXiv:2501.05765); policy engines with verified models (Cedar in Lean, arXiv:2407.01688) | Nothing mechanical at scale for "values"; but a *verified guardrail kernel* is buildable now — that is the honest version of Lenat's "immutable contract" |
| 14 | Sufficient speed | Decidable fragments + specialized complete engines + competition-driven engineering (SAT/SMT/model checking) | This is Cyc's own lesson (fn 9), independently discovered by the verification community |
| 15 | Lingual / embodied | LLMs own this side; FM contributes executable semantics and runtime monitors (LTL/STL monitoring of behavior against spec) | Verified control loop for tool-using agents = today's frontier (Progent, AgentSpec) |
| 16 | Knowledgeable | Curated, versioned, machine-checkable knowledge: ACL2 community books with a daily regression suite | Cyc's KB is proprietary and frozen in public form; the books are open and *cannot rot*, because CI re-proves them every day |

**Closing rhetorical asset (use it):** two 40-year-old hand-built knowledge bases exist. Cyc's holds facts about the world; ACL2's books hold facts about computation. One is proprietary, unbenchmarkable, and stalled; the other is open, regressively re-certified daily, and used in industry and re-certified in front of this audience by three Wednesday tutorials (Smtlink3, Axe, ACL2Lean). The difference is not ambition — it is that one made its content *checkable by outsiders* and the other asked to be trusted. That is the entire argument of your talk, told through two artifacts this audience already respects.
