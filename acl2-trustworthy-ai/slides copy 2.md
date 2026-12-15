---
marp: true
theme: default
paginate: true
style: |
  :root {
    --accent: #4a6cf7;
  }
  section {
    font-family: 'Avenir Next', 'Segoe UI', 'Helvetica Neue', sans-serif;
    font-size: 30px;
    padding: 60px 80px;
  }
  h1, h2 {
    color: #1a2540;
    letter-spacing: -0.02em;
  }
  h2 {
    border-bottom: 4px solid var(--accent);
    padding-bottom: 0.2em;
    margin-bottom: 0.8em;
  }
  h3 {
    color: var(--accent);
    font-weight: 600;
  }
  a {
    color: var(--accent);
    text-decoration: none;
  }
  blockquote {
    border-left: 6px solid var(--accent);
    background: #f4f6fd;
    border-radius: 0 12px 12px 0;
    padding: 0.6em 1.2em;
    font-style: italic;
    font-size: 1.15em;
    color: #2a3550;
  }
  blockquote footer, blockquote .cite-by {
    font-style: normal;
    font-size: 0.8em;
    color: #6b7390;
    margin-top: 0.5em;
  }
  section::after {
    color: #9aa3bd;
    font-size: 0.6em;
  }
---
## ACL2 for Trustworthy AI
Jim White <mailto:jim@wiki3.ai>
November 16th, 2026
[20th International Workshop on the ACL2 Theorem Prover
and Its Applications (ACL2-2026)](https://www.cs.utexas.edu/~moore/acl2/workshop-2026/index.html)
Menlo Park, California, USA

---

## Douglas Bruce Lenat (September 13, 1950 – August 31, 2023)

### AI has lost a giant

Gary Marcus, September 1st, 2023

> If people like Marvin Minsky, John McCarthy, and Allen Newell were among the first to think deeply about how symbolic AI, in which machines manipulate explicit verbal-like representations, might work, Doug was the first to try really hard to make it actually work.  

https://garymarcus.substack.com/p/doug-lenat-1950-2023  

https://stanfordmag.org/contents/he-taught-ai-the-facts-of-life

---
## What Does Trustworthy AI Mean?

### Lenat's Last Paper

> **Getting from Generative AI to Trustworthy AI:**
> *What LLMs might learn from Cyc*
> <div class="cite-by">Doug Lenat &amp; Gary Marcus · arXiv:2308.04445 · 2023</div>

[📄 arxiv.org/abs/2308.04445](https://arxiv.org/abs/2308.04445)  [Submitted on 31 Jul 2023]

> We suggest that any trustworthy general AI will need to hybridize the approaches, the LLM approach and more formal approach, and lay out a path to realizing that dream.



---

## Criteria for a Trustworthy AI

- **Explain an answer.** Trace each inference to its premises and identify the source of each fact or rule.
- **Reason in several ways.** Deduce consequences, generalize from examples, draw analogies, and infer likely explanations.
- **Interpret claims in context.** Track who believes what, how quantifiers are scoped, what is possible or necessary, and where a claim applies.
- **Revise judgments.** Weigh arguments for and against each answer, recognize exceptions, and update conclusions when evidence changes.
- **Know its limits and obligations.** Assess its own knowledge and abilities. Make its ethical principles inspectable and explain how it resolves conflicts.
- **Meet the demands of the task.** Draw on broad and deep knowledge, respond in time, and use language, perception, and physical action as needed.

*Adapted from Doug Lenat and Gary Marcus, “Getting from Generative AI to Trustworthy AI” (2023), §2. The authors’ 16 criteria are grouped here into six.*

---

# Six criteria, and where each comes from

| Criterion | Lenat & Marcus 2023 | NIST AI RMF 1.0 | U.S. Gov (Jan 2025) | ACL2 artifact |
|---|---|---|---|---|
| Checkable | #1 explanation to first principles | explainable & interpretable | "rigorous" | proof object; Milawa/ACL2Lean re-check |
| Traceable | #1 provenance, #12 meta-knowledge | accountable & transparent | "technical evidence packages" | book checksums + rule dependencies |
| Repeatable | — (their "unstable" complaint) | valid and reliable | "repeatable" | pure evaluation; daily re-certification |
| Knows its limits | #6 model of what it does not know | safe | — | verified abstention / `must-respond-p` |
| Bounded | #13 the "immutable kernel contract" | secure & resilient | — | `permission-safety`, budget, termination |
| Rapid | #14 sufficient speed | — | "rapid" | Smtlink3, Axe, ATC |


---

# Lenat's criteria for a Trustworthy AI  (2023)

*"A trustworthy AI… the full step-by-step line of reasoning is always available,
and for each step the provenance of the knowledge used can be documented and audited."*

1. **Justified, not just right** — every answer survives repeated "why?", bottoming out in
   first principles, with a source for each step. *(#1, #12)*
2. **Reasons the way people do** — deduction, induction, abduction, analogy, and contradiction
   detection, at human depth. *(#2–#5)*
3. **Speaks real logic** — quantifier scope and nested modals ("Ukraine hopes that the U.S.
   believes that Putin plans to…") handled without flinching. *(#7, #8)*
4. **Provisional by design** — almost everything is true-by-default; arguments are weighed pro
   and con; new information *retracts* old conclusions, and it tells you. *(#9, #10)*
5. **Situated and bounded** — knows the context, the culture, what *you* already know, its own
   limits, and the contract it is operating under — while being fast, broadly knowledgeable,
   and able to act in the world. *(#6, #11, #13–#16)*

> Lenat & Marcus, *Getting from Generative AI to Trustworthy AI*, arXiv:2308.04445 — 16 desiderata, §2


---


# Lenat's criteria for a Trustworthy AI  (16 desiderata → five)

| Criterion | In his words | For us |
|---|---|---|
| **Justified** (#1, #12) | reasoning chain to first principles + provenance per step | a proof object is the only artifact that meets this |
| **Reasons like a person** (#2–#5) | deduction, induction, abduction, analogy | we do deduction well; say plainly where we don't |
| **Speaks real logic** (#7, #8) | quantifiers, nested modals, flavors of negation | scope is explicit and checkable at zero cost |
| **Provisional** (#9, #10) | true-by-default, pro/con arguments, retraction | monotone proofs can't retract — dependency graphs can |
| **Situated & bounded** (#6, #11, #13–#16) | contexts, theory of mind, an inspectable ethical "contract", speed, embodiment | microtheories ≈ locales/books; the contract ≈ a verified kernel |



---


# 1 · Explain an answer

**Trace each inference to its premises; name the source of every fact and rule.** *(#1, #12)*

> *"How many thumbs did Lincoln's maternal grandmother's mother have?"*
> Answered on a laptop — with the chain available for inspection, step by step.

**Today:** an LLM's explanation is narration, not derivation. When researchers planted hints that
changed the model's answer, the chain of thought mentioned the hint **below 20%** of the time it
was actually used (arXiv:2505.05410). And untraceable claims now have a body count: **2,292** court
decisions involving fabricated authorities, as of this morning *(Charlotin database)*.

*↳ A proof object is an explanation a stranger can re-check without trusting you.*


---


# 2 · Reason in several ways

**Deduce; generalize from examples; draw analogies; infer the best explanation.** *(#2–#5)*

> *Why are Bullwinkle the Moose and Mickey Mouse not the same individual?* Not by storing 10²⁰
> pairwise facts — but by one rule: **taxa that do not specialize one another are disjoint**,
> plus the Linnaean taxonomy. One axiom buys a hundred million conclusions.

**Today:** deduction has improved enormously — reasoning models with verifiable rewards, prover-
integrated search. What hasn't: robustness. Accuracy drops when *only the numbers change*
(GSM-Symbolic, arXiv:2410.05229) and collapses at high compositional depth regardless of how long
the model "thinks" (arXiv:2506.06941).

*↳ We supply the sound half of this honestly — and say plainly that induction over data isn't ours.*

---


# 3 · Interpret claims in context

**Track who believes what, how quantifiers are scoped, what is possible, where a claim applies.**
*(#6, #7, #8, #11)*

> *"Every Swede has a king"* — one king. *"Every Swede has a mother"* — not one mother.
> *"Ukraine hopes that the U.S. believes that Putin plans to…"* — three nested attitudes.
> Cyc answers "name a Jedi" inside the *StarWars* context and "there are none" in *RealWorld*,
> without contradiction, because each assertion lives in a named microtheory.

**Today:** scope is implicit and therefore unstable — transformers degrade on quantifier tracking
and multi-hop composition (Faith & Fate, NeurIPS 2023), and accuracy falls as embedding depth grows.
Worse, context *conflation*: the web contains both "Luke is Vader's son" and "no Jedi exist," with
nothing marking which world each is true in.

*↳ Skolemization makes scope free; locales/theories are microtheories with soundness theorems.*


---


# 4 · Revise judgments

**Weigh arguments pro and con, recognize exceptions, update when evidence changes.** *(#9, #10)*

> Most Spaniards speak Spanish at home. Most **Vitoria** residents speak Basque. Fred lives in
> Vitoria. There is an argument for Spanish and a *preferred* argument for Basque — and a weak,
> very general argument against Basque that loses to both. Teachers are sedentary; gym teachers are
> an exception; **this person is an exception to the exception.**
> And: *"it might need to actively inform others that it's retracting… some response it gave them in
> the past."*

**Today:** there is no belief state to revise. Retrieval appends text, fine-tuning overwrites
weights, and nothing records which conclusions depended on what — so a retraction cannot propagate.

*↳ Monotone proofs can't retract — but dependency tracking can: change an axiom, learn exactly which
theorems lost their support. Nobody has built this over the ACL2 books.*


---


# 5 · Know its limits and obligations

**Assess its own knowledge and abilities; make ethical principles inspectable; explain conflicts.**
*(#12, #13)*

> *"Wild guesses should not be advanced as blithely as those supported by strong arguments."*
> His ethics requirement is unusually concrete: the corpus of principles must be **"explicitly known
> and inspectable by everyone it is affecting,"** with a small **immutable kernel** — the contract
> between an AI and its users.

**Today:** guessing is *incentivized*. Kalai, Nachum, Vempala & Zhang argue models hallucinate
because training and scoring reward guessing over acknowledging uncertainty (arXiv:2509.04664) — and
their proposed fix changes benchmark scoring, not the model. Meanwhile a constitution is prose: no
one can ask whether it is consistent, or whether a policy violates it.

*↳ Verified abstention (`must-respond-p`) and a machine-checked policy kernel: the contract as an artifact.*


---


# 6 · Meet the demands of the task

**Broad and deep knowledge; respond in time; language, perception, action as needed.** *(#14–#16)*

> Cyc carries tens of millions of hand-authored default-true axioms and ~10,000 contexts; four
> decades and **2,000 person-years** went into it. Speed came from **1,100 specialized reasoners** —
> not from theorem proving: footnote 9 admits the general prover was quietly switched off after a
> million consecutive timeouts.

**Today:** this is the criterion LLMs **win outright** — breadth, latency, language, perception.
Say it out loud. What they paid for it is criteria 1–5: no provenance, nothing to revise, no contract.
Both papers end at the same place: hybridize.

*↳ This is also our lesson: decidable fragments + specialized engines (Smtlink3, Axe, ATC) — the
lesson SAT learned and Cyc learned independently.*


---

## 1 · Explain an answer

> A trustworthy AI should be able to recount its line of reasoning behind any answer it gives.
Asking a series of repeated **Why is that?** follow-up questions should elicit increasingly
fundamental knowledge, ultimately bottoming out in first principles and 'given' ground truths.
Each piece of evidence, knowledge, rule of thumb, etc. invoked in that reasoning chain should also
have its source or provenance known.  *(#1)*

**His example:** a physician asked ChatGPT for the source of an unexpected answer. *"It took a real
journal, the European Journal of Internal Medicine. It took the last names and first names… of authors
who have published in said journal. And it confabulated out of thin air [the title of] a study…"*

**His verdict:** *"LLMs' inability to soundly explain how they came to their conclusions and what actual
trustworthy (or not) knowledge is the basis for those intermediate steps renders them unsuitable for
large classes of applications that require soundness, trust, and auditability."*

[2026: chain-of-thought disclosure rate below 20% when a planted hint was used — arXiv:2505.05410.]


---


## 2 · Reason in several ways

> A trustworthy AI should be able to perform the same types of deductions as people do, as deeply as people generally reason.  *(#2–#5)*

> If you know that countries have borders, and Andorra is a country, then you can infer that Andorra has borders.

> If someone enters a room that had four people, it now has five.

> A checkmated chess player considers the tree of all moves and counter-moves… and tips over their king.

> A newly discovered invertebrate, *a dwim*, seen with eight legs and two wings → most dwims have eight legs and two wings. 

---

## Abductive Reasoning

> Abductive Reasoning, sometimes known as inference to the best explanation. If a janitor sees a set of chairs in a room that looks like the set of chairs the janitor observed the night before, the presumption, possibly incorrect, but best explanation, other things being equal, is that it is the same set of chairs. This kind of reasoning can lead to errors but, like induction and analogy, it is so useful that we do it all the time.

**His verdict:** *"The current LLM-based chatbots aren't so much understanding and inferring as remembering
and espousing."*  And: *"after ChatGPT told us that Romeo commits suicide at the end of Romeo and Juliet, we
asked whether Romeo dies during the play, and it said there was no way to know!"*

[2026: this criterion improved most — reasoning models with verifiable rewards; accuracy still degrades with clause count (arXiv:2410.05229) and collapses at depth (arXiv:2506.06941).]


---

## 3 · Interpret claims in context

> Consider 'Every Swede has a king' versus 'Every Swede has a mother' — each person in Sweden of course has the same king but not every Swede shares the same mother!  *(#7)*

> …quite deep nestings of such, e.g., 'Ukraine hopes that the U.S. believes that Putin plans to…'  *(#8)*  

> Some pieces of advice apply at football games but not classroom lectures.  *(#11)*

**Example:** Cyc answers in the *StarWars* context and names several Jedi, which does not contradict the same question being asked in the RealWorld context and answering that there are no Jedi.

**His verdict on why this breaks with training on text:** *"Most human communication leaves some elements of
the context implicit, which can lead to, e.g., conflation when training an LLM."*  And on expressiveness:
limiting an AI to knowledge graphs or propositional logic — *"a huge barrier to it ever becoming a trustworthy
general AI."*

[2026: quantifier tracking and multi-hop composition remain weak (Faith & Fate, NeurIPS 2023).]


---


## 4 · Revise judgments

> Much of what one hears, reads, says, believes, and reasons with is only true by default… To be trustworthy, an AI needs to be able to assimilate new information and revise its earlier beliefs and earlier answers. For some critical applications, it might need to actively inform others that it's retracting and revising some response it gave them in the past.  *(#9)*

> Teachers today are typically sedentary, but gym teachers are an exception, but this particular person is an exception to that exception, but while recuperating… etc.

> Fred: most Spaniards speak Spanish at home, most residents of Vitoria speak Basque, Fred lives in Vitoria — *"more specific ones trump more general ones."*  His preference heuristics: *"prefer recent ones to stale ones, short ones to long ones, expert ones to novice ones, constructive ones to nonconstructive.

**His verdict:** LLMs and Cyc sit at opposite poles, *"in which essentially neither knowledge nor reasoning is
explicit"* — and what is not explicit cannot be retracted.  *(fn 3: as we age we retain "stale" conclusions;
*"AIs can do better than people at this."*)*

[2026: retrieval appends text, fine-tuning overwrites weights; nothing records which conclusion depended on which premise.]


---


## 5 · Know its limits and obligations

> Wild guesses should not be advanced as blithely as those supported by strong arguments.  *(#12)*  

> A model of self including a good model of what it does and doesn't know, and a good model of what it is and isn't
capable of and what its 'contract' with this user currently is.  *(#6)*

> A trustworthy AI should follow a core of guiding principles which appear inviolate, such as not lying or causing emotional or physical harm"* — though *"these are often shaded and complicated and conflicting (e.g., lying to someone so as not to unnecessarily hurt them; a doctor snapping a dislocated shoulder back into place).  *(#13)*

> The AI's then-current corpus of ethics be explicitly known and inspectable by everyone it is affecting… part of the small, immutable, kernel 'contract' between an AI and its users including not betraying confidences, with exceptions such as if a life were in danger, a subpoena.

**His verdict:** systems *"could be undermined by adversarial attacks that no human would fall prey to"* (Zou et al., 2023).

[2026: Kalai, Nachum, Vempala & Zhang — models guess because training and scoring reward guessing (arXiv:2509.04664).]


---


# 6 · Meet the demands of the task

> Just like a human being working on a task, an AI needs to be responsive enough given the type of problem it is working on. Some applications require microsecond response times… some require real-time human dialogue response times (on the order of ¼ second).  *(#14)* 

> Sufficiently Lingual and Embodied — hear and speak, visually parse scenes and recognize objects, move around, manipulate physical objects, use instruments and devices, sense texture, pressure, temperature, odors.  *(#15)* 

> An AI *"needs to be able to access (and understand) facts they need as they need them.  *(#16)*

**His own concession — this is the criterion on which LLMs win:** *"while Cyc can reason quickly, it is often
not fast enough, certainly not as fast as those LLM-trained chatbots who are able to always respond at
acceptable human conversation speeds"*; and *"While Cyc's KB is both deep and broad, it is often not deep and
broad enough."*

**His conclusion:** *"there are opportunities for the two types to work together… moving us one step further
toward a general AI which is worthy of our trust."*


---


## Lessons from Cyc


---



