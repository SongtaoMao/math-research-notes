# Math Research Notes

> **Most of the proofs in this repository were generated with AI. Please read this README before using or citing any of the notes.**

## What this is

This repository collects research notes. The questions in them are mainly ones that I (Songtao Mao) ran into during my PhD and found interesting.

Starting in September 2026, I began working on these questions systematically with AI models. At the end of November I decided to edit the conclusions worth keeping and post them here.

- AI was deeply involved in every note. For some questions I gave a high-level idea. For others I gave no idea beyond posing the question.
- I understand the main ideas behind each proof and agree with its overall approach, but most proofs have yet to undergo fine-grained verification.
- My confidence in correctness comes mainly from two things: independent cross-checking by several AI models, and the accompanying Lean formalizations.

Following academic custom, I take responsibility for what is posted here. However, I do not claim these results as my own original work. Each note's disclosure says what, if anything, I contributed beyond posing the question.

The notes I am currently preparing are mainly on average-case complexity, pseudorandomness, cryptography, high-dimensional statistics, and the theory of AI. Other topics may follow as my interests change. I hope some of this is useful to readers.

## Why post AI-obtained results

I believe some of these questions are ones that people in the field genuinely care about, so they are better written up than thrown away. They might help someone understand a related question, or suggest ideas for other problems. The results can also serve as reference material for AI models working on further problems.

## What I will do

- **Verification**: check results by human reading, cross-checking with several models, and Lean formalization.
- **Readability**: edit the results into readable notes rather than posting raw AI output.
- **Attribution**: check citations carefully so that prior work is credited correctly.
- **Disclosure**: every note begins with how AI was used, when the proof was generated and when it was written up, and its verification status.
- **Submission**: I do not currently plan to submit these notes to venues in their present form.
- **Blog**: I will gradually post my own take on [WordPress](https://songtaomaonotes.wordpress.com/), including short overviews and high-level proof ideas.

## Index of notes

| Date | Title | Proof |
| --- | --- | --- |
| December 6, 2026 | [Greedy Beats Low-Degree Polynomials at Finding Cliques in Random Graphs](Greedy%20Beats%20Low-Degree%20Polynomials%20at%20Finding%20Cliques%20in%20Random%20Graphs/main.pdf) | [Lean](Greedy%20Beats%20Low-Degree%20Polynomials%20at%20Finding%20Cliques%20in%20Random%20Graphs/lean) |
| December 6, 2026 | [Coloring Is No Easier Than Clique for Low-Degree Refutation](Coloring%20Is%20No%20Easier%20Than%20Clique%20for%20Low-Degree%20Refutation/main.pdf) | [Lean](Coloring%20Is%20No%20Easier%20Than%20Clique%20for%20Low-Degree%20Refutation/lean) |

[Read the abstracts](NOTES.md).

## Errata

If you find an error or a gap, please open an issue or contact me. Results confirmed to be wrong will be marked as such at the top of the note, not quietly deleted or changed.

## Credit and conflicts of interest

If one of these questions is something you are working on or care about, or a note gets you interested in the topic and you want to turn it into a careful paper, you do not need to contact me. You are welcome to develop it independently into a full paper, and the credit for that work is yours. If these notes helped you, please mention this repository in your paper. GitHub's "Cite this repository" button gives a ready-made reference from [`CITATION.cff`](CITATION.cff). You are also very welcome to contact me to write it up together or explore related questions.

## License

- The notes (text, figures, and mathematical content) are licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE).
- Code, including Lean formalizations, is licensed under the [MIT License](LICENSE-CODE).

## Contact

- Email: smao13@jhu.edu
- Homepage: https://songtaomao.github.io
