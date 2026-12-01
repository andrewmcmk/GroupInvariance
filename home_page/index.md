---
# Feel free to add content and custom Front Matter to this file.
# To modify the layout, see https://jekyllrb.com/docs/themes/#overriding-theme-defaults

# layout: home
usemathjax: true
---

# Group Invariance in Statistics

A Lean 4 formalization, built on Mathlib, of the use of group invariance in statistics: group
transformation families, maximal invariants, Haar measure and orbit decompositions, minimum risk
equivariant estimation, and the Hunt–Stein theorem.

Main results formalized so far:

* **Group transformation families and maximal invariants.** The law of an invariant statistic
  depends on the parameter only through a maximal invariant on the parameter space. For example,
  the law of the t-statistic depends only on μ/σ.
* **Haar measure and relative invariance.** Eaton's density rule; unimodularity of abelian and
  compact groups; the left and right Haar measures of the location–scale group.
* **Orbit decompositions.** Under a compact group, an invariant distribution is uniform on each
  orbit, given the orbit. For free actions with a cross-section, measures integrate along orbits
  with Haar measure. Without compactness or a cross-section, a Bruhat function gives the Weil
  formula, and the conditional law of X given its orbit is the normalized image of f(g·x) dg on the
  orbit; for translation families, this is the law of the location given the residuals.
* **Minimum risk equivariant (MRE) estimation.**
  * MRE estimators are generalized Bayes for the right Haar prior.
  * The Pitman estimator of a location parameter is MRE.
  * With an unknown scale, the location–scale Pitman estimator is MRE, and it is generalized Bayes
    for the right Haar prior dμ dσ/σ, not for the left Haar prior.
  * For compact groups, the equivariant Bayes rule is minimax.
  * The Pitman estimator is minimax among all estimators (so is x̄ for the normal mean), by
    averaging the risk over growing intervals of the translation group.
  * Hunt–Stein for estimation on general groups: averaging over right Haar measure on strong
    Følner sets bounds the integrated window risks by the maximum risk of any rule. As a
    consequence, the location–scale Pitman estimator is minimax, although the location–scale group
    is neither compact nor unimodular.
  * The MRE estimator ‖x‖²/(n+2) of a normal variance strictly dominates the maximum likelihood
    estimator.
* **The Hunt–Stein theorem.** If the group carries an asymptotically right invariant sequence of
  probability measures, every test can be replaced by an almost invariant test with no larger size
  and no smaller minimum power. The proof replaces the weak-compactness step with the Komlós lemma.
  * Almost invariant tests are a.e. equal to invariant ones (via Haar measure), and a test that is
    maximin among invariant tests is maximin.
  * Amenability examples: compact groups, ℝ, and the (non-unimodular) location–scale group, through
    explicit Følner sequences.
  * Example: testing the shape of a distribution when the location, or the location and scale,
    are unknown.
* **Multivariate examples.**
  * The polar factor of a Gaussian matrix is uniform on the Stiefel manifold (the SVD in law).
  * The eigenvectors of a Gaussian sample covariance matrix are uniform on the orthogonal group.
  * S/(n+p+1) is the MRE estimator of a covariance matrix and dominates S/n.

Useful links:

* [Zulip chat for Lean](https://leanprover.zulipchat.com/) for coordination
* [Blueprint]({{ site.url }}/blueprint/)
* [Blueprint as pdf]({{ site.url }}/blueprint.pdf)
* [Dependency graph]({{ site.url }}/blueprint/dep_graph_document.html)
* [Doc pages for this repository]({{ site.url }}/docs/)