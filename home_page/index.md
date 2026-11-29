---
# Feel free to add content and custom Front Matter to this file.
# To modify the layout, see https://jekyllrb.com/docs/themes/#overriding-theme-defaults

# layout: home
usemathjax: true
---

# Group Invariance in Statistics

A Lean 4 formalization, built on Mathlib, of the use of group invariance in statistics: group
transformation families, maximal invariants, Haar measure and orbit decompositions, and minimum risk
equivariant estimation.

Main results formalized so far:

* **Group transformation families and maximal invariants.** The law of an invariant statistic
  depends on the parameter only through a maximal invariant on the parameter space. For example,
  the law of the t-statistic depends only on μ/σ.
* **Haar measure and relative invariance.** Eaton's density rule; unimodularity of abelian and
  compact groups; the left and right Haar measures of the location–scale group.
* **Orbit decompositions.** Under a compact group, an invariant distribution is uniform on each
  orbit, given the orbit. For free actions with a cross-section, measures integrate along orbits
  with Haar measure.
* **Minimum risk equivariant (MRE) estimation.**
  * MRE estimators are generalized Bayes for the right Haar prior.
  * The Pitman estimator of a location parameter is MRE.
  * The MRE estimator ‖x‖²/(n+2) of a normal variance strictly dominates the maximum likelihood
    estimator.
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