**To** Hau Chan, Jianan Lin, and Chenhao Wang  
**Subject** Two-agent optimum and three-agent bounds for Euclidean facility location

Dear Hau Chan, Jianan Lin, and Chenhao Wang,

Your analysis of CRD and URCM led me to ask where the two-agent CRD guarantee is optimal among all randomized strategyproof mechanisms. My preprint gives an answer for every exponent and finite Euclidean dimension. The lower bound averages incentive constraints on actual profiles, allowing labeled mechanisms and arbitrary outcome laws. [Your revised preprint](https://arxiv.org/abs/2606.08621v2)

Writing $D=2^{1-1/p}$ and taking $D=2$ at infinity, I obtain your CRD factor $(1+D)/2$ throughout on the line and up to $D=5/3$ in dimensions at least two. Above $5/3$, a mixture of random dictatorship and a perpendicular-bisector sphere lottery attains $(8D-4+\sqrt{8(2-D)(D+1)})/9$. At $D=\sqrt{2}+1/2$ the sphere reaches the full radius and the optimum stays at $\sqrt{2}$. The paper credits the maximum-cost square and orthogonal sphere constructions, and draws on the maximum-cost potential of Nguyen, Perotin, and Simon. [Nguyen, Perotin, and Simon](https://arxiv.org/abs/2609.05132v1) · [Gomes, Klumper, Schäfer, and Schlöter](https://arxiv.org/abs/2607.20196v1)

For three planar agents at $p=2$, a 1:2 replicated pair gives the unrestricted lower bound $739/625=1.1824$. Using URCM at weight $23/343$ and CRD otherwise gives an upper bound strictly below $1.198790$, within $0.000003$ of the best fixed mixture of the two. At $p=1$, two integral triples force a ratio above $20017/20000$. Both three-agent optima remain open. The paper also retains the even-population optimality result at $p=2$ and the uniform CRD upper bound of $1.3962211151$ at $p=4$ for $n\ge3$.

I cite Song’s exact population-uniform URCM factor for $1<p<2$. I used AI assistance in preparing the manuscript and verification materials. The companion files include Lean proofs of selected inequalities and Python certificates for the numerical bounds. [Song](https://arxiv.org/abs/2609.18152)

Preprint on Zenodo — [Zenodo DOI placeholder]  
Source and verification materials — https://github.com/zianyan233/euclidean-lp-facility-location

I would welcome any corrections to how I describe your results or any related work you think should be cited.

Best regards,  
Yuanhongde Wang  
[ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)
