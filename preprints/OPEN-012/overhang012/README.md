# OPEN-012 — Descentes naturelles, deux lignes et multiplicateurs décalés

[GENERAL.md](GENERAL.md) donne la borne pour des surplombs arbitraires et le nombre exact de paires non réelles dans sept familles à seuil fini.

Suite du travail dans [FRONTIERE.md](FRONTIERE.md). La borne 11 y est atteinte et trois seuils exacts sont certifiés.
Pour le surplomb 3, [JACOBI3.md](JACOBI3.md) couvre maintenant tous les grands surplombs de 3 à 16 et fixe le premier échec possible à 17.

## Résultat

Pour deux lignes connexes, notons $b\ge1$ le nombre de colonnes communes,
$a$ le surplomb gauche de la ligne inférieure et $c$ le surplomb droit de la ligne
supérieure. La rotation de 180 degrés suivie du renversement des étiquettes
échange $a,c$ en préservant la statistique. On peut donc supposer $a\le c$.
Posons $p=b+a$, $q=b+c=p+d$. La forme est $(q+a,p)/(a)$.

**Proposition.** Dans les treize familles suivantes, pour tout entier $b\ge1$,
le polynôme des descentes naturelles a toutes ses racines réelles strictement
négatives.

| $a$ | $c$ | $d=c-a$ |
|---:|---:|---:|
| 3 | 3 à 11 | 0 à 8 |
| 4 | 4 à 6 | 0 à 2 |
| 5 | 5 | 0 |

**Conséquence.** En combinant avec les cas $a=0,1,2$ du
[manuscrit local](../../../submissions/OPEN-012/paper/paper.tex), tout contre-exemple
connexe à deux lignes vérifie $a+c\ge11$. En effet, si $a+c\le10$ et
$3\le a\le c$, alors $a=3,c\le7$, ou $a=4,c\le6$, ou $a=c=5$.
Même sans la contrainte de somme, la proposition exclut tous les couples dont
les deux surplombs appartiennent à $\{3,4,5\}$.

Cette preuve assistée par calcul exact complète la section sur les petits
surplombs. Elle ne donne ni la classification à $a$ fixé pour tout $c$, ni une
amélioration du seuil global en nombre de cases. Elle ne revendique pas de
priorité bibliographique. Elle ne dépend pas du moteur de recherche Lean.

## 1. Décalage de la base

La formule des tableaux est celle de la section 2-row natural du manuscrit,
formalisée par [Open100.Natural012.formula](../../../lean/Open100/Open012Natural/Formula.lean).
Avec la convention des binomiaux nuls hors intervalle, elle donne
$$
 n_k=[t^k]N=\binom pk\binom qk-
 \binom{p-a+1}{k+1}\binom{q+a-1}{k-1},\quad 0\le k\le p.
$$
Chaque coefficient est positif. Le mot $(DU)^kU^{q-k}D^{p-k}$ a exactement
$k$ transitions $DU$ et tout préfixe satisfait $\#D-\#U\le1\le a$.
Ici $D$ désigne la ligne du bas. Aucun mot n'a plus de $p$ transitions.

Écrivons $[z]_j=\prod_{i=0}^{j-1}(z-i)$, avec $[z]_0=1$.
Le décalage auxiliaire $r\ge0$ est fixé par famille. Posons
$$
 R=q+a+r,\quad B_k=\binom{p+1}{k+1}\binom Rk,\qquad
 C=(p+1)[p]_{a-1}[R]_{a+r},
$$
$$
 M(k)=\big((k+1)[q+a-k]_a[p]_{a-1}
       -k[q+a-1]_{a-1}[p-k]_a\big)[R-k]_r .
$$
Par simplification, $C n_k=B_k M(k)$. Pour le terme retranché, les deux
rapports de binomiaux sont $[p-k]_a/[p+1]_a$ et
$k[R-k]_r/[R]_{r+1}$. Les facteurs nuls couvrent aussi $k=0$ et $k>p-a$.
Ainsi $M(k)>0$ sur les indices utilisés. Le décalage conserve $N$ à un
facteur de normalisation près et modifie le polynôme à tester.

Le polynôme $B(t)=\sum B_k t^k$ est $F'_{p+1,R+1}(t)/(R+1)$, où
$F_{m,s}(t)=\sum_k\binom mk\binom sk t^k$.
Par Leibniz,
$$
 \frac1{m!}\frac{d^m}{dx^m}\big(x^m(1+x)^s\big)
   =(1+x)^s F_{m,s}(x/(1+x)).
$$
Pour $m\le s$, à la dérivation numéro $j\le m$, les multiplicités restantes
aux extrémités $-1,0$ valent $s-j,m-j$. Rolle donne au moins $j$ racines
distinctes dans $(-1,0)$ par récurrence, et le degré exclut toute autre
racine. Donc $F_{m,s}$ a $m$ racines simples négatives et $B$ s'écrit
$B_0\prod_{i=1}^p(1+\rho_i t)$ avec $\rho_i>0$.

## 2. Pourquoi le test suffit

Soit $S(t)=\sum_{k=0}^p\binom pk M(k)t^k$. Si $S$ a toutes ses racines
réelles, sa polarisation $A(z_1,\ldots,z_p)=\sum_k M(k)e_k(z_1,\ldots,z_p)$
ne s'annule pas lorsque toutes les parties imaginaires sont positives.
Voici une démonstration du passage utilisé. Fixons successivement les variables
dans le demi-plan supérieur et donnons aux $m$ variables restantes la valeur
commune $z$. Le polynôme diagonal $P(z)$ est initialement $S$ et son degré
est au plus $m$. Par symétrie et multi-affinité, fixer ensuite une variable à
$w$ remplace $P$ par $P+(w-z)P'/m$.
Si $P$ ne s'annule pas dans ce demi-plan et n'est pas constant, écrivons
$L=P'/P=\sum_j(z-\lambda_j)^{-1}$. Toutes les racines vérifient
$\operatorname{Im}\lambda_j\le0$. Pour $y=\operatorname{Im}z>0$,
$$
 -\operatorname{Im}L\ge y\sum_j |z-\lambda_j|^{-2}
 \ge y|L|^2/m.
$$
Ainsi $L\ne0$ et $\operatorname{Im}(z-m/L)\le0$. Aucun $w$ admissible
n'annule la nouvelle diagonale. Le cas constant est immédiat. L'induction
donne l'assertion, y compris pour la dernière variable.
Or $A(\rho_1t,\ldots,\rho_pt)=C N(t)/B_0$. Les coefficients sont réels
et positifs, donc toutes les racines de $N$ sont réelles négatives.

## 3. Certificat uniforme en la longueur

Posons $n=a+1+r$. Comme $\deg_k M\le n$, le développement de Newton donne,
pour $p\ge n$,
$$
 H_p(u)=\sum_{i=0}^n\binom pi\Delta^i M(0)u^i,\qquad
 S(t)=(1+t)^p H_p(t/(1+t)).
$$
En effet, $\binom pk\binom ki=\binom pi\binom{p-i}{k-i}$.
Si $H_p$ a $n$ racines réelles et degré $n$, cette identité donne la
réalité des racines de $S$ avec le facteur $(1+t)^{p-n}$.
La valeur $H_p(1)=M(p)>0$ exclut une perte de degré.

Dans [model.gp](model.gp), chaque ligne $[a,d,r,B]$ fixe le seuil $B$
de la vérification polynomiale. La lettre $y$ du code représente $p$,
et $x$ représente $u$. PARI retire le contenu en $x$ de $H_p$ pour former
$G_p$. Ce contenu ne s'annule jamais aux entiers admissibles car
$H_p(0)=M(0)>0$. Pour $a+1\le p<n$, la vérification porte directement
sur $N$. Pour $n\le p<B$, le calcul de Sturm porte sur $G_p$. Les
degrés et nombres de racines réelles distinctes sont comparés exactement
dans les deux branches.

Pour $p\ge B$, posons $w=-2/(2a-2+d)$ et
$J_p(v)=p^n G_p(1+v/p)$. La ligne correspondante de [points.txt](points.txt)
donne $n-3$ entiers strictement croissants positifs à diviser par $10^{10}$,
soit $v_1,\ldots,v_{n-3}$. Le programme vérifie
$$
 (-1)^n [u^n]G_p>0,\quad G_p(w)<0,\quad G_p(0)>0,\quad G_p(1)>0,
 \qquad (-1)^i J_p(v_i)>0.
$$
Chaque test est une identité de signe par coefficients strictement positifs
après substitution $p=B+Y$. Il y a donc deux racines négatives, une de
chaque côté de $w$ dans $(-\infty,0)$, et $n-2$ racines dans $(1,+\infty)$.
Pour ces dernières, les signes alternent depuis $1$ aux $n-3$ points
$1+v_i/p$, puis jusqu'à l'infini puisque $(-1)^{n-3}=-(-1)^n$.
Ces $n$ racines épuisent le degré.

## 4. Rejeu et contrôles

Depuis ce dossier, avec Python 3.10+ et PARI/GP, lancer

    bash reproduce.sh

[verify.gp](verify.gp) effectue 258 décomptes de Sturm directs et 11 055
décomptes sur les symboles, puis couvre toutes les longueurs restantes
par les inégalités ci-dessus. Le pilote compare toute la sortie à
[expected.txt](expected.txt) pour détecter les arrêts ou erreurs de GP.
Les bornes $B$ servent uniquement au découpage de la preuve.

[tail.py](tail.py) vérifie séparément les signes pour chaque entier $p\ge B$
sans retirer le contenu. Pour $k$ fixé, $M(k)$ a degré en $p$ au plus
$2a-1+r$. Les coefficients de $H_p$ ont donc degré au plus $2a-1+r+n$.
L'évaluation homogène en $1+v_i/p$ multiplie chaque terme par un polynôme
de degré au plus $n$ après élimination des dénominateurs. Pour chaque
expression signée $Q$, le programme vérifie $Q(B)>0$ et les différences
progressives non négatives jusqu'à l'ordre $2a-1+r+2n$. La formule de
Newton en $p-B$ conclut pour tous les entiers de la demi-droite.

[check.py](check.py) confronte les identités à un comptage par mots sur
158 jeux de paramètres. Ce contrôle fini est indépendant du calcul de
Sturm. [suggest.gp](suggest.gp) sert seulement à proposer des points par
approximation des racines du coefficient dominant en $p$ de $J_p$.
Le rejeu utilise exclusivement des entiers et des rationnels.
